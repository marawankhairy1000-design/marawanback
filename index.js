'use strict';
// MARAWAN APP V10 — Vercel Serverless Edition (single-file backend)
// HTTP fallback only (Playwright disabled). Snapshots persisted in /tmp.

const fs = require('node:fs/promises');
const path = require('node:path');
const dns = require('node:dns').promises;
const net = require('node:net');
const crypto = require('node:crypto');
const cheerio = require('cheerio');
const acorn = require('acorn');
const postcss = require('postcss');
const prettier = require('prettier');
const luaparse = require('luaparse');
const JSZip = require('jszip');

// ---------- Limits (Vercel-friendly) ----------
const MAX_BODY   = 4 * 1024 * 1024;
const MAX_FILE   = 3 * 1024 * 1024;
const MAX_TOTAL  = 20 * 1024 * 1024;
const MAX_PAGES  = 5;
const MAX_ASSETS = 40;
const TIMEOUT    = 12000;
const SCAN_BUDGET = 45000;          // < 60s Vercel Pro max
const SNAP_DIR    = path.join('/tmp', 'marawan-snapshots');
const SNAP_TTL    = 10 * 60 * 1000; // 10 min
const SNAP_LIMIT  = 20;
const VERSION     = '10.0.0';

// =====================================================================
// HTTP + rate-limit helpers
// =====================================================================
const rate = new Map();
function rateLimit(req, res, max = 35) {
  const ip = (req.headers['x-forwarded-for'] || req.socket?.remoteAddress || 'unknown').split(',')[0].trim();
  const now = Date.now();
  if (rate.size > 5000) for (const [k, v] of rate) if (now - v.start > 120000) rate.delete(k);
  const e = rate.get(ip) || { start: now, count: 0 };
  if (now - e.start > 60000) { e.start = now; e.count = 0; }
  e.count++; rate.set(ip, e);
  if (e.count > max) { send(res, 429, { error: 'Rate limit reached. Wait one minute and retry.' }); return true; }
  return false;
}
function send(res, status, obj) {
  const b = JSON.stringify(obj);
  res.writeHead(status, {
    'Content-Type': 'application/json; charset=utf-8',
    'Cache-Control': 'no-store',
    'X-Content-Type-Options': 'nosniff'
  });
  res.end(b);
}
async function readBody(req) {
  let chunks = [], size = 0;
  for await (const c of req) {
    size += c.length;
    if (size > MAX_BODY) throw Object.assign(new Error('Request body is too large.'), { status: 413 });
    chunks.push(c);
  }
  try { return JSON.parse(Buffer.concat(chunks).toString('utf8') || '{}'); }
  catch { throw Object.assign(new Error('Invalid JSON request.'), { status: 400 }); }
}

// =====================================================================
// SSRF protection
// =====================================================================
function private4(ip) {
  const p = ip.split('.').map(Number);
  if (p.length !== 4 || p.some(x => !Number.isInteger(x) || x < 0 || x > 255)) return true;
  const [a, b] = p;
  return a===0||a===10||a===127||a>=224||(a===100&&b>=64&&b<=127)||(a===169&&b===254)||
    (a===172&&b>=16&&b<=31)||(a===192&&(b===0||b===2||b===168))||(a===198&&(b===18||b===19||b===51))||(a===203&&b===0&&p[2]===113);
}
function private6(ip) {
  const x = ip.toLowerCase().split('%')[0];
  return x==='::'||x==='::1'||x.startsWith('fc')||x.startsWith('fd')||/^fe[89ab]/.test(x)||x.startsWith('ff')||x.startsWith('::ffff:');
}
async function assertPublic(url) {
  if (!['http:','https:'].includes(url.protocol)) throw new Error('Only public HTTP/HTTPS URLs are supported.');
  if (url.username || url.password) throw new Error('URLs containing credentials are not allowed.');
  const host = url.hostname.toLowerCase().replace(/^\[|\]$/g, '');
  if (!host || host === 'localhost' || host.endsWith('.localhost') || host.endsWith('.local'))
    throw new Error('Blocked destination: host is not public.');
  const kind = net.isIP(host);
  if (kind === 4 && private4(host)) throw new Error('Blocked destination: private/reserved IPv4 address.');
  if (kind === 6 && private6(host)) throw new Error('Blocked destination: private/reserved IPv6 address.');
  if (!kind) {
    const records = await dns.lookup(host, { all: true, verbatim: true });
    if (!records.length || records.some(r => r.family === 4 ? private4(r.address) : private6(r.address)))
      throw new Error('Blocked destination: DNS resolved to a private/reserved address.');
  }
}

// =====================================================================
// Remote fetch with redirect + SSRF guard
// =====================================================================
async function fetchRemote(raw, binary = false) {
  let current = new URL(raw);
  for (let hop = 0; hop <= 4; hop++) {
    await assertPublic(current);
    const ctrl = new AbortController();
    const timer = setTimeout(() => ctrl.abort(), TIMEOUT);
    try {
      const response = await fetch(current, {
        method: 'GET', redirect: 'manual', signal: ctrl.signal,
        headers: {
          'User-Agent': 'MARAWAN-DUMP/2.1 (public resource snapshot)',
          'Accept': 'text/html,application/javascript,text/css,image/*,font/*,*/*;q=0.7'
        }
      });
      if ([301,302,303,307,308].includes(response.status)) {
        if (hop === 4) throw new Error('Redirect limit exceeded.');
        const loc = response.headers.get('location');
        if (!loc) throw new Error('Redirect without Location header.');
        current = new URL(loc, current);
        continue;
      }
      if (!response.ok) throw Object.assign(new Error(`Remote server returned HTTP ${response.status}.`), { status: response.status });
      const len = Number(response.headers.get('content-length') || 0);
      if (len > MAX_FILE) throw new Error('Resource exceeds per-file limit.');
      const reader = response.body.getReader(), chunks = []; let total = 0;
      while (true) {
        const { done, value } = await reader.read();
        if (done) break;
        total += value.byteLength;
        if (total > MAX_FILE) { await reader.cancel(); throw new Error('Resource exceeds per-file limit.'); }
        chunks.push(Buffer.from(value));
      }
      const buffer = Buffer.concat(chunks);
      return {
        buffer, text: binary ? undefined : buffer.toString('utf8'),
        status: response.status, url: current.href,
        type: response.headers.get('content-type') || ''
      };
    } finally { clearTimeout(timer); }
  }
  throw new Error('Unable to follow redirect chain.');
}

// =====================================================================
// Path helpers
// =====================================================================
function safePart(s) { return String(s || 'file').replace(/[^a-zA-Z0-9._-]+/g, '_').replace(/^\.+/,'').slice(0,100) || 'file'; }
function extensionFor(type, kind = 'asset') {
  const t = String(type || '').toLowerCase().split(';')[0].trim();
  const map = {
    'text/html':'.html','application/xhtml+xml':'.html','text/css':'.css',
    'application/javascript':'.js','text/javascript':'.js','application/x-javascript':'.js','application/json':'.json',
    'image/svg+xml':'.svg','image/png':'.png','image/jpeg':'.jpg','image/gif':'.gif','image/webp':'.webp','image/avif':'.avif','image/x-icon':'.ico',
    'font/woff':'.woff','font/woff2':'.woff2','application/font-woff':'.woff','application/font-woff2':'.woff2','application/vnd.ms-fontobject':'.eot','font/ttf':'.ttf','font/otf':'.otf'
  };
  return map[t] || (kind === 'style' ? '.css' : kind === 'script' ? '.js' : '');
}
function localPath(raw, prefix = 'assets', contentType = '', kind = 'asset') {
  const u = new URL(raw);
  let pathname; try { pathname = decodeURIComponent(u.pathname); } catch { pathname = u.pathname; }
  let parts = pathname.split('/').filter(Boolean).map(safePart);
  if (!parts.length || u.pathname.endsWith('/')) parts.push('index');
  let filename = parts.pop();
  const ext = path.posix.extname(filename);
  const desired = extensionFor(contentType, kind);
  const known = /\.(?:html?|css|m?js|json|svg|png|jpe?g|gif|webp|avif|ico|woff2?|ttf|otf|eot|mp4|webm|mp3|ogg|pdf)$/i.test(filename);
  if (desired && (!known || (['.js','.css','.html'].includes(desired) && !filename.toLowerCase().endsWith(desired)))) {
    filename = (ext ? filename.slice(0, -ext.length) : filename) + desired;
  }
  parts.push(filename);
  let p = prefix + '/' + safePart(u.hostname) + '/' + parts.join('/');
  if (u.search) {
    const e = path.posix.extname(p), base = p.slice(0, p.length - e.length);
    p = base + '-' + crypto.createHash('sha1').update(u.search).digest('hex').slice(0,8) + e;
  }
  return p;
}
function rel(fromFile, toFile) { return path.posix.relative(path.posix.dirname(fromFile), toFile) || path.posix.basename(toFile); }

// =====================================================================
// HTML / CSS / JS reference collectors
// =====================================================================
function collectCssRefs(css, base) {
  const out = [];
  const re = /url\(\s*(['"]?)(.*?)\1\s*\)|@import\s+(['"])(.*?)\3/gi;
  let m;
  while ((m = re.exec(css))) {
    const raw = m[2] || m[4];
    if (!raw || /^(data:|#)/i.test(raw)) continue;
    try { const u = new URL(raw, base); if (['http:','https:'].includes(u.protocol)) out.push(u.href); } catch {}
  }
  return [...new Set(out)];
}
function collectModuleRefs(source, base) {
  const out = [];
  try {
    const ast = acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module', allowHashBang: true });
    const add = node => {
      if (!node || node.type !== 'Literal' || typeof node.value !== 'string') return;
      const spec = node.value;
      if (!(spec.startsWith('./') || spec.startsWith('../') || spec.startsWith('/') || /^https?:\/\//i.test(spec))) return;
      try { const u = new URL(spec, base); if (['http:','https:'].includes(u.protocol)) out.push(u.href); } catch {}
    };
    (function walk(n){
      if (!n || typeof n !== 'object') return;
      if (n.type === 'ImportDeclaration' || n.type === 'ExportNamedDeclaration' || n.type === 'ExportAllDeclaration') add(n.source);
      if (n.type === 'ImportExpression') add(n.source);
      for (const v of Object.values(n)) { if (Array.isArray(v)) v.forEach(walk); else if (v && typeof v === 'object' && typeof v.type === 'string') walk(v); }
    })(ast);
  } catch {}
  return [...new Set(out)];
}
function rewriteModuleRefs(source, base, filePath, urlToPath) {
  const edits = [];
  try {
    const ast = acorn.parse(source, { ecmaVersion: 'latest', sourceType: 'module', allowHashBang: true });
    const add = node => {
      if (!node || node.type !== 'Literal' || typeof node.value !== 'string') return;
      try {
        const abs = new URL(node.value, base).href;
        const target = urlToPath.get(abs);
        if (target) edits.push({ start: node.start, end: node.end, value: JSON.stringify(rel(filePath, target)) });
      } catch {}
    };
    (function walk(n){
      if (!n || typeof n !== 'object') return;
      if (n.type === 'ImportDeclaration' || n.type === 'ExportNamedDeclaration' || n.type === 'ExportAllDeclaration') add(n.source);
      if (n.type === 'ImportExpression') add(n.source);
      for (const v of Object.values(n)) { if (Array.isArray(v)) v.forEach(walk); else if (v && typeof v === 'object' && typeof v.type === 'string') walk(v); }
    })(ast);
  } catch { return source; }
  edits.sort((a, b) => b.start - a.start);
  for (const e of edits) source = source.slice(0, e.start) + e.value + source.slice(e.end);
  return source;
}
function collectPageRefs(html, base) {
  const $ = cheerio.load(html);
  const refs = [];
  let effectiveBase = base;
  const baseHref = $('base[href]').first().attr('href');
  if (baseHref) { try { effectiveBase = new URL(baseHref, base).href; } catch {} }
  const add = (raw, kind) => {
    if (!raw || /^(data:|blob:|javascript:|mailto:|tel:|#)/i.test(raw)) return;
    try { const u = new URL(raw, effectiveBase); if (['http:','https:'].includes(u.protocol)) refs.push({ url: u.href, kind }); } catch {}
  };
  $('script[src]').each((_, e) => add($(e).attr('src'), 'script'));
  $('link[href]').each((_, e) => {
    const rels = String($(e).attr('rel') || '').toLowerCase();
    if (/stylesheet|icon|preload|modulepreload|manifest/.test(rels)) add($(e).attr('href'), rels.includes('stylesheet') ? 'style' : 'asset');
  });
  $('[src]').each((_, e) => { const tag = (e.tagName || '').toLowerCase(); if (tag !== 'script') add($(e).attr('src'), 'asset'); });
  $('[data-src],[data-lazy-src],[data-original]').each((_, e) => {
    for (const a of ['data-src','data-lazy-src','data-original']) add($(e).attr(a), 'asset');
  });
  $('[poster]').each((_, e) => add($(e).attr('poster'), 'asset'));
  $('img[srcset],source[srcset],[data-srcset]').each((_, e) => {
    const raw = $(e).attr('srcset') || $(e).attr('data-srcset') || '';
    raw.split(',').forEach(v => add(v.trim().split(/\s+/)[0], 'asset'));
  });
  $('[style]').each((_, e) => collectCssRefs($(e).attr('style') || '', effectiveBase).forEach(u => add(u, 'asset')));
  $('style').each((_, e) => collectCssRefs($(e).html() || '', effectiveBase).forEach(u => add(u, 'asset')));
  return { refs, effectiveBase };
}

// =====================================================================
// Snapshot builder (HTTP fallback only — no Playwright on Vercel)
// =====================================================================
async function buildSnapshot(raw) {
  const startedAt = Date.now();
  const start = new URL(raw);
  const origin = start.origin;
  const queue = [start.href], seenPages = new Set(), pages = [], resourceMap = new Map(), errors = [];
  let total = 0;

  while (queue.length && pages.length < MAX_PAGES) {
    if (Date.now() - startedAt > SCAN_BUDGET) { errors.push({ url: start.href, error: 'Scan time budget reached; remaining pages were skipped.' }); break; }
    const pageUrl = queue.shift();
    if (seenPages.has(pageUrl)) continue;
    seenPages.add(pageUrl);
    try {
      const r = await fetchRemote(pageUrl, false);
      if (!/html|xhtml/i.test(r.type) && !/^[\s]*(<!doctype html|<html)/i.test(r.text || '')) continue;
      const pageBytes = Buffer.byteLength(r.text || '');
      if (total + pageBytes > MAX_TOTAL) { errors.push({ url: pageUrl, error: 'Total snapshot size limit reached.' }); break; }
      total += pageBytes;
      const $ = cheerio.load(r.text);
      const page = { url: r.url, html: r.text, title: r.title || $('title').first().text().trim(), rendered: false };
      pages.push(page);
      const { refs, effectiveBase } = collectPageRefs(r.text, r.url);
      page.effectiveBase = effectiveBase;
      $('a[href]').each((_, e) => {
        try {
          const u = new URL($(e).attr('href'), effectiveBase);
          u.hash = '';
          if (u.origin === origin && !seenPages.has(u.href) && queue.length + pages.length < MAX_PAGES) queue.push(u.href);
        } catch {}
      });
      for (const ref of refs) if (!resourceMap.has(ref.url) && resourceMap.size < MAX_ASSETS) resourceMap.set(ref.url, { url: ref.url, kind: ref.kind });
    } catch (e) { errors.push({ url: pageUrl, error: e.message }); }
  }

  const files = new Map(), urlToPath = new Map();
  for (const [url, meta] of resourceMap) {
    if (Date.now() - startedAt > SCAN_BUDGET) { errors.push({ url, error: 'Scan time budget reached; remaining assets skipped.' }); break; }
    try {
      const r = await fetchRemote(url, true);
      if (total + r.buffer.length > MAX_TOTAL) { errors.push({ url, error: 'Total snapshot size limit reached.' }); continue; }
      total += r.buffer.length;
      const kind = meta.kind === 'style' ? 'style' : meta.kind === 'script' ? 'script' : 'asset';
      const p = localPath(r.url, 'assets', r.type, kind);
      files.set(p, r.buffer);
      urlToPath.set(url, p); urlToPath.set(r.url, p);
      meta.finalUrl = r.url; meta.path = p; meta.type = r.type;
      const isCss = kind === 'style' || /text\/css/i.test(r.type) || /\.css(?:[?#]|$)/i.test(r.url);
      if (isCss) for (const dep of collectCssRefs(r.buffer.toString('utf8'), r.url)) if (!resourceMap.has(dep) && resourceMap.size < MAX_ASSETS) resourceMap.set(dep, { url: dep, kind: 'asset', fromCss: r.url });
      const isJs = kind === 'script' || /(?:javascript|ecmascript)/i.test(r.type) || /\.m?js(?:[?#]|$)/i.test(r.url);
      if (isJs) for (const dep of collectModuleRefs(r.buffer.toString('utf8'), r.url)) if (!resourceMap.has(dep) && resourceMap.size < MAX_ASSETS) resourceMap.set(dep, { url: dep, kind: 'script', fromScript: r.url });
    } catch (e) { errors.push({ url, error: e.message }); }
  }

  const pagePathMap = new Map();
  pages.forEach((p, i) => {
    const u = new URL(p.url);
    const slug = safePart(u.pathname.split('/').filter(Boolean).pop() || 'page');
    pagePathMap.set(p.url, i === 0 ? 'index.html' : `pages/${String(i + 1).padStart(2, '0')}-${slug}.html`);
  });

  const rewriteCss = (css, base, cssPath) => css.replace(/url\(\s*(['"]?)(.*?)\1\s*\)|@import\s+(['"])(.*?)\3/gi, (whole, q, a, q2, b) => {
    const raw = a || b;
    if (!raw || /^(data:|#)/i.test(raw)) return whole;
    try {
      const abs = new URL(raw, base).href, target = urlToPath.get(abs);
      if (!target) return whole;
      const replacement = rel(cssPath, target);
      return a !== undefined ? `url("${replacement}")` : `@import "${replacement}"`;
    } catch { return whole; }
  });

  for (const [p, b] of [...files]) {
    const meta = [...resourceMap.values()].find(x => x.path === p);
    if (!meta) continue;
    const isCss = meta.kind === 'style' || /text\/css/i.test(meta.type || '') || /\.css$/i.test(p);
    const isJs = meta.kind === 'script' || /(?:javascript|ecmascript)/i.test(meta.type || '') || /\.m?js$/i.test(p);
    if (isCss) files.set(p, Buffer.from(rewriteCss(b.toString('utf8'), meta.finalUrl || meta.url, p)));
    else if (isJs) files.set(p, Buffer.from(rewriteModuleRefs(b.toString('utf8'), meta.finalUrl || meta.url, p, urlToPath)));
  }

  pages.forEach(page => {
    const filePath = pagePathMap.get(page.url);
    const $ = cheerio.load(page.html, { decodeEntities: false });
    const effectiveBase = page.effectiveBase || page.url;
    const rewriteAttr = (el, attr) => {
      const raw = $(el).attr(attr);
      if (!raw || /^(data:|blob:|javascript:|mailto:|tel:|#)/i.test(raw)) return;
      try {
        const abs = new URL(raw, effectiveBase).href;
        const target = urlToPath.get(abs);
        if (target) { $(el).attr(attr, rel(filePath, target)); $(el).removeAttr('integrity'); }
      } catch {}
    };
    $('base').remove();
    $('script[src],img[src],source[src],video[src],audio[src],input[src],iframe[src],embed[src],track[src],link[href],object[data]').each((_, el) => {
      const tag = (el.tagName || '').toLowerCase();
      rewriteAttr(el, tag === 'link' ? 'href' : tag === 'object' ? 'data' : 'src');
    });
    $('[poster]').each((_, el) => rewriteAttr(el, 'poster'));
    $('[data-src],[data-lazy-src],[data-original]').each((_, el) => { for (const a of ['data-src','data-lazy-src','data-original']) rewriteAttr(el, a); });
    $('img[srcset],source[srcset],[data-srcset]').each((_, el) => {
      const attr = $(el).attr('srcset') !== undefined ? 'srcset' : 'data-srcset';
      const raw = $(el).attr(attr); if (!raw) return;
      const next = raw.split(',').map(part => {
        const bits = part.trim().split(/\s+/);
        try { const target = urlToPath.get(new URL(bits[0], effectiveBase).href); if (target) bits[0] = rel(filePath, target); } catch {}
        return bits.join(' ');
      }).join(', ');
      $(el).attr(attr, next);
    });
    $('[style]').each((_, el) => $(el).attr('style', rewriteCss($(el).attr('style') || '', effectiveBase, filePath)));
    $('style').each((_, el) => $(el).html(rewriteCss($(el).html() || '', effectiveBase, filePath)));
    $('a[href]').each((_, el) => {
      try {
        const abs = new URL($(el).attr('href'), effectiveBase); abs.hash = '';
        const target = pagePathMap.get(abs.href);
        if (target) $(el).attr('href', rel(filePath, target));
      } catch {}
    });
    const html = '<!DOCTYPE html>\n' + $.html();
    files.set(filePath, Buffer.from(html));
    page.localPath = filePath;
    page.outputBytes = Buffer.byteLength(html);
  });

  return {
    pages, files, errors,
    resourceCount: resourceMap.size,
    totalBytes: total,
    assetCount: [...resourceMap.values()].filter(x => x.path).length,
    browserRendered: false
  };
}

// =====================================================================
// Snapshot persistence (in /tmp, survives per warm instance)
// =====================================================================
async function saveSnapshot(snap) {
  await fs.mkdir(SNAP_DIR, { recursive: true });
  const now = Date.now();
  const entries = await fs.readdir(SNAP_DIR).catch(() => []);
  for (const e of entries) {
    try {
      const stat = await fs.stat(path.join(SNAP_DIR, e));
      if (now - stat.mtimeMs > SNAP_TTL) await fs.unlink(path.join(SNAP_DIR, e)).catch(() => {});
    } catch {}
  }
  // Enforce limit
  const live = (await fs.readdir(SNAP_DIR).catch(() => []));
  if (live.length >= SNAP_LIMIT) {
    const oldest = live.map(f => ({ f, t: 0 }));
    for (const o of oldest) { try { o.t = (await fs.stat(path.join(SNAP_DIR, o.f))).mtimeMs; } catch {} }
    oldest.sort((a, b) => a.t - b.t);
    for (const o of oldest.slice(0, live.length - SNAP_LIMIT + 1)) await fs.unlink(path.join(SNAP_DIR, o.f)).catch(() => {});
  }
  const id = crypto.randomBytes(24).toString('hex');
  const dir = path.join(SNAP_DIR, id);
  await fs.mkdir(dir, { recursive: true });
  for (const [name, buf] of snap.files) {
    const full = path.join(dir, 'files', name);
    await fs.mkdir(path.dirname(full), { recursive: true });
    await fs.writeFile(full, buf);
  }
  const meta = {
    pages: snap.pages.map(p => ({ url: p.url, title: p.title, path: p.localPath, rendered: !!p.rendered })),
    errors: snap.errors,
    totalBytes: snap.totalBytes,
    assetCount: snap.assetCount,
    fileCount: snap.files.size,
    browserRendered: !!snap.browserRendered,
    createdAt: now
  };
  await fs.writeFile(path.join(dir, 'meta.json'), JSON.stringify(meta, null, 2));
  return id;
}

async function loadSnapshot(id) {
  if (!/^[a-f0-9]{48}$/.test(String(id || ''))) return null;
  const dir = path.join(SNAP_DIR, id);
  try {
    const metaRaw = await fs.readFile(path.join(dir, 'meta.json'), 'utf8');
    const meta = JSON.parse(metaRaw);
    if (Date.now() - meta.createdAt > SNAP_TTL) { await fs.rm(dir, { recursive: true, force: true }).catch(() => {}); return null; }
    const files = new Map();
    async function walk(base, relBase) {
      const items = await fs.readdir(base, { withFileTypes: true }).catch(() => []);
      for (const item of items) {
        const full = path.join(base, item.name);
        const relPath = relBase ? relBase + '/' + item.name : item.name;
        if (item.isDirectory()) await walk(full, relPath);
        else files.set(relPath, await fs.readFile(full));
      }
    }
    await walk(path.join(dir, 'files'), '');
    return { ...meta, files };
  } catch { return null; }
}

// =====================================================================
// Static decoder + analyzer
// =====================================================================
function staticDecode(source) {
  let out = String(source); const notes = [];
  const apply = (name, fn) => { const before = out; try { out = fn(out); if (out !== before) notes.push(name); } catch {} };
  apply('Unicode escapes', x => x.replace(/\\u\{([\da-f]+)\}|\\u([\da-f]{4})/gi, (m, a, b) => { const n = parseInt(a || b, 16); return n <= 0x10ffff ? String.fromCodePoint(n) : m; }));
  apply('Hex escapes', x => x.replace(/\\x([\da-f]{2})/gi, (_, h) => String.fromCharCode(parseInt(h, 16))));
  apply('HTML entities', x => x.replace(/&(#x[\da-f]+|#\d+|amp|lt|gt|quot|apos|nbsp);/gi, (m, a) => {
    if (a[0] === '#') { const n = a[1].toLowerCase() === 'x' ? parseInt(a.slice(2), 16) : parseInt(a.slice(1), 10); return Number.isFinite(n) && n <= 0x10ffff ? String.fromCodePoint(n) : m; }
    return ({ amp:'&', lt:'<', gt:'>', quot:'"', apos:"'", nbsp:' ' })[a.toLowerCase()] || m;
  }));
  apply('String.fromCharCode literals', x => x.replace(/String\.fromCharCode\((\s*\d+(?:\s*,\s*\d+){1,300}\s*)\)/g, (m, n) => {
    const a = n.split(',').map(v => Number(v.trim()));
    return a.every(v => v >= 0 && v <= 65535) ? JSON.stringify(String.fromCharCode(...a)) : m;
  }));
  apply('Base64 literals (text only)', x => x.replace(/atob\(\s*(['"])([A-Za-z0-9+/]{16,}={0,2})\1\s*\)/g, (m, q, b) => {
    try { const d = Buffer.from(b, 'base64').toString('utf8'); return d && /[\x20-\x7e\n\r\t]/.test(d) ? JSON.stringify(d) : m; } catch { return m; }
  }));
  return { text: out, notes };
}
function detect(s) {
  if (/<!doctype html|<html[\s>]/i.test(s)) return 'html';
  if (/^\s*[\[{]/.test(s)) { try { JSON.parse(s); return 'json'; } catch {} }
  if (/@media|@import|\{[^{}]*:[^{};]+;?\s*\}/.test(s) && !/<\w/.test(s)) return 'css';
  if (/\blocal\s+\w+\s*=|\bthen\b[\s\S]*\bend\b/.test(s)) return 'lua';
  if (/\b(const|let|var|function|import|export)\b/.test(s)) return 'javascript';
  return 'text';
}
async function analyze({ source = '', type = 'auto', decode = true }) {
  source = String(source);
  if (source.length > 2_000_000) throw Object.assign(new Error('Source is larger than 2 MB.'), { status: 413 });
  const t = type === 'auto' ? detect(source) : type.toLowerCase();
  const findings = [];
  let formatted = null;
  const decoded = decode === false ? { text: source, notes: [] } : staticDecode(source);
  const analysisSource = decoded.text;
  if (['js','javascript'].includes(t)) {
    try {
      let ast;
      try { ast = acorn.parse(analysisSource, { ecmaVersion: 'latest', sourceType: 'module', allowHashBang: true }); }
      catch { ast = acorn.parse(analysisSource, { ecmaVersion: 'latest', sourceType: 'script', allowHashBang: true }); }
      let functions = 0, calls = 0, imports = 0, strings = 0;
      (function walk(n){
        if (!n || typeof n !== 'object') return;
        if (/Function/.test(n.type)) functions++;
        if (n.type === 'CallExpression') calls++;
        if (n.type === 'ImportDeclaration' || (n.type === 'ExportNamedDeclaration' && n.source)) imports++;
        if (n.type === 'Literal' && typeof n.value === 'string') strings++;
        for (const v of Object.values(n)) { if (Array.isArray(v)) v.forEach(walk); else if (v && typeof v === 'object' && typeof v.type === 'string') walk(v); }
      })(ast);
      findings.push({ engine: 'Acorn AST', ok: true, message: `Valid JavaScript syntax. ${functions} function nodes, ${calls} call expressions, ${imports} module references, ${strings} string literals.` });
    } catch (e) {
      findings.push({ engine: 'Acorn AST', ok: false, message: `Syntax issue at line ${e.loc?.line || '?'}: ${e.message}` });
    }
    try { formatted = await prettier.format(analysisSource, { parser: 'babel', semi: true, singleQuote: true }); }
    catch (e) { findings.push({ engine: 'Prettier', ok: false, message: e.message }); }
  } else if (t === 'css') {
    try {
      const root = postcss.parse(analysisSource);
      let rules = 0, declarations = 0;
      root.walkRules(() => rules++); root.walkDecls(() => declarations++);
      findings.push({ engine: 'PostCSS', ok: true, message: `Valid CSS parse. ${rules} rules and ${declarations} declarations.` });
    } catch (e) { findings.push({ engine: 'PostCSS', ok: false, message: `Line ${e.line || '?'}: ${e.reason || e.message}` }); }
    try { formatted = await prettier.format(analysisSource, { parser: 'css' }); }
    catch (e) { findings.push({ engine: 'Prettier', ok: false, message: e.message }); }
  } else if (t === 'html') {
    const $ = cheerio.load(analysisSource);
    const missingAlt = $('img:not([alt])').length;
    findings.push({ engine: 'Cheerio HTML parser', ok: true, message: `${$(' *').length} elements, ${$('script').length} script tags, ${$('link[rel~="stylesheet"]').length} stylesheets.` });
    findings.push({ engine: 'SEO / Accessibility', ok: !!$('title').text().trim() && !missingAlt, message: `Title: ${$('title').text().trim() ? 'present' : 'missing'}; description: ${$('meta[name="description"]').attr('content') ? 'present' : 'missing'}; images missing alt: ${missingAlt}.` });
    try { formatted = await prettier.format(analysisSource, { parser: 'html' }); }
    catch (e) { findings.push({ engine: 'Prettier', ok: false, message: e.message }); }
  } else if (t === 'json') {
    try { JSON.parse(analysisSource); findings.push({ engine: 'JSON.parse', ok: true, message: 'Valid JSON.' }); formatted = await prettier.format(analysisSource, { parser: 'json' }); }
    catch (e) { findings.push({ engine: 'JSON.parse', ok: false, message: e.message }); }
  } else if (t === 'lua' || t === 'luau') {
    try {
      const ast = luaparse.parse(analysisSource, { luaVersion: '5.3', comments: true, scope: true });
      findings.push({ engine: 'Lua parser', ok: true, message: `Lua syntax parsed. ${ast.body.length} top-level statements.` });
    } catch (e) { findings.push({ engine: 'Lua parser', ok: false, message: e.message }); }
  } else {
    findings.push({ engine: 'Type detector', ok: true, message: `Detected ${t}. Static transforms available: ${decoded.notes.join(', ') || 'none'}.` });
  }
  return {
    type: t, findings, formatted,
    decoded: decoded.text, transforms: decoded.notes,
    disclaimer: 'Static analysis only. This tool does not execute downloaded or submitted code and cannot guarantee full deobfuscation.'
  };
}

// =====================================================================
// Router
// =====================================================================
module.exports = async function handler(req, res) {
  const url = new URL(req.url, `http://${req.headers.host || 'localhost'}`);
  const pathname = url.pathname;

  try {
    // -------- /api/health --------
    if (req.method === 'GET' && (pathname === '/api/health' || pathname === '/api' || pathname === '/api/' || pathname === '/api/index.js')) {
      return send(res, 200, {
        ok: true, service: 'MARAWAN APP', version: VERSION, node: process.version,
        limits: { pages: MAX_PAGES, assets: MAX_ASSETS, fileBytes: MAX_FILE, totalBytes: MAX_TOTAL },
        engines: ['Cheerio HTML parser','Acorn JavaScript AST','PostCSS','Prettier','Lua parser','Static escape decoder','Text-only Base64 decoder','JSZip','HTTP snapshot engine'],
        browserRendering: false,
        browserMode: 'off',
        browserUnavailableReason: 'Playwright Chromium is not available on this Vercel deployment; HTTP fallback is used.',
        snapshotCacheMinutes: SNAP_TTL / 60000
      });
    }

    // -------- /api/scan --------
    if (req.method === 'POST' && pathname === '/api/scan') {
      if (rateLimit(req, res)) return;
      const body = await readBody(req);
      if (typeof body.url !== 'string' || body.url.length > 2048) return send(res, 400, { error: 'Enter a valid website URL (maximum 2048 characters).' });
      let target;
      try { target = new URL(body.url.includes('://') ? body.url : 'https://' + body.url); }
      catch { return send(res, 400, { error: 'Invalid website URL.' }); }
      if (!['http:','https:'].includes(target.protocol)) return send(res, 400, { error: 'Only HTTP and HTTPS websites are supported.' });

      let snap;
      try { snap = await buildSnapshot(target.href); }
      catch (e) { return send(res, e.status && e.status < 500 ? e.status : 502, { error: e.message }); }

      if (!snap.pages.length) return send(res, 502, { error: 'No public HTML page could be retrieved.', details: snap.errors.slice(0, 20) });
      const main = snap.pages[0];
      const htmlAnalysis = await analyze({ source: main.html, type: 'html' });
      const snapshotId = await saveSnapshot(snap);

      return send(res, 200, {
        ok: true, snapshotId, target: main.url, title: main.title,
        pages: snap.pages.map(p => ({ url: p.url, title: p.title, path: p.localPath, rendered: !!p.rendered })),
        browserRendered: !!snap.browserRendered,
        assets: snap.assetCount, bytes: snap.totalBytes, files: snap.files.size,
        errors: snap.errors, findings: htmlAnalysis.findings,
        limits: { pages: MAX_PAGES, assets: MAX_ASSETS, fileBytes: MAX_FILE, totalBytes: MAX_TOTAL },
        notes: [
          'Snapshot includes publicly accessible client-side resources only.',
          'Server-side code, databases, authenticated content and runtime-only data are not downloadable.',
          'Browser rendering is disabled on this deployment; HTTP fallback was used. JavaScript-rendered SPAs may be incomplete.',
          'The ZIP includes a separate runnable Node.js starter backend scaffold; it does not reproduce the target site backend or its data.',
          'The ZIP export uses this exact scan result and does not repeat the scan.'
        ]
      });
    }

    // -------- /api/analyze --------
    if (req.method === 'POST' && pathname === '/api/analyze') {
      if (rateLimit(req, res)) return;
      const body = await readBody(req);
      try { return send(res, 200, await analyze(body)); }
      catch (e) { return send(res, e.status || 500, { error: e.message }); }
    }

    // -------- /api/export --------
    if (req.method === 'POST' && pathname === '/api/export') {
      if (rateLimit(req, res)) return;
      const body = await readBody(req);
      const snap = await loadSnapshot(body.snapshotId);
      if (!snap) return send(res, 410, { error: 'This scan has expired or is unavailable. Run the scan again, then export within 10 minutes.' });

      const zip = new JSZip();
      for (const [name, data] of snap.files) zip.file(name, data);

      zip.file('backend/package.json', JSON.stringify({
        name: 'marawan-generated-backend', version: '2.0.0', private: true,
        description: 'Runnable Node.js backend generated by MARAWAN APP',
        scripts: { start: 'node server.js' }, engines: { node: '>=20' }
      }, null, 2));

      zip.file('backend/server.js', `// MARAWAN APP — generated application backend (Node.js 20+)
'use strict';
const http = require('node:http');
const fs = require('node:fs/promises');
const path = require('node:path');
const crypto = require('node:crypto');
const PORT = Number(process.env.PORT || 3001);
const HOST = process.env.HOST || '0.0.0.0';
const API_KEY = process.env.API_KEY || '';
const DB_DIR = path.join(__dirname, 'data');
const DB_FILE = path.join(DB_DIR, 'store.json');
const MAX_BODY = 1024 * 1024;
const buckets = new Map();
let store = {};
const send = (res, code, data) => { const body = JSON.stringify(data); res.writeHead(code, {'content-type':'application/json; charset=utf-8','cache-control':'no-store','x-content-type-options':'nosniff','content-length':Buffer.byteLength(body)}); res.end(body); };
async function persist(){ await fs.mkdir(DB_DIR,{recursive:true}); const tmp=DB_FILE+'.tmp'; await fs.writeFile(tmp,JSON.stringify(store,null,2),'utf8'); await fs.rename(tmp,DB_FILE); }
async function body(req){ let n=0, chunks=[]; for await(const c of req){ n+=c.length; if(n>MAX_BODY) throw Object.assign(new Error('Body too large (1 MB maximum).'),{status:413}); chunks.push(c); } if(!n)return {}; try { const v=JSON.parse(Buffer.concat(chunks).toString('utf8')); if(!v||Array.isArray(v)||typeof v!=='object') throw 0; return v; } catch { throw Object.assign(new Error('Send a valid JSON object.'),{status:400}); } }
function limited(req,res){ const ip=req.socket.remoteAddress||'unknown', now=Date.now(); let b=buckets.get(ip)||{start:now,count:0}; if(now-b.start>60000)b={start:now,count:0}; b.count++; buckets.set(ip,b); if(b.count>100){send(res,429,{error:'Rate limit exceeded. Retry in one minute.'});return true;} return false; }
function authorized(req){ if(!API_KEY)return false; const h=req.headers.authorization||''; const supplied=h.startsWith('Bearer ')?h.slice(7):''; return supplied.length===API_KEY.length && crypto.timingSafeEqual(Buffer.from(supplied),Buffer.from(API_KEY)); }
const server=http.createServer(async(req,res)=>{
 try {
  if(limited(req,res))return;
  const u=new URL(req.url,'http://localhost');
  if(req.method==='OPTIONS'){res.writeHead(204,{'access-control-allow-methods':'GET,POST,PATCH,DELETE,OPTIONS','access-control-allow-headers':'content-type,authorization','access-control-max-age':'600'});return res.end();}
  if(req.method==='GET'&&u.pathname==='/api/health')return send(res,200,{ok:true,service:'MARAWAN generated backend',storage:'persistent-json',uptime:Math.round(process.uptime()),time:new Date().toISOString()});
  if(req.method==='GET'&&u.pathname==='/api/info')return send(res,200,{name:'MARAWAN API',version:'2.0.0',routes:['GET /api/health','GET /api/info','GET /api/data/:collection','POST /api/data/:collection','PATCH /api/data/:collection/:id','DELETE /api/data/:collection/:id'],writesRequireBearerKey:true});
  const m=u.pathname.match(/^\\/api\\/data\\/([a-zA-Z][a-zA-Z0-9_-]{0,39})(?:\\/([a-f0-9-]{36}))?$/i);
  if(!m)return send(res,404,{error:'Route not found'});
  const collection=m[1], id=m[2]; store[collection] ||= [];
  if(req.method==='GET'&&!id){const limit=Math.min(100,Math.max(1,Number(u.searchParams.get('limit')||50)));return send(res,200,{collection,count:store[collection].length,items:store[collection].slice(-limit).reverse()});}
  if(!['POST','PATCH','DELETE'].includes(req.method))return send(res,405,{error:'Method not allowed'});
  if(!authorized(req))return send(res,401,{error:'Write access requires Authorization: Bearer <API_KEY>.'});
  if(req.method==='POST'&&!id){const data=await body(req);const item={id:crypto.randomUUID(),...data,createdAt:new Date().toISOString(),updatedAt:new Date().toISOString()};delete item.__proto__;store[collection].push(item);await persist();return send(res,201,{ok:true,item});}
  const index=store[collection].findIndex(x=>x.id===id); if(index<0)return send(res,404,{error:'Record not found'});
  if(req.method==='DELETE'){store[collection].splice(index,1);await persist();return send(res,200,{ok:true,deleted:id});}
  const patch=await body(req); delete patch.id; delete patch.createdAt; store[collection][index]={...store[collection][index],...patch,updatedAt:new Date().toISOString()}; await persist(); return send(res,200,{ok:true,item:store[collection][index]});
 } catch(e){console.error('[api]',e);return send(res,e.status||500,{error:e.status?e.message:'Internal server error'});}
});
(async()=>{try{await fs.mkdir(DB_DIR,{recursive:true});store=JSON.parse(await fs.readFile(DB_FILE,'utf8'));}catch(e){if(e.code!=='ENOENT')throw e;store={};await persist();}server.listen(PORT,HOST,()=>console.log('MARAWAN backend listening on '+HOST+':'+PORT));})();
process.on('SIGTERM',()=>server.close(()=>process.exit(0)));
`);

      zip.file('backend/.env.example', 'PORT=3001\nHOST=0.0.0.0\nAPI_KEY=replace-with-a-long-random-secret\n');
      zip.file('backend/.gitignore', 'node_modules/\n.env\ndata/store.json\n');
      zip.file('backend/data/.gitkeep', '');
      zip.file('backend/README.txt',
`MARAWAN GENERATED BACKEND v2

This is a new runnable backend scaffold, not the private backend belonging to the scanned website.

REQUIREMENTS: Node.js 20+ (no external npm dependencies).
START: cd backend && cp .env.example .env, set a strong API_KEY, then npm start.
HEALTH: GET /api/health
INFO:   GET /api/info
LIST:   GET /api/data/:collection
CREATE: POST /api/data/:collection (Bearer API_KEY required)
UPDATE: PATCH /api/data/:collection/:id (Bearer API_KEY required)
DELETE: DELETE /api/data/:collection/:id (Bearer API_KEY required)

Records persist in backend/data/store.json.`);

      zip.file('MARAWAN-REPORT.json', JSON.stringify({
        tool: 'MARAWAN APP', version: VERSION,
        target: snap.pages?.[0]?.url || 'unknown',
        createdAt: new Date().toISOString(),
        pages: snap.pages || [],
        browserRendered: !!snap.browserRendered,
        assetCount: snap.assetCount,
        totalBytes: snap.totalBytes,
        fileCount: snap.fileCount,
        errors: snap.errors,
        limitations: [
          'Public client-side snapshot only.',
          'No private server-side source, database, login-only content or runtime-generated state.',
          'Browser rendering disabled on Vercel; HTTP fallback used. JS-rendered SPAs may be incomplete.'
        ]
      }, null, 2));

      const buffer = await zip.generateAsync({ type: 'nodebuffer', compression: 'DEFLATE', compressionOptions: { level: 6 } });
      res.writeHead(200, {
        'Content-Type': 'application/zip',
        'Content-Disposition': 'attachment; filename="marawan-website-snapshot.zip"',
        'Content-Length': buffer.length,
        'Cache-Control': 'no-store',
        'X-Content-Type-Options': 'nosniff'
      });
      return res.end(buffer);
    }

    // -------- not found --------
    return send(res, 404, { error: 'Not found' });
  } catch (e) {
    console.error('[MARAWAN]', e);
    if (!res.headersSent) {
      return send(res, e.status || 500, {
        error: e.name === 'AbortError'
          ? 'Remote request timed out.'
          : (e.status && e.status < 500 ? e.message : 'The server could not complete this request.')
      });
    }
    res.destroy();
  }
};