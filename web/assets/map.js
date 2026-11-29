/* Unsolved Science — interactive Science Map.
   A high-DPI canvas star chart: every subfield is a star, grouped into field constellations
   around six domain nebulae. Spring camera, momentum pan, cursor-centred zoom, pinch, live search
   with fly-to, filters, hover card and a slide-over inspector with the matching open problems.
   Depends on globals from /assets/app.js (state, t, ui, esc, tierLabel, impactLabel, ensureShard...). */
(function () {
  "use strict";

  const DOMAINS = [
    { name: "Physical Sciences", rgb: [41, 151, 255] },
    { name: "Formal Sciences", rgb: [191, 90, 242] },
    { name: "Life Sciences", rgb: [48, 209, 88] },
    { name: "Health Sciences", rgb: [255, 55, 95] },
    { name: "Social Sciences", rgb: [255, 159, 10] },
    { name: "Arts & Humanities", rgb: [100, 210, 255] }
  ];
  const TIERS = ["tier1_formal", "tier2_simulation", "tier3_hybrid_lab"];
  const MIN_Z = 0.08, MAX_Z = 7;
  const RM = typeof REDUCED_MOTION !== "undefined" && REDUCED_MOTION;

  const S = {
    built: false, canvas: null, ctx: null, stage: null, W: 0, H: 0, dpr: 1,
    cam: { x: 0, y: 0, z: 0.3 }, tgt: { x: 0, y: 0, z: 0.3 }, vel: { x: 0, y: 0 },
    hubs: [], fields: [], subs: [], all: [], edges: [], spokes: [], ring: [], stars: [], bounds: null,
    byId: new Map(), hover: null, selected: null, matches: null, query: "",
    domOn: new Set(DOMAINS.map(d => d.name)), tierOn: new Set(TIERS),
    pointers: new Map(), drag: null, pinch: null, t0: performance.now(), last: performance.now(),
    sprites: {}, mouse: null, resultIdx: -1, inspToken: 0
  };

  // ---------- utils ----------
  function hash(str) { let h = 2166136261; for (let i = 0; i < str.length; i++) { h ^= str.charCodeAt(i); h = Math.imul(h, 16777619); } return h >>> 0; }
  function rng(seed) { let a = hash(String(seed)) || 1; return () => { a |= 0; a = (a + 0x6D2B79F5) | 0; let t = Math.imul(a ^ (a >>> 15), 1 | a); t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t; return ((t ^ (t >>> 14)) >>> 0) / 4294967296; }; }
  const clamp = (v, a, b) => Math.max(a, Math.min(b, v));
  const rgba = (rgb, a) => `rgba(${rgb[0]},${rgb[1]},${rgb[2]},${a})`;
  const mix = (rgb, w) => rgb.map(c => Math.round(c + (255 - c) * w));
  const domName = d => (t().domains && t().domains[d]) || d;
  const fmt = n => Number(n || 0).toLocaleString(state.lang === "fr" ? "fr-FR" : undefined);
  const isMobile = () => S.W < 780;

  function sprite(rgb, soft) {
    const key = rgb.join(",") + (soft ? "s" : "");
    if (S.sprites[key]) return S.sprites[key];
    const size = soft ? 256 : 96, c = document.createElement("canvas");
    c.width = c.height = size;
    const g = c.getContext("2d"), r = size / 2;
    const gr = g.createRadialGradient(r, r, 0, r, r, r);
    if (soft) { gr.addColorStop(0, rgba(rgb, 0.55)); gr.addColorStop(0.35, rgba(rgb, 0.2)); gr.addColorStop(0.7, rgba(rgb, 0.05)); gr.addColorStop(1, rgba(rgb, 0)); }
    else { gr.addColorStop(0, rgba(rgb, 1)); gr.addColorStop(0.12, rgba(rgb, 0.65)); gr.addColorStop(0.35, rgba(rgb, 0.16)); gr.addColorStop(1, rgba(rgb, 0)); }
    g.fillStyle = gr; g.fillRect(0, 0, size, size);
    return (S.sprites[key] = c);
  }

  // ---------- layout ----------
  function build() {
    const byDom = new Map(DOMAINS.map(d => [d.name, new Map()]));
    for (const s of state.subfields) {
      const m = byDom.get(s.domain); if (!m) continue;
      if (!m.has(s.field)) m.set(s.field, []);
      m.get(s.field).push(s);
    }
    const RX = 900, RY = 640;
    DOMAINS.forEach((d, i) => {
      const a = -Math.PI / 2 + i * (Math.PI * 2 / DOMAINS.length);
      const hub = { kind: "hub", id: "domain:" + d.name, domain: d.name, rgb: d.rgb, x: 0, y: 0, a, r: 15, fields: [], subs: [], researchers: 0, vis: 1, phase: i * 1.7, blobs: [] };
      const fields = [...byDom.get(d.name).entries()].sort((p, q) => q[1].length - p[1].length);
      const frs = fields.map(([, arr]) => 25 * Math.sqrt(arr.length) + 34);
      const circ = frs.reduce((s, r) => s + 2 * r + 40, 0);
      const ringR = fields.length === 1 ? 0 : Math.max(200, circ / (Math.PI * 2));
      let acc = 0;
      fields.forEach(([fname, arr], j) => {
        const fr = frs[j];
        const ang = a + ((acc + fr + 20) / circ) * Math.PI * 2 + 0.6; acc += 2 * fr + 40;
        const fx = hub.x + Math.cos(ang) * ringR, fy = hub.y + Math.sin(ang) * ringR;
        const field = { kind: "field", id: "field:" + d.name + ":" + fname, name: fname, domain: d.name, rgb: d.rgb, hub, x: fx, y: fy, r: 4, R: fr, subs: [], vis: 1, phase: j };
        arr.sort((p, q) => q.researchers_world - p.researchers_world);
        arr.forEach((s, k) => {
          const rnd = rng(s.id);
          const rad = k === 0 ? 0 : 23 * Math.sqrt(k + 0.4) + rnd() * 6;
          const th = k * 2.39996 + rnd() * 0.5;
          const lr = Math.log10(Math.max(100, s.researchers_world || 100));
          const n = {
            kind: "sub", id: s.id, sf: s, name: s.subfield, domain: d.name, field, hub, rgb: d.rgb, tier: s.tier,
            x: fx + Math.cos(th) * rad, y: fy + Math.sin(th) * rad, r: 2.6 + (lr - 2.4) * 2.1,
            phase: rnd() * Math.PI * 2, amp: 1.2 + rnd() * 2.2, speed: 0.22 + rnd() * 0.3, vis: 1, rel: [], links: [],
            hay: `${s.subfield} ${s.field} ${s.domain} ${(s.openalex_topics || []).map(x => x.name).join(" ")} ${(s.top_tasks || []).map(x => x.task).join(" ")}`.toLowerCase()
          };
          field.subs.push(n); hub.subs.push(n); S.subs.push(n);
          hub.researchers += s.researchers_world || 0;
        });
        hub.fields.push(field); S.fields.push(field);
      });
      const rb = rng("neb" + d.name);
      for (let b = 0; b < 4; b++) hub.blobs.push({ dx: (rb() - 0.5) * 380, dy: (rb() - 0.5) * 300, s: 520 + rb() * 520, a: 0.18 + rb() * 0.16, ph: rb() * 6 });
      hub.ext = Math.max(60, ...hub.subs.map(s => Math.hypot(s.x - hub.x, s.y - hub.y)));
      S.hubs.push(hub);
    });
    // place each domain cluster on an ellipse (rotated for portrait screens), then relax overlaps
    const portrait = S.H > S.W * 1.1;
    const pos = S.hubs.map(h => portrait ? { x: Math.cos(h.a) * RY * 0.8, y: Math.sin(h.a) * RX * 1.15 } : { x: Math.cos(h.a) * RX, y: Math.sin(h.a) * RY });
    for (let it = 0; it < 400; it++) {
      for (let i = 0; i < pos.length; i++) for (let j = i + 1; j < pos.length; j++) {
        const dx = pos[j].x - pos[i].x, dy = pos[j].y - pos[i].y, d = Math.hypot(dx, dy) || 1;
        const min = S.hubs[i].ext + S.hubs[j].ext + 170;
        if (d < min) { const p = (min - d) / 2 / d; pos[i].x -= dx * p; pos[i].y -= dy * p; pos[j].x += dx * p; pos[j].y += dy * p; }
      }
      for (const p of pos) { p.x *= 0.997; p.y *= 0.997; }
    }
    S.hubs.forEach((h, i) => {
      const p = pos[i];
      h.x += p.x; h.y += p.y;
      h.fields.forEach(f => { f.x += p.x; f.y += p.y; });
      h.subs.forEach(n => { n.x += p.x; n.y += p.y; });
    });
    S.all = [...S.hubs, ...S.fields, ...S.subs];
    S.all.forEach(n => S.byId.set(n.id, n));

    // constellations: minimum spanning tree inside each field + anchor to the field star
    for (const f of S.fields) {
      const pts = f.subs; if (!pts.length) continue;
      const inT = new Set([0]); const best = pts.map((p, i) => [Math.hypot(p.x - pts[0].x, p.y - pts[0].y), 0]);
      while (inT.size < pts.length) {
        let bi = -1, bd = Infinity;
        for (let i = 0; i < pts.length; i++) if (!inT.has(i) && best[i][0] < bd) { bd = best[i][0]; bi = i; }
        inT.add(bi); addEdge(pts[bi], pts[best[bi][1]], "mst");
        for (let i = 0; i < pts.length; i++) if (!inT.has(i)) { const dd = Math.hypot(pts[i].x - pts[bi].x, pts[i].y - pts[bi].y); if (dd < best[i][0]) best[i] = [dd, bi]; }
      }
      addEdge(f, pts[0], "anchor");
      S.spokes.push({ a: f.hub, b: f });
    }
    // related subfields: TF-IDF cosine similarity over names, research topics and frontier tasks
    const STOP = new Set("with from that this their into using based study studies analysis research data model models systems system methods method approaches approach development applications application towards various between among within under over other more than such which these those through about across".split(" "));
    const docs = S.subs.map(n => {
      const txt = `${n.sf.subfield} ${n.sf.subfield} ${(n.sf.openalex_topics || []).map(x => x.name).join(" ")} ${(n.sf.top_tasks || []).map(x => x.task).join(" ")}`.toLowerCase();
      const tf = new Map();
      for (const w of txt.split(/[^a-z0-9]+/)) if (w.length > 3 && !STOP.has(w)) tf.set(w, (tf.get(w) || 0) + 1);
      return tf;
    });
    const df = new Map();
    docs.forEach(d => d.forEach((_, w) => df.set(w, (df.get(w) || 0) + 1)));
    const vecs = docs.map(d => {
      const v = new Map(); let norm = 0;
      d.forEach((c, w) => { const x = (1 + Math.log(c)) * Math.log(docs.length / df.get(w)); v.set(w, x); norm += x * x; });
      norm = Math.sqrt(norm) || 1; v.forEach((x, w) => v.set(w, x / norm));
      return v;
    });
    S.subs.forEach((n, i) => {
      const scored = [];
      S.subs.forEach((m, j) => {
        if (i === j) return;
        let dot = 0; const [sm, lg] = vecs[i].size < vecs[j].size ? [vecs[i], vecs[j]] : [vecs[j], vecs[i]];
        sm.forEach((x, w) => { const y = lg.get(w); if (y) dot += x * y; });
        if (m.field === n.field) dot += 0.04;
        if (dot > 0.06) scored.push([dot, m]);
      });
      scored.sort((p, q) => q[0] - p[0]);
      n.rel = scored.slice(0, 6).map(x => x[1]);
      n.relScore = scored.slice(0, 6).map(x => x[0]);
    });
    S.subs.forEach(n => n.rel.forEach((m, k) => { if (k < 4 && m.field !== n.field && !n.links.some(e => e.a === m || e.b === m)) addEdge(n, m, "cross"); }));
    for (let i = 0; i < S.hubs.length; i++) S.ring.push({ a: S.hubs[i], b: S.hubs[(i + 1) % S.hubs.length] });

    // bounds
    let x0 = Infinity, y0 = Infinity, x1 = -Infinity, y1 = -Infinity;
    S.subs.forEach(n => { x0 = Math.min(x0, n.x); y0 = Math.min(y0, n.y); x1 = Math.max(x1, n.x); y1 = Math.max(y1, n.y); });
    S.bounds = { x0, y0, x1, y1 };
    // starfield (3 parallax layers)
    const rs = rng("stars");
    for (let L = 0; L < 3; L++) for (let i = 0; i < 260; i++) S.stars.push({ L, x: rs() * 2400, y: rs() * 2400, r: (0.35 + rs() * (L === 2 ? 1.1 : 0.7)), a: 0.25 + rs() * 0.6, ph: rs() * 6, sp: 0.4 + rs() * 1.4 });
    S.built = true;
  }
  function addEdge(a, b, kind) {
    const e = { a, b, kind };
    S.edges.push(e);
    if (a.links) a.links.push(e);
    if (b.links) b.links.push(e);
  }

  // ---------- camera ----------
  const toScreen = (x, y) => [(x - S.cam.x) * S.cam.z + S.W / 2, (y - S.cam.y) * S.cam.z + S.H / 2];
  const toWorld = (sx, sy, cam) => { cam = cam || S.cam; return [(sx - S.W / 2) / cam.z + cam.x, (sy - S.H / 2) / cam.z + cam.y]; };
  function insets() {
    const insp = S.selected && isMobile() ? S.H * 0.56 : 0;
    const right = S.selected && !isMobile() ? Math.min(420, S.W * 0.34) + 24 : 24;
    return { top: isMobile() ? 150 : 150, bottom: (isMobile() ? 92 : 165) + insp, left: isMobile() ? 16 : 40, right: right + (isMobile() ? 0 : 60) };
  }
  function flyToBox(x0, y0, x1, y1, maxZ) {
    const ins = insets();
    const w = Math.max(60, x1 - x0), h = Math.max(60, y1 - y0);
    const z = clamp(Math.min((S.W - ins.left - ins.right) / w, (S.H - ins.top - ins.bottom) / h), MIN_Z, maxZ || MAX_Z);
    const cx = (x0 + x1) / 2, cy = (y0 + y1) / 2;
    flyTo(cx - ((ins.left - ins.right) / 2) / z, cy - ((ins.top - ins.bottom) / 2) / z, z);
  }
  function flyTo(x, y, z) {
    S.vel.x = S.vel.y = 0;
    S.tgt.x = x; S.tgt.y = y; S.tgt.z = clamp(z, MIN_Z, MAX_Z);
    if (RM) Object.assign(S.cam, S.tgt);
  }
  function fitAll() { const b = S.bounds; flyToBox(b.x0 - 120, b.y0 - 160, b.x1 + 120, b.y1 + 120); }
  function zoomAt(sx, sy, f) {
    const z0 = S.tgt.z, z1 = clamp(z0 * f, MIN_Z, MAX_Z);
    const [wx, wy] = toWorld(sx, sy, S.tgt);
    S.tgt.x = wx - (sx - S.W / 2) / z1; S.tgt.y = wy - (sy - S.H / 2) / z1; S.tgt.z = z1;
    if (RM) Object.assign(S.cam, S.tgt);
  }
  function focusNode(n) {
    if (n.kind === "hub") { const xs = n.subs.map(s => s.x), ys = n.subs.map(s => s.y); flyToBox(Math.min(...xs) - 60, Math.min(...ys) - 60, Math.max(...xs) + 60, Math.max(...ys) + 60, 1.4); }
    else if (n.kind === "field") { const xs = n.subs.map(s => s.x), ys = n.subs.map(s => s.y); flyToBox(Math.min(...xs) - 50, Math.min(...ys) - 50, Math.max(...xs) + 50, Math.max(...ys) + 50, 3.2); }
    else { const pad = 110; flyToBox(n.x - pad, n.y - pad, n.x + pad, n.y + pad, Math.max(2.4, Math.min(3.4, S.tgt.z))); }
  }

  // ---------- visibility ----------
  function passes(n) {
    if (!S.domOn.has(n.domain)) return false;
    if (n.kind === "sub" && !S.tierOn.has(n.tier)) return false;
    return true;
  }
  function targetVis(n) {
    if (!passes(n)) return 0.07;
    if (S.matches && n.kind === "sub" && !S.matches.has(n)) return 0.18;
    return 1;
  }

  // ---------- render loop ----------
  function resize() {
    const r = S.stage.getBoundingClientRect();
    S.dpr = Math.min(2.5, window.devicePixelRatio || 1);
    S.W = Math.max(1, r.width); S.H = Math.max(1, r.height);
    S.canvas.width = Math.round(S.W * S.dpr); S.canvas.height = Math.round(S.H * S.dpr);
    S.canvas.style.width = S.W + "px"; S.canvas.style.height = S.H + "px";
  }
  function frame(now) {
    const dt = Math.min(0.05, Math.max(0.001, (now - S.last) / 1000)); S.last = now;
    const time = RM ? 0 : (now - S.t0) / 1000;
    if (!S.drag && !S.pinch && Math.abs(S.vel.x) + Math.abs(S.vel.y) > 0.5) {
      S.tgt.x += S.vel.x * dt; S.tgt.y += S.vel.y * dt;
      const f = Math.exp(-dt * 4); S.vel.x *= f; S.vel.y *= f;
    }
    const k = (S.drag || S.pinch || RM) ? 1 : 1 - Math.exp(-dt * 5.5);
    S.cam.x += (S.tgt.x - S.cam.x) * k; S.cam.y += (S.tgt.y - S.cam.y) * k;
    S.cam.z = Math.exp(Math.log(S.cam.z) + (Math.log(S.tgt.z) - Math.log(S.cam.z)) * k);
    const kv = RM ? 1 : 1 - Math.exp(-dt * 7);
    for (const n of S.all) n.vis += (targetVis(n) - n.vis) * kv;
    draw(time);
    requestAnimationFrame(frame);
  }

  function draw(time) {
    const c = S.ctx, W = S.W, H = S.H, z = S.cam.z;
    c.setTransform(S.dpr, 0, 0, S.dpr, 0, 0);
    c.globalCompositeOperation = "source-over"; c.globalAlpha = 1;
    const bg = c.createRadialGradient(W * 0.5, H * 0.45, 0, W * 0.5, H * 0.5, Math.max(W, H) * 0.75);
    bg.addColorStop(0, "#07080f"); bg.addColorStop(0.6, "#020205"); bg.addColorStop(1, "#000");
    c.fillStyle = bg; c.fillRect(0, 0, W, H);

    // parallax starfield
    const par = [0.04, 0.09, 0.16];
    for (const s of S.stars) {
      const tile = 2400, p = par[s.L];
      let x = (s.x - S.cam.x * z * p) % tile; if (x < 0) x += tile;
      let y = (s.y - S.cam.y * z * p) % tile; if (y < 0) y += tile;
      for (let ox = x; ox < W; ox += tile) for (let oy = y; oy < H; oy += tile) {
        c.globalAlpha = s.a * (0.65 + 0.35 * Math.sin(time * s.sp + s.ph));
        c.fillStyle = "#fff"; c.fillRect(ox, oy, s.r * 1.6, s.r * 1.6);
      }
    }
    c.globalAlpha = 1;

    // drifted positions
    for (const n of S.subs) { n.px = n.x + Math.sin(time * n.speed + n.phase) * n.amp; n.py = n.y + Math.cos(time * n.speed * 0.8 + n.phase) * n.amp; [n.sx, n.sy] = toScreen(n.px, n.py); }
    for (const n of S.fields) { n.px = n.x; n.py = n.y; [n.sx, n.sy] = toScreen(n.x, n.y); }
    for (const n of S.hubs) { n.px = n.x; n.py = n.y; [n.sx, n.sy] = toScreen(n.x, n.y); }

    // nebulae
    c.globalCompositeOperation = "lighter";
    for (const h of S.hubs) {
      const spr = sprite(h.rgb, true);
      for (const b of h.blobs) {
        const [bx, by] = toScreen(h.x + b.dx, h.y + b.dy); const sz = b.s * z;
        if (bx + sz < 0 || bx - sz > W || by + sz < 0 || by - sz > H) continue;
        c.globalAlpha = b.a * (0.82 + 0.18 * Math.sin(time * 0.25 + b.ph)) * (0.25 + 0.75 * h.vis);
        c.drawImage(spr, bx - sz, by - sz, sz * 2, sz * 2);
      }
    }
    { const [cx, cy] = toScreen(0, 0); const sz = 900 * z; c.globalAlpha = 0.22; c.drawImage(sprite([255, 120, 160], true), cx - sz, cy - sz, sz * 2, sz * 2); }
    c.globalAlpha = 1;

    const focus = S.hover || S.selected;
    const focusSet = new Set();
    if (focus) {
      focusSet.add(focus);
      if (focus.kind === "sub") { focus.links.forEach(e => { focusSet.add(e.a); focusSet.add(e.b); }); }
      if (focus.kind === "field") focus.subs.forEach(s => focusSet.add(s));
      if (focus.kind === "hub") focus.subs.forEach(s => focusSet.add(s));
    }

    // inter-domain ring + spokes
    c.globalCompositeOperation = "source-over";
    c.lineWidth = 1;
    for (const e of S.ring) {
      const mx = (e.a.sx + e.b.sx) / 2, my = (e.a.sy + e.b.sy) / 2;
      const [ox, oy] = toScreen(0, 0); const qx = mx + (mx - ox) * 0.18, qy = my + (my - oy) * 0.18;
      c.strokeStyle = "rgba(255,255,255,0.05)"; c.setLineDash([2, 6]);
      c.beginPath(); c.moveTo(e.a.sx, e.a.sy); c.quadraticCurveTo(qx, qy, e.b.sx, e.b.sy); c.stroke();
    }
    c.setLineDash([]);
    for (const e of S.spokes) {
      const a = Math.min(e.a.vis, e.b.vis);
      c.strokeStyle = rgba(e.a.rgb, 0.16 * a + (focus && (focus === e.a || focus === e.b) ? 0.3 : 0));
      c.beginPath(); c.moveTo(e.a.sx, e.a.sy); c.lineTo(e.b.sx, e.b.sy); c.stroke();
    }
    // constellation edges
    for (const e of S.edges) {
      const hot = focus && (focus === e.a || focus === e.b || (focus.kind !== "sub" && focusSet.has(e.a) && focusSet.has(e.b)));
      if (e.kind === "cross" && !hot) continue;
      const a = Math.min(e.a.vis, e.b.vis);
      const ax = e.a.sx, ay = e.a.sy, bx = e.b.sx, by = e.b.sy;
      if ((ax < -50 && bx < -50) || (ax > W + 50 && bx > W + 50) || (ay < -50 && by < -50) || (ay > H + 50 && by > H + 50)) continue;
      if (hot) {
        c.strokeStyle = rgba(mix(e.a.rgb, 0.35), e.kind === "cross" ? 0.55 : 0.75);
        c.lineWidth = e.kind === "cross" ? 1 : 1.4;
        if (e.kind === "cross") { c.setLineDash([3, 5]); c.lineDashOffset = -time * 14; }
      } else {
        c.strokeStyle = rgba(mix(e.a.rgb, 0.5), (e.kind === "anchor" ? 0.1 : 0.17) * a * (focus ? 0.55 : 1));
        c.lineWidth = 1;
      }
      c.beginPath(); c.moveTo(ax, ay); c.lineTo(bx, by); c.stroke();
      c.setLineDash([]);
    }

    // stars
    c.globalCompositeOperation = "lighter";
    for (const n of S.subs) {
      if (n.sx < -40 || n.sx > W + 40 || n.sy < -40 || n.sy > H + 40) continue;
      const big = n.tier === "tier1_formal";
      const pulse = big && !RM ? 1 + 0.28 * Math.sin(time * 2.1 + n.phase) : 1;
      const rr = Math.max(1.1, n.r * Math.pow(z, 0.75));
      const a = n.vis * (focus && !focusSet.has(n) ? 0.45 : 1);
      const g = rr * (big ? 7.5 : 5.5) * pulse * (n === focus ? 1.5 : 1);
      c.globalAlpha = (big ? 0.95 : 0.7) * a;
      c.drawImage(sprite(big ? mix(n.rgb, 0.45) : n.rgb), n.sx - g, n.sy - g, g * 2, g * 2);
      n.sr = rr;
    }
    c.globalCompositeOperation = "source-over";
    for (const n of S.subs) {
      if (n.sx < -20 || n.sx > W + 20 || n.sy < -20 || n.sy > H + 20) continue;
      const a = n.vis * (focus && !focusSet.has(n) ? 0.5 : 1);
      const core = n.tier === "tier1_formal" ? [255, 255, 255] : n.tier === "tier2_simulation" ? mix(n.rgb, 0.55) : mix(n.rgb, 0.15);
      c.globalAlpha = a * (n.tier === "tier3_hybrid_lab" ? 0.8 : 1);
      c.fillStyle = rgba(core, 1);
      c.beginPath(); c.arc(n.sx, n.sy, n.sr * 0.62, 0, Math.PI * 2); c.fill();
    }
    // field anchors
    for (const f of S.fields) {
      c.globalAlpha = 0.6 * f.vis;
      c.strokeStyle = rgba(mix(f.rgb, 0.4), 0.8); c.lineWidth = 1;
      c.beginPath(); c.arc(f.sx, f.sy, Math.max(2.5, 4 * Math.sqrt(z)), 0, Math.PI * 2); c.stroke();
    }
    // hubs
    for (const h of S.hubs) {
      const pulse = RM ? 0 : Math.sin(time * 1.2 + h.phase);
      const rr = clamp(h.r * Math.sqrt(z) * 1.3, 7, 26);
      c.globalCompositeOperation = "lighter"; c.globalAlpha = (0.85 + 0.15 * pulse) * (0.3 + 0.7 * h.vis);
      const g = rr * 5;
      c.drawImage(sprite(mix(h.rgb, 0.3)), h.sx - g, h.sy - g, g * 2, g * 2);
      c.globalCompositeOperation = "source-over"; c.globalAlpha = 0.3 + 0.7 * h.vis;
      c.fillStyle = "#fff"; c.beginPath(); c.arc(h.sx, h.sy, rr * 0.32, 0, Math.PI * 2); c.fill();
      c.strokeStyle = rgba(mix(h.rgb, 0.5), 0.9); c.lineWidth = 1.2;
      c.beginPath(); c.arc(h.sx, h.sy, rr * (0.75 + 0.06 * pulse), 0, Math.PI * 2); c.stroke();
      c.strokeStyle = rgba(h.rgb, 0.35); c.setLineDash([2, 4]); c.lineDashOffset = -time * 6;
      c.beginPath(); c.arc(h.sx, h.sy, rr * 1.25, 0, Math.PI * 2); c.stroke(); c.setLineDash([]);
    }

    // search matches + selection + hover rings
    c.globalAlpha = 1;
    if (S.matches) for (const n of S.matches) {
      if (n.sx < -30 || n.sx > W + 30 || n.sy < -30 || n.sy > H + 30) continue;
      const ph = RM ? 0.5 : (time * 1.4 + n.phase) % 1;
      c.strokeStyle = `rgba(41,151,255,${0.9 * (1 - ph)})`; c.lineWidth = 1.5;
      c.beginPath(); c.arc(n.sx, n.sy, n.sr + 4 + ph * 16, 0, Math.PI * 2); c.stroke();
      c.strokeStyle = "rgba(41,151,255,0.95)"; c.beginPath(); c.arc(n.sx, n.sy, n.sr + 3, 0, Math.PI * 2); c.stroke();
    }
    if (S.selected) {
      const n = S.selected, rr = (n.kind === "sub" ? n.sr : n.kind === "hub" ? clamp(n.r * Math.sqrt(z) * 1.3, 7, 26) : 6) + 9;
      c.strokeStyle = "rgba(255,255,255,0.95)"; c.lineWidth = 1.4; c.setLineDash([6, 5]); c.lineDashOffset = -time * 18;
      c.beginPath(); c.arc(n.sx, n.sy, rr, 0, Math.PI * 2); c.stroke(); c.setLineDash([]);
      c.strokeStyle = "rgba(255,255,255,0.25)"; c.beginPath(); c.arc(n.sx, n.sy, rr + 7, 0, Math.PI * 2); c.stroke();
    }
    if (S.hover && S.hover !== S.selected) {
      const n = S.hover, rr = (n.kind === "sub" ? n.sr : n.kind === "hub" ? clamp(n.r * Math.sqrt(z) * 1.3, 7, 26) : 6) + 6;
      c.strokeStyle = "rgba(255,255,255,0.85)"; c.lineWidth = 1.2;
      c.beginPath(); c.arc(n.sx, n.sy, rr, 0, Math.PI * 2); c.stroke();
    }
    drawLabels(z, focusSet);
  }

  function drawLabels(z, focusSet) {
    const c = S.ctx, W = S.W, H = S.H;
    c.textAlign = "center"; c.textBaseline = "middle";
    const font = "-apple-system, BlinkMacSystemFont, 'SF Pro Text', Inter, 'Segoe UI', Roboto, sans-serif";
    const placed = [];
    const fits = (x, y, w, h) => { for (const r of placed) if (x < r[0] + r[2] && x + w > r[0] && y < r[1] + r[3] && y + h > r[1]) return false; placed.push([x, y, w, h]); return true; };
    // domains (always)
    c.font = `600 ${isMobile() ? 9.5 : 11}px ${font}`;
    if ("letterSpacing" in c) c.letterSpacing = isMobile() ? "1.6px" : "2.5px";
    for (const h of S.hubs) {
      const label = domName(h.domain).toUpperCase();
      const y = Math.min(h.sy - clamp(h.r * Math.sqrt(z) * 1.3, 7, 26) * 1.4 - 26, h.sy - (h.ext + 24) * z - 14);
      const w = c.measureText(label).width + 10;
      fits(h.sx - w / 2, y - 9, w, 30);
      c.globalAlpha = 0.95 * (0.35 + 0.65 * h.vis);
      c.fillStyle = "#fff"; c.shadowColor = "rgba(0,0,0,.9)"; c.shadowBlur = 8;
      c.fillText(label, h.sx, y);
      c.shadowBlur = 0;
      if (isMobile() && z < 0.3) { c.font = `600 9.5px ${font}`; continue; }
      if ("letterSpacing" in c) c.letterSpacing = "0.6px";
      c.font = `500 10px ${font}`; c.globalAlpha = 0.55 * (0.35 + 0.65 * h.vis); c.fillStyle = rgba(mix(h.rgb, 0.5), 1);
      c.fillText(`${h.subs.length} ${ui().insp_subfields.toLowerCase()} · ${fmt((state.manifest?.by_domain || {})[h.domain])} ${ui().insp_problems_n.toLowerCase()}`, h.sx, y + 15);
      c.font = `600 ${isMobile() ? 9.5 : 11}px ${font}`;
      if ("letterSpacing" in c) c.letterSpacing = isMobile() ? "1.6px" : "2.5px";
    }
    if ("letterSpacing" in c) c.letterSpacing = "0px";
    // fields
    if (z > 0.32) {
      const fa = clamp((z - 0.32) / 0.25, 0, 1) * clamp((4 - z) / 1.5, 0, 1);
      c.font = `500 ${z > 1 ? 12 : 11}px ${font}`;
      for (const f of S.fields) {
        if (f.sx < -100 || f.sx > W + 100 || f.sy < -60 || f.sy > H + 60) continue;
        const y = f.sy - (f.R * 0.92) * z - 8;
        const w = c.measureText(f.name).width + 8;
        if (!fits(f.sx - w / 2, y - 8, w, 16)) continue;
        c.globalAlpha = fa * 0.78 * f.vis; c.fillStyle = rgba(mix(f.rgb, 0.6), 1);
        c.shadowColor = "rgba(0,0,0,.95)"; c.shadowBlur = 6;
        c.fillText(f.name, f.sx, y); c.shadowBlur = 0;
      }
    }
    // subfields
    const cand = S.subs.filter(n => n.sx > -40 && n.sx < W + 40 && n.sy > -20 && n.sy < H + 20 && (
      n === S.selected || n === S.hover || (S.matches && S.matches.has(n) && z > 0.5) || (z > 1.05 && n.vis > 0.5) || (focusSet.has(n) && z > 0.7)));
    cand.sort((a, b) => (b === S.selected || b === S.hover ? 1e9 : 0) + (S.matches && S.matches.has(b) ? 1e6 : 0) + b.r - ((a === S.selected || a === S.hover ? 1e9 : 0) + (S.matches && S.matches.has(a) ? 1e6 : 0) + a.r));
    c.font = `500 ${z > 2 ? 12.5 : 11.5}px ${font}`;
    c.textAlign = "left";
    let count = 0;
    for (const n of cand) {
      if (count > 90) break;
      const x = n.sx + n.sr + 7, y = n.sy;
      const w = c.measureText(n.name).width;
      const force = n === S.selected || n === S.hover;
      if (!fits(x - 2, y - 8, w + 4, 16) && !force) continue;
      c.globalAlpha = force ? 1 : 0.82 * n.vis;
      c.fillStyle = force ? "#fff" : "rgba(235,235,245,0.9)";
      c.shadowColor = "rgba(0,0,0,.95)"; c.shadowBlur = 6;
      c.fillText(n.name, x, y); c.shadowBlur = 0;
      count++;
    }
    c.textAlign = "center"; c.globalAlpha = 1;
  }

  // ---------- hit testing & pointer ----------
  function hit(sx, sy) {
    let best = null, bd = Infinity;
    for (const h of S.hubs) { const d = Math.hypot(h.sx - sx, h.sy - sy); const rr = clamp(h.r * Math.sqrt(S.cam.z) * 1.3, 7, 26) + 10; if (d < rr && d < bd) { bd = d; best = h; } }
    if (best) return best;
    for (const n of S.subs) { if (n.vis < 0.3) continue; const d = Math.hypot(n.sx - sx, n.sy - sy); if (d < Math.max(10, (n.sr || 2) + 6) && d < bd) { bd = d; best = n; } }
    if (best) return best;
    for (const f of S.fields) { const d = Math.hypot(f.sx - sx, f.sy - sy); if (d < 10 && d < bd) { bd = d; best = f; } }
    return best;
  }
  function local(e) { const r = S.canvas.getBoundingClientRect(); return [e.clientX - r.left, e.clientY - r.top]; }
  function bindPointer() {
    const cv = S.canvas;
    cv.addEventListener("pointerdown", e => {
      cv.setPointerCapture(e.pointerId);
      const [x, y] = local(e);
      S.pointers.set(e.pointerId, { x, y });
      if (S.pointers.size === 1) { S.drag = { x, y, sx: x, sy: y, moved: 0, t: performance.now(), hist: [[performance.now(), x, y]] }; S.vel.x = S.vel.y = 0; S.tgt.x = S.cam.x; S.tgt.y = S.cam.y; S.tgt.z = S.cam.z; }
      else if (S.pointers.size === 2) startPinch();
    });
    cv.addEventListener("pointermove", e => {
      const [x, y] = local(e);
      if (S.pointers.has(e.pointerId)) S.pointers.set(e.pointerId, { x, y });
      if (S.pinch) { updatePinch(); return; }
      if (S.drag) {
        const dx = x - S.drag.x, dy = y - S.drag.y; S.drag.x = x; S.drag.y = y; S.drag.moved += Math.abs(dx) + Math.abs(dy);
        S.tgt.x -= dx / S.cam.z; S.tgt.y -= dy / S.cam.z; S.cam.x = S.tgt.x; S.cam.y = S.tgt.y;
        const now = performance.now(); S.drag.hist.push([now, x, y]); while (S.drag.hist.length > 2 && now - S.drag.hist[0][0] > 90) S.drag.hist.shift();
        if (S.drag.moved > 4) { S.stage.classList.add("dragging"); setHover(null); }
        return;
      }
      if (e.pointerType === "mouse") { S.mouse = [x, y]; setHover(hit(x, y), x, y); }
    });
    const end = e => {
      const [x, y] = local(e);
      S.pointers.delete(e.pointerId);
      if (S.pinch) { if (S.pointers.size < 2) { S.pinch = null; S.drag = null; } return; }
      if (!S.drag) return;
      const d = S.drag; S.drag = null; S.stage.classList.remove("dragging");
      if (d.moved < 6 && e.type === "pointerup") { const n = hit(x, y); if (n) select(n); else if (S.selected) closeInspector(); return; }
      const h = d.hist, a = h[0], b = h[h.length - 1], dt = (b[0] - a[0]) / 1000;
      if (dt > 0.008 && performance.now() - b[0] < 80) { S.vel.x = -((b[1] - a[1]) / dt) / S.cam.z; S.vel.y = -((b[2] - a[2]) / dt) / S.cam.z; }
    };
    cv.addEventListener("pointerup", end);
    cv.addEventListener("pointercancel", end);
    cv.addEventListener("pointerleave", e => { if (e.pointerType === "mouse" && !S.drag) setHover(null); });
    cv.addEventListener("wheel", e => {
      e.preventDefault();
      const [x, y] = local(e);
      const dy = e.deltaMode === 1 ? e.deltaY * 16 : e.deltaY;
      zoomAt(x, y, Math.exp(-dy * (e.ctrlKey ? 0.012 : 0.0016)));
    }, { passive: false });
    cv.addEventListener("dblclick", e => { const [x, y] = local(e); zoomAt(x, y, 2); });
  }
  function startPinch() {
    const [p, q] = [...S.pointers.values()];
    const mx = (p.x + q.x) / 2, my = (p.y + q.y) / 2;
    const [wx, wy] = toWorld(mx, my);
    S.pinch = { d0: Math.hypot(p.x - q.x, p.y - q.y) || 1, z0: S.cam.z, wx, wy };
    S.drag = null; S.vel.x = S.vel.y = 0;
  }
  function updatePinch() {
    const pts = [...S.pointers.values()]; if (pts.length < 2) return;
    const [p, q] = pts, mx = (p.x + q.x) / 2, my = (p.y + q.y) / 2;
    const z1 = clamp(S.pinch.z0 * (Math.hypot(p.x - q.x, p.y - q.y) / S.pinch.d0), MIN_Z, MAX_Z);
    S.tgt.z = S.cam.z = z1;
    S.tgt.x = S.cam.x = S.pinch.wx - (mx - S.W / 2) / z1;
    S.tgt.y = S.cam.y = S.pinch.wy - (my - S.H / 2) / z1;
  }

  // ---------- hover card ----------
  function setHover(n, x, y) {
    S.hover = n;
    const card = document.getElementById("map-hover");
    S.stage.classList.toggle("pointing", !!n);
    if (!n) { card.classList.remove("show"); return; }
    const u = ui();
    let html;
    if (n.kind === "sub") html = `<div class="mh-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(domName(n.domain))} › ${esc(n.field.name)}</div><div class="mh-title">${esc(n.name)}</div><div class="mh-meta">${esc(tierLabel(n.tier))} · ${fmt(n.sf.researchers_world)} ${esc(u.insp_researchers.toLowerCase())}</div><div class="mh-hint">${esc(u.map_open)}</div>`;
    else if (n.kind === "hub") html = `<div class="mh-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(u.insp_domain)}</div><div class="mh-title">${esc(domName(n.domain))}</div><div class="mh-meta">${n.subs.length} ${esc(u.insp_subfields.toLowerCase())} · ${fmt((state.manifest?.by_domain || {})[n.domain])} ${esc(u.insp_problems_n.toLowerCase())}</div><div class="mh-hint">${esc(u.map_domain)}</div>`;
    else html = `<div class="mh-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(domName(n.domain))}</div><div class="mh-title">${esc(n.name)}</div><div class="mh-meta">${n.subs.length} ${esc(u.insp_subfields.toLowerCase())}</div>`;
    card.innerHTML = html;
    card.classList.add("show");
    const cw = card.offsetWidth, ch = card.offsetHeight;
    let left = (x ?? n.sx) + 18, top = (y ?? n.sy) + 18;
    if (left + cw > S.W - 12) left = (x ?? n.sx) - cw - 18;
    if (top + ch > S.H - 12) top = (y ?? n.sy) - ch - 18;
    card.style.transform = `translate(${Math.round(left)}px, ${Math.round(top)}px)`;
  }

  // ---------- inspector ----------
  function select(n, opts) {
    S.selected = n;
    setHover(null);
    syncJump();
    openInspector(n);
    if (!(opts && opts.noFly)) focusNode(n);
    const hashId = n.kind === "sub" ? n.id : n.kind === "hub" ? n.domain : null;
    if (hashId && history.replaceState) history.replaceState(null, "", `${location.pathname}#${encodeURIComponent(hashId)}`);
  }
  function closeInspector() {
    const el = document.getElementById("map-inspector");
    el.classList.remove("open"); el.setAttribute("aria-hidden", "true");
    S.selected = null;
    syncJump();
    S.stage.classList.remove("inspecting");
    if (location.hash && history.replaceState) history.replaceState(null, "", location.pathname);
  }
  const stat = (lbl, val) => `<div class="insp-stat"><span class="insp-stat-val">${val}</span><span class="insp-stat-lbl">${esc(lbl)}</span></div>`;
  const chipBtn = n => `<button class="insp-link" data-go="${esc(n.id)}"><i style="--c:${rgba(n.rgb, 1)}"></i><span>${esc(n.kind === "hub" ? domName(n.domain) : n.name)}</span>${n.kind === "sub" ? `<small>${esc(n.field.name)}</small>` : n.kind === "field" ? `<small>${n.subs.length}</small>` : ""}</button>`;
  function problemRow(p) {
    const rank = p.impact_rank || "frontier";
    return `<a class="insp-problem" href="/problems/#${encodeURIComponent(p.id)}"><span class="insp-pid mono">${esc(p.id)}</span><span class="insp-ptitle">${esc(getProblemTitle(p))}</span><span class="insp-pmeta"><span class="impact-dot dot-${esc(rank)}"></span>${esc(impactLabel(rank))}</span><span class="insp-arrow" aria-hidden="true">→</span></a>`;
  }
  function openInspector(n) {
    const el = document.getElementById("map-inspector"), body = document.getElementById("insp-body");
    const u = ui(), tr = t();
    const token = ++S.inspToken;
    let html = "", query = null;
    if (n.kind === "sub") {
      const s = n.sf;
      html = `
        <div class="insp-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(domName(n.domain))} › ${esc(n.field.name)}</div>
        <h2 class="insp-title">${esc(n.name)}</h2>
        <div class="insp-badges"><span class="tier-badge ${esc(n.tier)}">${esc(tierLabel(n.tier))}</span></div>
        <div class="insp-stats">
          ${stat(u.insp_researchers, fmt(s.researchers_world))}
          ${stat(u.insp_tasks, fmt(s.n_tasks_subfield))}
          ${stat(u.insp_verif, s.rl_verification != null ? `${(+s.rl_verification).toFixed(1)}<small>/10</small>` : "–")}
          ${stat(u.insp_sim, s.rl_simulability != null ? `${(+s.rl_simulability).toFixed(1)}<small>/10</small>` : "–")}
        </div>
        ${(s.top_tasks || []).length ? `<h3 class="insp-h">${esc(u.insp_toptasks)}</h3><ul class="insp-tasks">${s.top_tasks.slice(0, 3).map(x => `<li>${esc(x.task)}</li>`).join("")}</ul>` : ""}
        ${(s.openalex_topics || []).length ? `<h3 class="insp-h">${esc(u.insp_topics)}</h3><div class="insp-chips">${s.openalex_topics.slice(0, 8).map(x => `<span>${esc(x.name)}</span>`).join("")}</div>` : ""}
        ${n.rel.length ? `<h3 class="insp-h">${esc(u.insp_related)}</h3><div class="insp-links">${n.rel.slice(0, 6).map(chipBtn).join("")}</div>` : ""}
        <h3 class="insp-h">${esc(u.insp_problems)} <span class="insp-count" id="insp-count"></span></h3>
        <div class="insp-problems" id="insp-problems"><div class="insp-loading"><span class="spinner"></span>${esc(u.insp_loading)}</div></div>
        <a class="btn-primary insp-cta" href="/problems/?q=${encodeURIComponent(s.subfield)}&domain=${encodeURIComponent(n.domain)}">${esc(u.insp_all)} →</a>`;
      query = p => p.domain === n.domain && (p.scinet_subfield_id === s.id || p.subfield === s.subfield);
    } else if (n.kind === "field") {
      const res = n.subs.reduce((a, s) => a + (s.sf.researchers_world || 0), 0);
      html = `
        <div class="insp-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(domName(n.domain))} · ${esc(u.insp_field)}</div>
        <h2 class="insp-title">${esc(n.name)}</h2>
        <div class="insp-stats">${stat(u.insp_subfields, n.subs.length)}${stat(u.insp_researchers, fmt(res))}</div>
        <h3 class="insp-h">${esc(u.insp_subfields)}</h3><div class="insp-links">${n.subs.slice(0, 14).map(chipBtn).join("")}</div>
        <h3 class="insp-h">${esc(u.insp_problems)} <span class="insp-count" id="insp-count"></span></h3>
        <div class="insp-problems" id="insp-problems"><div class="insp-loading"><span class="spinner"></span>${esc(u.insp_loading)}</div></div>
        <a class="btn-primary insp-cta" href="/problems/?q=${encodeURIComponent(n.name)}&domain=${encodeURIComponent(n.domain)}">${esc(u.insp_all)} →</a>`;
      query = p => p.domain === n.domain && p.field === n.name;
    } else {
      const total = (state.manifest?.by_domain || {})[n.domain] || 0;
      const top = [...n.subs].sort((a, b) => b.sf.researchers_world - a.sf.researchers_world).slice(0, 6);
      html = `
        <div class="insp-kicker"><i style="--c:${rgba(n.rgb, 1)}"></i>${esc(u.insp_domain)}</div>
        <h2 class="insp-title">${esc(domName(n.domain))}</h2>
        <div class="insp-stats">${stat(u.insp_problems_n, fmt(total))}${stat(u.insp_fields, n.fields.length)}${stat(u.insp_subfields, n.subs.length)}${stat(u.insp_researchers, fmt(n.researchers))}</div>
        <h3 class="insp-h">${esc(u.insp_fields)}</h3><div class="insp-links">${n.fields.map(chipBtn).join("")}</div>
        <h3 class="insp-h">${esc(u.insp_top)}</h3><div class="insp-links">${top.map(chipBtn).join("")}</div>
        <h3 class="insp-h">${esc(u.insp_problems)} <span class="insp-count" id="insp-count"></span></h3>
        <div class="insp-problems" id="insp-problems"><div class="insp-loading"><span class="spinner"></span>${esc(u.insp_loading)}</div></div>
        <a class="btn-primary insp-cta" href="/problems/?domain=${encodeURIComponent(n.domain)}">${esc(u.insp_all)} →</a>`;
      query = p => p.domain === n.domain;
    }
    body.innerHTML = html;
    body.scrollTop = 0;
    el.classList.add("open"); el.setAttribute("aria-hidden", "false");
    S.stage.classList.add("inspecting");
    body.querySelectorAll("[data-go]").forEach(b => b.addEventListener("click", () => { const m = S.byId.get(b.dataset.go); if (m) select(m); }));
    // problems: flagship first (instant), then the domain shard (lazy)
    const show = list => {
      if (token !== S.inspToken) return;
      const host = document.getElementById("insp-problems"); if (!host) return;
      const seen = new Set(), uniq = [];
      list.forEach(p => { if (!seen.has(p.id)) { seen.add(p.id); uniq.push(p); } });
      uniq.sort((a, b) => ((b.source_type === "curated_flagship") - (a.source_type === "curated_flagship")) || ((IMPACT_ORDER[b.impact_rank] || 1) - (IMPACT_ORDER[a.impact_rank] || 1)) || ((b.cited_by_count || 0) - (a.cited_by_count || 0)));
      document.getElementById("insp-count").textContent = uniq.length ? fmt(uniq.length) : "";
      host.innerHTML = uniq.length ? uniq.slice(0, 7).map(problemRow).join("") : `<p class="insp-empty">${esc(u.insp_none)}</p>`;
    };
    const flag = state.flagship.filter(query);
    if (flag.length) show(flag);
    ensureShard(n.domain).then(data => show(flag.concat((data || []).filter(query)))).catch(() => show(flag));
  }

  // ---------- search ----------
  function runSearch(q, fly) {
    S.query = q = q.trim().toLowerCase();
    const box = document.getElementById("map-results");
    if (!q) { S.matches = null; box.innerHTML = ""; box.classList.remove("show"); return; }
    const subs = S.subs.filter(n => n.hay.includes(q)).sort((a, b) => (a.name.toLowerCase().startsWith(q) ? -1 : 0) - (b.name.toLowerCase().startsWith(q) ? -1 : 0) || b.sf.researchers_world - a.sf.researchers_world);
    const fields = S.fields.filter(f => f.name.toLowerCase().includes(q));
    const hubs = S.hubs.filter(h => h.domain.toLowerCase().includes(q) || domName(h.domain).toLowerCase().includes(q));
    S.matches = new Set(subs);
    const items = [...hubs, ...fields, ...subs].slice(0, 8);
    S.resultIdx = items.length ? 0 : -1;
    box.innerHTML = items.length ? items.map((n, i) => `<button class="mr-item${i === 0 ? " active" : ""}" data-go="${esc(n.id)}" role="option"><i style="--c:${rgba(n.rgb, 1)}"></i><span class="mr-name">${esc(n.kind === "hub" ? domName(n.domain) : n.name)}</span><span class="mr-kind">${esc(n.kind === "sub" ? n.field.name : n.kind === "field" ? domName(n.domain) : ui().insp_domain)}</span></button>`).join("") + `<div class="mr-foot">${fmt(subs.length)} ${esc(ui().insp_subfields.toLowerCase())}</div>`
      : `<div class="mr-empty">${esc(ui().map_none)}</div>`;
    box.classList.add("show");
    box.querySelectorAll("[data-go]").forEach(b => b.addEventListener("mousedown", e => { e.preventDefault(); goResult(b.dataset.go); }));
    if (fly && subs.length) {
      const xs = subs.map(n => n.x), ys = subs.map(n => n.y);
      flyToBox(Math.min(...xs) - 90, Math.min(...ys) - 90, Math.max(...xs) + 90, Math.max(...ys) + 90, 2.6);
    }
  }
  function goResult(id) {
    const n = S.byId.get(id); if (!n) return;
    document.getElementById("map-results").classList.remove("show");
    select(n);
  }
  function bindSearch() {
    const inp = document.getElementById("map-search"), box = document.getElementById("map-results");
    let timer = 0;
    inp.addEventListener("input", () => { runSearch(inp.value, false); clearTimeout(timer); timer = setTimeout(() => runSearch(inp.value, true), 320); });
    inp.addEventListener("focus", () => { if (S.query) box.classList.add("show"); });
    inp.addEventListener("blur", () => setTimeout(() => box.classList.remove("show"), 120));
    inp.addEventListener("keydown", e => {
      const items = [...box.querySelectorAll(".mr-item")];
      if (e.key === "ArrowDown" || e.key === "ArrowUp") {
        e.preventDefault(); if (!items.length) return;
        S.resultIdx = (S.resultIdx + (e.key === "ArrowDown" ? 1 : -1) + items.length) % items.length;
        items.forEach((b, i) => b.classList.toggle("active", i === S.resultIdx));
      } else if (e.key === "Enter") {
        e.preventDefault(); const b = items[S.resultIdx] || items[0]; if (b) goResult(b.dataset.go);
      } else if (e.key === "Escape") { inp.value = ""; runSearch("", false); inp.blur(); }
    });
  }

  // ---------- HUD ----------
  function renderHud() {
    const u = ui();
    const jump = document.getElementById("map-jump");
    jump.innerHTML = `<button class="jump-pill" data-jump="all">${esc(u.map_all)}</button>` + S.hubs.map(h => `<button class="jump-pill${S.selected === h ? " active" : ""}" data-jump="${esc(h.id)}"><i style="--c:${rgba(h.rgb, 1)}"></i>${esc(domName(h.domain))}</button>`).join("");
    jump.querySelectorAll("[data-jump]").forEach(b => b.addEventListener("click", () => {
      if (b.dataset.jump === "all") { closeInspector(); fitAll(); } else select(S.byId.get(b.dataset.jump));
    }));
    const pop = document.getElementById("map-filter-pop");
    pop.innerHTML = `
      <div class="mf-group"><div class="mf-lbl">${esc(u.map_domains)}</div>
        ${S.hubs.map(h => `<button class="mf-chip${S.domOn.has(h.domain) ? " on" : ""}" data-dom="${esc(h.domain)}" aria-pressed="${S.domOn.has(h.domain)}"><i style="--c:${rgba(h.rgb, 1)}"></i>${esc(domName(h.domain))}<small>${h.subs.length}</small></button>`).join("")}
      </div>
      <div class="mf-group"><div class="mf-lbl">${esc(u.map_tiers)}</div>
        ${TIERS.map(k => `<button class="mf-chip${S.tierOn.has(k) ? " on" : ""}" data-tier="${k}" aria-pressed="${S.tierOn.has(k)}"><span class="tier-dot ${k}"></span>${esc(tierLabel(k))}<small>${S.subs.filter(n => n.tier === k).length}</small></button>`).join("")}
      </div>
      <button class="mf-reset" data-reset>${esc(u.map_show_all)}</button>`;
    pop.querySelectorAll("[data-dom]").forEach(b => b.addEventListener("click", () => { toggleSet(S.domOn, b.dataset.dom); renderHud(); updateFilterBadge(); }));
    pop.querySelectorAll("[data-tier]").forEach(b => b.addEventListener("click", () => { toggleSet(S.tierOn, b.dataset.tier); renderHud(); updateFilterBadge(); }));
    pop.querySelector("[data-reset]").addEventListener("click", () => { S.domOn = new Set(DOMAINS.map(d => d.name)); S.tierOn = new Set(TIERS); renderHud(); updateFilterBadge(); });
    updateFilterBadge();
  }
  function syncJump() {
    document.querySelectorAll("#map-jump .jump-pill").forEach(b => b.classList.toggle("active", !!S.selected && S.selected.kind === "hub" && b.dataset.jump === S.selected.id));
  }
  function toggleSet(set, k) { if (set.has(k)) set.delete(k); else set.add(k); }
  function updateFilterBadge() {
    const off = (DOMAINS.length - S.domOn.size) + (TIERS.length - S.tierOn.size);
    const b = document.getElementById("map-filter-count");
    if (b) { b.textContent = off ? String(off) : ""; b.classList.toggle("hidden", !off); }
  }
  function bindHud() {
    const fb = document.getElementById("map-filter-btn"), pop = document.getElementById("map-filter-pop");
    pop.addEventListener("click", e => e.stopPropagation());
    fb.addEventListener("click", e => { e.stopPropagation(); const open = !pop.classList.contains("open"); pop.classList.toggle("open", open); fb.setAttribute("aria-expanded", String(open)); });
    document.addEventListener("click", e => { if (!pop.contains(e.target) && e.target !== fb) { pop.classList.remove("open"); fb.setAttribute("aria-expanded", "false"); } });
    const ctr = (id, fn) => document.getElementById(id).addEventListener("click", fn);
    ctr("map-zoom-in", () => zoomAt(S.W / 2, S.H / 2, 1.6));
    ctr("map-zoom-out", () => zoomAt(S.W / 2, S.H / 2, 1 / 1.6));
    ctr("map-fit", () => fitAll());
    ctr("map-reset", () => {
      S.domOn = new Set(DOMAINS.map(d => d.name)); S.tierOn = new Set(TIERS);
      const inp = document.getElementById("map-search"); inp.value = ""; runSearch("", false);
      closeInspector(); renderHud(); fitAll();
    });
    ctr("map-full", () => {
      const el = document.documentElement;
      if (!document.fullscreenElement) (el.requestFullscreen ? el.requestFullscreen() : Promise.reject()).catch(() => {});
      else document.exitFullscreen();
    });
    ctr("insp-close", () => closeInspector());
    document.addEventListener("keydown", e => {
      const typing = /INPUT|SELECT|TEXTAREA/.test(document.activeElement && document.activeElement.tagName);
      if (e.key === "Escape" && !typing) { if (S.selected) closeInspector(); pop.classList.remove("open"); }
      if (typing) return;
      if (e.key === "/") { e.preventDefault(); document.getElementById("map-search").focus(); }
      if (e.key === "+" || e.key === "=") zoomAt(S.W / 2, S.H / 2, 1.4);
      if (e.key === "-" || e.key === "_") zoomAt(S.W / 2, S.H / 2, 1 / 1.4);
      if (e.key === "0") fitAll();
    });
  }

  // ---------- public ----------
  function init() {
    if (S.built) return;
    S.stage = document.getElementById("map-stage");
    S.canvas = document.getElementById("sky");
    S.ctx = S.canvas.getContext("2d");
    resize();
    build();
    bindPointer(); bindSearch(); bindHud(); renderHud();
    window.addEventListener("resize", () => { resize(); });
    // cinematic intro: start wide, settle on the whole sky
    const b = S.bounds;
    S.cam.x = (b.x0 + b.x1) / 2; S.cam.y = (b.y0 + b.y1) / 2; S.cam.z = 0.12;
    fitAll();
    const fromHash = delay => {
      const hashId = decodeURIComponent((location.hash || "").slice(1));
      const n = hashId && (S.byId.get(hashId) || S.byId.get("domain:" + hashId));
      if (n && n !== S.selected) setTimeout(() => select(n), delay);
    };
    fromHash(RM ? 0 : 450);
    window.addEventListener("hashchange", () => fromHash(0));
    document.getElementById("map-loading").classList.add("done");
    S.last = performance.now();
    requestAnimationFrame(frame);
  }
  function relabel() {
    if (!S.built) return;
    renderHud();
    if (S.selected) openInspector(S.selected);
    if (S.query) runSearch(S.query, false);
  }
  window.UnsolvedMap = {
    init, relabel, select, flyTo, fitAll, closeInspector, S,
    screenOf(id) { const n = S.byId.get(id); return n ? { x: n.sx, y: n.sy } : null; }
  };
})();
