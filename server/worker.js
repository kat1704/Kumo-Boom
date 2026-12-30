// ===== BOOM SIM: pure game logic (no DOM) =====
const SIM = (() => {
  // map size presets: [width, height, round seconds]
  const SIZES = { normal: [15, 13, 180], medium: [19, 15, 200], large: [23, 17, 230], royale: [41, 41, 480] };
  let W = 15, H = 13, ROUND_TIME = 180, SPAWNS, PORTALS, RIVER_Y, RIVER_X, BRIDGES, VBRIDGES, SPIRAL, SUDDEN_STEP;
  const BOMB_TIME = 2.6, FLAME_TIME = 0.5, TRAP_TIME = 4.5, COUNT_TIME = 3, END_TIME = 5;
  const KICK_SPEED = 7, THROW_DIST = 3, KILL_PTS = 1, WIN_PTS = 2;
  const DIRS = [[0, 1], [0, -1], [-1, 0], [1, 0]]; // dir 0 down,1 up,2 left,3 right
  const BASE_SPEED = 3.3, SPEED_STEP = 0.45, MAX_SPEED_LVL = 6, TRAP_SPEED = 0.7, WET_SLOW = 0.3;
  const idx = (x, y) => y * W + x;
  const isFloor = c => c === '.' || c === 'g' || c === '=';
  const MAPS = ['classic', 'river', 'storm', 'portal', 'royale'];
  const RANDOM_MAPS = ['classic', 'river', 'storm', 'portal']; // the battle royale is only played when picked on purpose
  const MAXSEATS = { royale: 16 }, maxSeats = m => MAXSEATS[m] || 8;
  function setDims(size) {
    const d = SIZES[size] || SIZES.normal;
    W = d[0]; H = d[1]; ROUND_TIME = d[2];
    const mx = (W - 1) / 2, my = (H - 1) / 2;
    // seats 0-3: corners; seats 4-7: one more per quarter (clear of the cross river)
    SPAWNS = [[1, 1], [W - 2, H - 2], [W - 2, 1], [1, H - 2], [mx - 2, 1], [mx + 2, H - 2], [1, my + 2], [W - 2, my - 2]];
    if (size === 'royale') { SPAWNS = []; for (let k = 0; k < 16; k++) { const a = k / 16 * 4, side = a | 0, f = a - side, L = W - 3; const o = 1 + 2 * Math.round(f * L / 2); SPAWNS.push(side === 0 ? [o, 1] : side === 1 ? [W - 2, o] : side === 2 ? [W - 1 - o, H - 2] : [1, H - 1 - o]); } }
    PORTALS = [[3, 3], [W - 4, 3], [3, H - 4], [W - 4, H - 4]];
    RIVER_Y = (H - 1) / 2; RIVER_X = (W - 1) / 2;
    BRIDGES = [3, W - 4]; VBRIDGES = [3, H - 4]; // river map: a cross of water, one bridge on each arm
    SPIRAL = [];
    let x0 = 1, y0 = 1, x1 = W - 2, y1 = H - 2;
    while (x0 <= x1 && y0 <= y1) {
      for (let x = x0; x <= x1; x++) SPIRAL.push(idx(x, y0));
      for (let y = y0 + 1; y <= y1; y++) SPIRAL.push(idx(x1, y));
      if (y1 > y0) for (let x = x1 - 1; x >= x0; x--) SPIRAL.push(idx(x, y1));
      if (x1 > x0) for (let y = y1 - 1; y > y0; y--) SPIRAL.push(idx(x0, y));
      x0++; y0++; x1--; y1--;
    }
    SUDDEN_STEP = 80 / SPIRAL.length; // walls fill the arena in ~80 s
  }
  const NPC_FIRE = 2, NPC_SPEED = 1.6, POWER_TIME = 10, POWER_CHANCE = 0.16;
  const effBombs = p => p.pw > 0 ? 8 : p.maxBombs;
  const effFire = p => p.pw > 0 ? 8 : p.fire;
  const effSpd = p => p.pw > 0 ? MAX_SPEED_LVL : p.spd;

  function rng(seed) {
    let s = (seed >>> 0) || 123456789;
    return () => { s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0; return s / 4294967296; };
  }

  function pickItem(r) {
    const v = r();
    if (v < 0.26) return 'b';
    if (v < 0.52) return 'f';
    if (v < 0.72) return 's';
    if (v < 0.82) return 'n';
    if (v < 0.91) return 'k';
    return 't';
  }

  // the river: a gently curving cross that splits the map into 4 zones, one bridge on each arm
  function genRiver(rand) {
    const pillar = (x, y) => x % 2 === 0 && y % 2 === 0;
    const mx = (W - 1) / 2, my = (H - 1) / 2;
    // one arm: walks along `L`, drifting at most 1 cell sideways at a time, never two bends in a row
    const arm = (horiz) => {
      const L = horiz ? W : H, mid = horiz ? my : mx, cells = [];
      let o = mid + Math.round(rand() * 2 - 1), calm = 2;
      for (let a = 1; a <= L - 2; a++) {
        cells.push(horiz ? [a, o] : [o, a]);
        calm--;
        if (a < L - 2 && calm <= 0 && rand() < 0.45) {
          let d = rand() < 0.5 ? -1 : 1;
          if (Math.abs(o + d - mid) > 2) d = -d;
          o += d; cells.push(horiz ? [a, o] : [o, a]);
          calm = 2 + ((rand() * 2) | 0);
        }
      }
      return cells.map(([x, y]) => y * W + x);
    };
    for (let tries = 0; tries < 120; tries++) {
      const hArm = arm(true), vArm = arm(false), water = new Set([...hArm, ...vArm]);
      if ([...water].some(i => nearSpawn(i % W, (i / W) | 0))) continue;
      const wet = (x, y) => water.has(y * W + x), inside = (x, y) => x >= 1 && y >= 1 && x <= W - 2 && y <= H - 2;
      // a bridge sits on a straight bit, away from where the arms meet, with dry ground on both sides
      const spot = (cells, horiz, side) => {
        const out = [];
        for (const i of cells) {
          const x = i % W, y = (i / W) | 0, a = horiz ? x : y, m = horiz ? mx : my;
          if (side < 0 ? a > m - 2 : a < m + 2) continue;
          if (side < 0 ? a < 2 : a > (horiz ? W : H) - 3) continue;
          const across = horiz ? [[x, y - 1], [x, y + 1]] : [[x - 1, y], [x + 1, y]];
          const along = horiz ? [[x - 1, y], [x + 1, y]] : [[x, y - 1], [x, y + 1]];
          if (!across.every(([cx, cy]) => inside(cx, cy) && !wet(cx, cy) && !pillar(cx, cy))) continue;
          // each end of the bridge must open onto more ground, not a dead end boxed in by pillars and water
          if (!across.every(([cx, cy]) => [[1, 0], [-1, 0], [0, 1], [0, -1]].some(([dx, dy]) => { const nx = cx + dx, ny = cy + dy; return (nx !== x || ny !== y) && inside(nx, ny) && !wet(nx, ny) && !pillar(nx, ny); }))) continue;
          if (!along.every(([cx, cy]) => wet(cx, cy))) continue;
          out.push({ i, heads: across.map(([cx, cy]) => cy * W + cx) });
        }
        return out.length ? out[(rand() * out.length) | 0] : null;
      };
      const picks = [spot(hArm, true, -1), spot(hArm, true, 1), spot(vArm, false, -1), spot(vArm, false, 1)];
      if (picks.some(p => !p)) continue;
      const bridge = new Set(picks.map(p => p.i)), heads = new Set(picks.flatMap(p => p.heads));
      const blocked = i => { const x = i % W, y = (i / W) | 0; if (!inside(x, y)) return true; if (bridge.has(i) || heads.has(i)) return false; if (water.has(i)) return true; return pillar(x, y); };
      const seen = new Set([SPAWNS[0][1] * W + SPAWNS[0][0]]), q = [...seen];
      while (q.length) { const i = q.pop(); for (const d of [1, -1, W, -W]) { const j = i + d; if (!seen.has(j) && !blocked(j)) { seen.add(j); q.push(j); } } }
      if (!SPAWNS.every(([x, y]) => seen.has(y * W + x))) continue;
      return { water, bridge, heads };
    }
    // fallback: the straight cross
    const water = new Set(), bridge = new Set(), heads = new Set();
    for (let x = 1; x < W - 1; x++) water.add(RIVER_Y * W + x);
    for (let y = 1; y < H - 1; y++) water.add(y * W + RIVER_X);
    for (const x of BRIDGES) { const i = RIVER_Y * W + x; bridge.add(i); heads.add(i - W); heads.add(i + W); }
    for (const y of VBRIDGES) { const i = y * W + RIVER_X; bridge.add(i); heads.add(i - 1); heads.add(i + 1); }
    return { water, bridge, heads };
  }

  function nearSpawn(x, y) {
    for (const [sx, sy] of SPAWNS) if (Math.abs(sx - x) + Math.abs(sy - y) <= 1) return true;
    return false;
  }


  // ===== battle royale ("Sinh tồn"): one huge map holding a bit of every other map =====
  // each quarter is a biome (meadow with bees, storm with the giant cloud, a river with fish, a cyber block with
  // teleport gates); open roads lead inward from where people start; the rest is crates you can blow through.
  const ZONE = [[40, 30, 14], [26, 22, 8.5], [20, 17, 4.5], [15, 13, 2], [12, 14, 0]]; // [wait s, shrink s, radius after]
  const GAS_RATE = [1 / 8, 1 / 6, 1 / 4.5, 1 / 3.2, 1 / 2.4, 1 / 1.6]; // gas meter filled per second outside the zone
  const inRect = (r, x, y, pad = 0) => !!r && x >= r.x0 - pad && x <= r.x1 + pad && y >= r.y0 - pad && y <= r.y1 + pad;
  const bioOf = (g, k) => g.bio ? g.bio.find(b => b.k === k) : null;
  function planRoyale(rand, N) {
    const mx = (W - 1) / 2, my = (H - 1) / 2, inside = (x, y) => x >= 1 && y >= 1 && x <= W - 2 && y <= H - 2;
    const pillar = (x, y) => x % 2 === 0 && y % 2 === 0;
    // biomes are blobs that bleed into each other: a few seed points per kind, every cell joins the nearest
    // seed after the map is warped by smooth noise, so borders wiggle and patches of one kind sit inside another
    const KN = ['meadow', 'storm', 'river', 'cyber'];
    let seeds = [], mains = [];
    for (let tries = 0; tries < 400; tries++) {
      mains = []; const order = KN.slice(); for (let k = 3; k > 0; k--) { const j = (rand() * (k + 1)) | 0; [order[k], order[j]] = [order[j], order[k]]; }
      for (const k of order) {
        let ok = null;
        for (let t = 0; t < 60 && !ok; t++) {
          const e = k === 'river' ? 12 : 6, x = e + Math.round(rand() * (W - 1 - 2 * e)), y = e + Math.round(rand() * (H - 1 - 2 * e)); // the river needs room to wind in from the edge
          if (mains.every(m => Math.hypot(m.x - x, m.y - y) >= 14)) ok = { k, x, y };
        }
        if (!ok) break; mains.push(ok);
      }
      if (mains.length < 4) continue;
      // the river runs in from the nearest edge to its seed: nothing else may sit on that path
      const r = mains.find(m => m.k === 'river'), d = [r.x - 1, W - 2 - r.x, r.y - 1, H - 2 - r.y], side = d.indexOf(Math.min(...d));
      const onPath = m => side < 2 ? Math.abs(m.y - r.y) < 7 && (side === 0 ? m.x < r.x + 3 : m.x > r.x - 3) : Math.abs(m.x - r.x) < 7 && (side === 2 ? m.y < r.y + 3 : m.y > r.y - 3);
      if (mains.some(m => m !== r && onPath(m))) continue;
      r.side = side; break;
    }
    seeds = mains.map(m => [KN.indexOf(m.k), m.x, m.y]);
    for (let t = 0; t < 200 && seeds.length < 12; t++) { // extra patches of every kind scattered around
      const x = 2 + Math.round(rand() * (W - 5)), y = 2 + Math.round(rand() * (H - 5));
      if (seeds.every(q => Math.hypot(q[1] - x, q[2] - y) >= 7)) seeds.push([seeds.length % 4, x, y]);
    }
    const bioSpec = { s: seeds, n: (rand() * 1e6) | 0 };
    const bio = mains.map(m => ({ k: m.k, x0: Math.max(1, m.x - 8), y0: Math.max(1, m.y - 8), x1: Math.min(W - 2, m.x + 8), y1: Math.min(H - 2, m.y + 8), cx: m.x, cy: m.y }));
    const B = k => bio.find(b => b.k === k);
    { // shape the river box so the river code below runs from the edge to the seed
      const rm = mains.find(m => m.k === 'river'), rb = B('river'), sd = rm.side || 0;
      if (sd === 0) { rb.x0 = 1; rb.x1 = rm.x + 3; } else if (sd === 1) { rb.x0 = rm.x - 3; rb.x1 = W - 2; } else if (sd === 2) { rb.y0 = 1; rb.y1 = rm.y + 3; } else { rb.y0 = rm.y - 3; rb.y1 = H - 2; }
      rb.horiz = sd < 2;
    }
    const water = new Set(), bridge = new Set(), heads = new Set(), open = new Set(), giant = new Set(), keep = new Set();
    // --- the river: comes in from the map edge and winds through its quarter, with 3 bridges
    const rv = B('river');
    for (let tries = 0; tries < 60; tries++) {
      water.clear(); bridge.clear(); heads.clear();
      const horiz = rv.horiz;
      const fromLow = horiz ? rv.x0 === 1 : rv.y0 === 1;
      const a0 = horiz ? (fromLow ? 1 : W - 2) : (fromLow ? 1 : H - 2), a1 = horiz ? (fromLow ? rv.x1 - 3 : rv.x0 + 3) : (fromLow ? rv.y1 - 3 : rv.y0 + 3);
      const step = fromLow ? 1 : -1, mid = Math.round(horiz ? rv.cy : rv.cx), cells = [];
      let o = mid + Math.round(rand() * 2 - 1), calm = 2;
      for (let a = a0; fromLow ? a <= a1 : a >= a1; a += step) {
        cells.push(horiz ? [a, o] : [o, a]); calm--;
        if (a !== a1 && calm <= 0 && rand() < 0.45) {
          let d = rand() < 0.5 ? -1 : 1; if (Math.abs(o + d - mid) > 3) d = -d;
          o += d; cells.push(horiz ? [a, o] : [o, a]); calm = 2 + ((rand() * 2) | 0);
        }
      }
      for (const [x, y] of cells) water.add(y * W + x);
      const wet = (x, y) => water.has(y * W + x);
      const spots = [];
      cells.forEach(([x, y], k) => {
        if (k < 3 || k > cells.length - 3) return;
        const across = horiz ? [[x, y - 1], [x, y + 1]] : [[x - 1, y], [x + 1, y]], along = horiz ? [[x - 1, y], [x + 1, y]] : [[x, y - 1], [x, y + 1]];
        if (!across.every(([cx, cy]) => inside(cx, cy) && !wet(cx, cy) && !pillar(cx, cy))) return;
        if (!along.every(([cx, cy]) => wet(cx, cy))) return;
        spots.push({ i: y * W + x, k, heads: across.map(([cx, cy]) => cy * W + cx) });
      });
      const L = cells.length, picks = [];
      for (let part = 0; part < 3; part++) { const c = spots.filter(q => q.k >= L * part / 3 && q.k < L * (part + 1) / 3); if (c.length) picks.push(c[(rand() * c.length) | 0]); }
      if (picks.length < 3 && tries < 59) continue;
      for (const q of picks) { bridge.add(q.i); for (const h of q.heads) heads.add(h); }
      break;
    }
    if (water.size) { let x0 = W, y0 = H, x1 = 0, y1 = 0; for (const i of water) { const x = i % W, y = (i / W) | 0; x0 = Math.min(x0, x); x1 = Math.max(x1, x); y0 = Math.min(y0, y); y1 = Math.max(y1, y); } Object.assign(rv, { x0: Math.max(1, x0 - 2), y0: Math.max(1, y0 - 2), x1: Math.min(W - 2, x1 + 2), y1: Math.min(H - 2, y1 + 2) }); }
    // --- the storm: the giant cloud sleeps in the middle of its patch
    const st = B('storm'), gx0 = Math.round(st.cx) - 1, gy0 = Math.round(st.cy) - 1;
    for (let y = gy0; y < gy0 + 2; y++) for (let x = gx0; x < gx0 + 3; x++) giant.add(y * W + x);
    for (let y = gy0 - 1; y <= gy0 + 2; y++) for (let x = gx0 - 1; x <= gx0 + 3; x++) if (!giant.has(y * W + x)) open.add(y * W + x);
    // --- the cyber block: 4 linked teleport gates close together
    const cy = B('cyber'), pcx = Math.round(cy.cx), pcy = Math.round(cy.cy), od = v => v % 2 ? v : v + 1;
    const portals = [[od(pcx - 3), od(pcy - 3)], [od(pcx + 3) - 2, od(pcy - 3)], [od(pcx - 3), od(pcy + 3) - 2], [od(pcx + 3) - 2, od(pcy + 3) - 2]];
    for (const [x, y] of portals) { keep.add(y * W + x); for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) open.add((y + dy) * W + x + dx); }
    const special = i => water.has(i) || bridge.has(i) || giant.has(i) || keep.has(i);
    const nearSpecial = (x, y, d) => { for (let yy = y - d; yy <= y + d; yy++) for (let xx = x - d; xx <= x + d; xx++) if (inside(xx, yy) && special(yy * W + xx)) return true; return false; };
    // --- where people start: spread evenly round the outer ring
    const ring = [];
    for (let x = 1; x <= W - 2; x += 2) { ring.push([x, 1, x]); ring.push([x, H - 2, 2 * (W - 2) + (W - 2 - x)]); }
    for (let y = 3; y <= H - 4; y += 2) { ring.push([W - 2, y, (W - 2) + y]); ring.push([1, y, 3 * (W - 2) + (H - 2 - y)]); }
    const cand = ring.filter(([x, y]) => !nearSpecial(x, y, 2)).sort((a, b) => a[2] - b[2]);
    const spawns = [], off = rand() * cand.length / N;
    for (let k = 0; k < N; k++) { const c = cand[Math.floor(off + k * cand.length / N) % cand.length]; spawns.push([c[0], c[1]]); }
    for (let k = spawns.length - 1; k > 0; k--) { const j = (rand() * (k + 1)) | 0; [spawns[k], spawns[j]] = [spawns[j], spawns[k]]; }
    // --- roads: a cross through the middle, plus a trail from every start heading inward
    const road = (x, y) => { if (inside(x, y) && !pillar(x, y) && !special(y * W + x)) { open.add(y * W + x); return true; } return false; };
    for (let x = 1; x <= W - 2; x++) road(x, my - 1);
    for (let y = 1; y <= H - 2; y++) road(mx + 1, y);
    for (const [sx, sy] of spawns) {
      let x = sx, y = sy, dx = sx === 1 ? 1 : sx === W - 2 ? -1 : 0, dy = dx ? 0 : (sy === 1 ? 1 : -1);
      const L1 = 4 + 2 * ((rand() * 4) | 0), L2 = 2 + 2 * ((rand() * 3) | 0);
      for (let k = 0; k < L1; k++) { x += dx; y += dy; if (!road(x, y)) break; }
      const tx = dx ? 0 : Math.sign(mx - x), ty = dx ? Math.sign(my - y) : 0;
      for (let k = 0; k < L2; k++) { x += tx; y += ty; if (!road(x, y)) break; }
    }
    // --- a plaza in the middle and a few clearings
    for (let y = my - 2; y <= my + 2; y++) for (let x = mx - 2; x <= mx + 2; x++) road(x, y);
    for (let k = 0; k < 7; k++) { const x = 3 + 2 * ((rand() * (W - 6) / 2) | 0), y = 3 + 2 * ((rand() * (H - 6) / 2) | 0); for (let yy = y - 1; yy <= y + 1; yy++) for (let xx = x - 1; xx <= x + 1; xx++) road(xx, yy); }
    for (const h of heads) open.add(h);
    return { bio, bioSpec, water, bridge, heads, open, giant, gx0, gy0, portals, spawns };
  }
  // which biome every cell belongs to (0 meadow, 1 storm, 2 river, 3 cyber); the clients run this too
  function bioGrid(spec, w, h) {
    const hash = (x, y, k) => { let n = Math.imul(x, 374761393) ^ Math.imul(y, 668265263) ^ Math.imul(spec.n + k, 982451653); n = Math.imul(n ^ (n >>> 13), 1274126177); return ((n ^ (n >>> 16)) >>> 0) / 4294967296; };
    const noise = (x, y, k) => { const x0 = Math.floor(x), y0 = Math.floor(y), fx = x - x0, fy = y - y0, sx = fx * fx * (3 - 2 * fx), sy = fy * fy * (3 - 2 * fy), a = hash(x0, y0, k), b = hash(x0 + 1, y0, k), c = hash(x0, y0 + 1, k), d = hash(x0 + 1, y0 + 1, k); return a + (b - a) * sx + (c - a) * sy + (a - b - c + d) * sx * sy; };
    const out = new Uint8Array(w * h);
    for (let y = 0; y < h; y++) for (let x = 0; x < w; x++) {
      const wx = x + (noise(x / 5, y / 5, 1) - 0.5) * 9 + (noise(x / 2.5, y / 2.5, 3) - 0.5) * 3, wy = y + (noise(x / 5, y / 5, 2) - 0.5) * 9 + (noise(x / 2.5, y / 2.5, 4) - 0.5) * 3;
      let best = 0, bd = 1e9; for (const [k, sx, sy] of spec.s) { const d = (wx - sx) ** 2 + (wy - sy) ** 2; if (d < bd) { bd = d; best = k; } }
      out[y * w + x] = best;
    }
    return out;
  }
  function zoneTarget(g) {
    const z = g.zone; if (z.ph >= ZONE.length) return;
    const nr = ZONE[z.ph][2], maxOff = z.ph === 0 ? 9 : Math.max(0, (z.r - nr) * 0.95); // off-centre, but the farthest start can still make it
    for (let k = 0; k < 30; k++) {
      const a = Math.random() * 6.283, d = (z.ph === 0 ? 0.45 + 0.55 * Math.random() : Math.sqrt(Math.random())) * maxOff;
      let tx = z.x + Math.cos(a) * d, ty = z.y + Math.sin(a) * d;
      const lo = Math.min(W / 2, nr * 0.5 + 3), hiX = W - 1 - lo, hiY = H - 1 - lo; // the circle may hang over the edge a little
      tx = Math.max(lo, Math.min(hiX, tx)); ty = Math.max(lo, Math.min(hiY, ty));
      if (Math.hypot(tx - z.x, ty - z.y) + nr <= z.r + 0.01 || k === 29) { z.tx = tx; z.ty = ty; z.tr = nr; return; }
    }
  }
  function zoneStep(g, dt) {
    const z = g.zone; if (!z) return;
    if (z.st === 0) { z.t -= dt; if (z.t <= 0) { z.st = 1; z.t = ZONE[z.ph][1]; z.fx = z.x; z.fy = z.y; z.fr = z.r; ev(g, 'zone', -1, z.ph); } }
    else if (z.st === 1) {
      z.t -= dt; const D = ZONE[z.ph][1], u = Math.min(1, 1 - Math.max(0, z.t) / D);
      z.x = z.fx + (z.tx - z.fx) * u; z.y = z.fy + (z.ty - z.fy) * u; z.r = z.fr + (z.tr - z.fr) * u;
      if (z.t <= 0) { z.x = z.tx; z.y = z.ty; z.r = z.tr; z.ph++; if (z.ph < ZONE.length) { z.st = 0; z.t = ZONE[z.ph][0]; zoneTarget(g); ev(g, 'zoneNext', -1, z.ph); } else { z.st = 2; z.t = 0; } }
    }
    const rate = GAS_RATE[Math.min(GAS_RATE.length - 1, z.ph)];
    for (const p of g.players) {
      if (!p || p.st !== 0) continue;
      const outside = Math.hypot(p.x - z.x, p.y - z.y) > z.r;
      if (!outside) { p.gas = Math.max(0, (p.gas || 0) - dt * 0.2); continue; }
      if (p.inv > 0) continue;
      p.gas = (p.gas || 0) + dt * rate;
      if (p.gas >= 1) { p.gas = 0.45; p.st = 1; p.trapT = TRAP_TIME; p.trapBy = -6; ev(g, 'gas', -6, p.seat); }
    }
  }

  // cfg: {seed, mode:'ffa'|'team', players:[{name, bot}|null x4], wins:[...]}
  function createGame(cfg) {
    const mapId = MAPS.includes(cfg.map) ? cfg.map : 'classic', royale = mapId === 'royale';
    setDims(royale ? 'royale' : cfg.size);
    const rand = rng(cfg.seed || (Date.now() & 0xffffffff));
    const N = Math.max(2, Math.min(maxSeats(mapId), (cfg.players || []).length || 4));
    const map = new Array(W * H).fill('.');
    const hid = new Array(W * H).fill(null);
    const RY = royale ? planRoyale(rand, N) : null;
    if (RY) { SPAWNS = RY.spawns.slice(); while (SPAWNS.length < 16) SPAWNS.push(SPAWNS[SPAWNS.length % N]); PORTALS = RY.portals; }
    const river = mapId === 'river' ? genRiver(rand) : RY;
    const isPortal = (x, y) => (mapId === 'portal' || royale) && PORTALS.some(([px, py]) => px === x && py === y);
    const BG = RY ? bioGrid(RY.bioSpec, W, H) : null;
    const DENS = { meadow: [0.42, 0.86], storm: [0.5, 0.6], river: [0.48, 0.72], cyber: [0.52, 0.52], plain: [0.5, 0.64] };
    for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
      const i = idx(x, y);
      if (x === 0 || y === 0 || x === W - 1 || y === H - 1) map[i] = '#';
      else if (RY) {
        if (RY.giant.has(i)) map[i] = 'C';
        else if (RY.bridge.has(i)) map[i] = '=';
        else if (RY.water.has(i)) map[i] = '~';
        else if (RY.heads.has(i)) map[i] = '.';
        else if (x % 2 === 0 && y % 2 === 0) map[i] = '#';
        else if (isPortal(x, y)) map[i] = 'o';
        else if (nearSpawn(x, y) || RY.open.has(i)) map[i] = '.';
        else {
          const [crate, grass] = DENS[['meadow', 'storm', 'river', 'cyber'][BG[i]] || 'plain'], r = rand();
          if (r < crate) { map[i] = 'x'; if (rand() < 0.5) hid[i] = pickItem(rand); } else if (r < grass) map[i] = 'g';
        }
      }
      else if (mapId === 'storm' && x >= (W - 1) / 2 - 1 && x <= (W - 1) / 2 + 1 && y >= (H - 1) / 2 - 1 && y <= (H - 1) / 2 - (H % 4 === 1 ? 0 : 0)) map[i] = 'C';
      else if (river && river.bridge.has(i)) map[i] = '=';
      else if (river && river.water.has(i)) map[i] = '~';
      else if (river && river.heads.has(i)) map[i] = '.'; // bridge heads are always open ground
      else if (x % 2 === 0 && y % 2 === 0) map[i] = '#';
      else if (isPortal(x, y)) map[i] = 'o';
      else if (nearSpawn(x, y)) map[i] = '.';
      else if (river && river.heads.has(i)) map[i] = '.'; // bridge heads stay open
      else {
        const r = rand(), crate = mapId === 'classic' ? 0.5 : 0.62, grass = mapId === 'classic' ? 0.88 : 0.75; // the meadow is thick with bushes
        if (r < crate) { map[i] = 'x'; if (rand() < 0.5) hid[i] = pickItem(rand); } else if (r < grass) map[i] = 'g';
      }
    }
    const players = [];
    const pad = a => { const o = (a || []).slice(0, N); while (o.length < N) o.push(0); return o; };
    for (let s = 0; s < N; s++) {
      const pc = cfg.players[s];
      if (!pc) { players.push(null); continue; }
      players.push({
        seat: s, name: pc.name, bot: !!pc.bot,
        team: cfg.mode === 'team' ? (s % 2 === 0 ? 0 : 1) : s,
        x: SPAWNS[s][0], y: SPAWNS[s][1], dir: SPAWNS[s][1] > H / 2 ? 1 : 0,
        st: 0, trapT: 0, inv: 0, moving: 0, stun: 0, wet: 0, gas: 0,
        maxBombs: pc.trait === 'b' ? 2 : 1, fire: pc.trait === 'f' ? 2 : 1, spd: pc.trait === 's' ? 1 : 0, needles: pc.trait === 'n' ? 2 : 1, /* everyone starts with 1 needle, the needle trait gives a second */ kills: 0, kick: 0, thr: 0, trait: pc.trait || '', pw: 0,
        ghost: new Set(), ai: { wander: null, cool: 0 }, tpCd: 0, trapBy: -1,
        _b: false, _n: false,
      });
    }
    const g = {
      W, H, rand, mode: cfg.mode || 'ffa', map, hid, mapId, flyItems: [], royale, bio: RY ? RY.bio : null, bioSpec: RY ? RY.bioSpec : null, portals: PORTALS.slice(),
      npcs: makeNpcs(cfg, mapId, rand, RY), bees: [], beeId: 0, rifts: [], nextRift: 45, geysers: [], geyT: 3 + rand() * 2,
      giant: mapId === 'storm' ? { x0: (W - 1) / 2 - 1, y0: (H - 1) / 2 - 1, w: 3, h: 2, st: 0, t: 0, cd: 0, warn: [] } : RY ? { x0: RY.gx0, y0: RY.gy0, w: 3, h: 2, st: 0, t: 0, cd: 0, warn: [] } : null,
      zone: RY ? { x: (W - 1) / 2, y: (H - 1) / 2, r: Math.hypot(W, H) / 2 + 1, ph: 0, st: 0, t: ZONE[0][0], tx: (W - 1) / 2, ty: (H - 1) / 2, tr: ZONE[0][2] } : null,
      items: new Array(W * H).fill(null),
      flames: new Float32Array(W * H), flameOwner: new Int8Array(W * H).fill(-1),
      drops: new Array(W * H).fill(null),
      bombs: [], bombAt: new Array(W * H).fill(null), bombId: 0,
      players, phase: 'count', t: COUNT_TIME, timeLeft: ROUND_TIME, roundTime: ROUND_TIME, size: royale ? 'royale' : SIZES[cfg.size] ? cfg.size : 'normal',
      events: [], evId: cfg.evId || 0, winner: -1, wins: pad(cfg.wins), score: pad(cfg.score),
      endHold: 0, stepN: 0,
    };
    if (g.zone) zoneTarget(g);
    return g;
  }

  // storm clouds: how many the host asked for (default 1, 2 on the storm map)
  function makeNpcs(cfg, mapId, rand, RY) {
    if (RY) { // the storm clouds stay over the storm quarter
      const reg = RY.bio.find(b => b.k === 'storm');
      let n = typeof cfg.npcN === 'number' && isFinite(cfg.npcN) ? Math.round(cfg.npcN) : 2; n = cfg.npc === false ? 0 : Math.max(2, Math.min(4, n));
      return [...Array(n).keys()].map(i => { const x = reg.x0 + 1 + rand() * (reg.x1 - reg.x0 - 2), y = reg.y0 + 1 + rand() * (reg.y1 - reg.y0 - 2); return { x, y, tx: x, ty: y, next: 7 + i * 2.5 + rand() * 2, anim: 0, reg }; });
    }
    if (cfg.npc === false) return [];
    let n = typeof cfg.npcN === 'number' && isFinite(cfg.npcN) ? Math.round(cfg.npcN) : (mapId === 'storm' ? 2 : 1);
    n = Math.max(0, Math.min(10, n));
    const spots = [[(W - 1) / 2, (H - 1) / 2], [5, 4], [W - 6, H - 5], [W - 6, 4], [5, H - 5], [(W - 1) / 2, 3], [(W - 1) / 2, H - 4], [3, (H - 1) / 2], [W - 4, (H - 1) / 2], [(W - 1) / 2, (H - 1) / 2]];
    if (n >= 2 && mapId === 'storm') spots.shift(); // keep the old storm layout first
    return spots.slice(0, n).map(([x, y], i) => ({ x, y, tx: x, ty: y, next: 7 + i * 2.5 + rand() * 2, anim: 0 }));
  }

  function ev(g, k, a, b) { g.events.push({ i: ++g.evId, k, a, b }); if (g.events.length > 12) g.events.shift(); }

  function passable(g, p, cx, cy) {
    if (cx < 0 || cy < 0 || cx >= W || cy >= H) return false;
    const i = idx(cx, cy), c = g.map[i];
    if (c === '#' || c === 'x' || c === '~' || c === 'C') return false;
    const b = g.bombAt[i];
    if (b && !(p && p.ghost.has(b.id))) return false;
    return true;
  }

  function moveAxis(g, p, ax, s, dist) {
    const pr = ax === 'x' ? 'y' : 'x';
    const cur = p[ax], c = p[pr];
    const rc = Math.round(c), ci = Math.round(cur);
    const cell = (a, b) => ax === 'x' ? [a, b] : [b, a];
    const [nx, ny] = cell(ci + s, rc);
    if (passable(g, p, nx, ny)) {
      const off = rc - c;
      if (Math.abs(off) > 1e-4) {
        const m = Math.min(Math.abs(off), dist);
        p[pr] += Math.sign(off) * m; dist -= m;
      }
      if (dist > 0) p[ax] += s * dist;
      return;
    }
    // blocked ahead by a resting bomb: kick it if we have the kick item
    const off = c - rc;
    if (p.kick && p.st === 0 && Math.abs(off) < 0.3 && Math.abs(ci - cur) < 0.12) {
      const kb = g.bombAt[idx(nx, ny)];
      if (kb && !kb.air && !kb.vx && !kb.vy && !p.ghost.has(kb.id) && passableForBomb(g, kb, nx + (ax === 'x' ? s : 0), ny + (ax === 'y' ? s : 0))) {
        if (ax === 'x') kb.vx = s; else kb.vy = s;
        kb.kicker = p.seat;
        ev(g, 'kick', p.seat, -1);
      }
    }
    // blocked ahead: corner assist toward the other row/col if mostly there
    if (Math.abs(off) > 0.2) {
      const r2 = rc + Math.sign(off);
      const [ax2, ay2] = cell(ci + s, r2), [bx2, by2] = cell(ci, r2);
      if (passable(g, p, ax2, ay2) && passable(g, p, bx2, by2)) {
        p[pr] += Math.sign(off) * Math.min(dist, Math.abs(r2 - c));
        return;
      }
    }
    const d = ci - cur;
    if (s * d > 0) p[ax] += s * Math.min(dist, Math.abs(d));
    if (Math.abs(off) > 1e-4) p[pr] -= Math.sign(off) * Math.min(dist, Math.abs(off)); // re-center
  }

  // remote players own their movement: take the position they report if it is plausible
  function acceptPos(g, p, inp) {
    const x = +inp.pos.x, y = +inp.pos.y;
    if (!isFinite(x) || !isFinite(y) || x < 0.5 || y < 0.5 || x > W - 1.5 || y > H - 1.5) return false;
    const blocked = (cx, cy) => { const c = g.map[idx(cx, cy)]; return c === '#' || c === 'x' || c === '~' || c === 'C'; };
    if (p.lockT > 0) return false; // we just moved them (teleport): wait for their client to follow
    // how far could they have gone since the last report we took? (network hiccups bunch updates up)
    const speed = BASE_SPEED + MAX_SPEED_LVL * SPEED_STEP;
    const d = Math.hypot(x - p.x, y - p.y);
    if (d > Math.min(4, 0.8 + speed * (p.sinceAcc || 0) * 1.3)) return false;
    const n = Math.max(1, Math.ceil(d / 0.25));
    for (let k = 1; k <= n; k++) { const t = k / n; if (blocked(Math.round(p.x + (x - p.x) * t), Math.round(p.y + (y - p.y) * t))) return false; }
    p.sinceAcc = 0;
    const moved = Math.abs(x - p.x) + Math.abs(y - p.y);
    p.x = x; p.y = y;
    if (typeof inp.dir === 'number' && inp.dir >= 0 && inp.dir <= 3) p.dir = inp.dir;
    p.moving = (moved > 1e-3 || inp.dx || inp.dy) ? 1 : 0;
    return true;
  }

  function movePlayer(g, p, dx, dy, dt) {
    if (!dx && !dy) { p.moving = 0; return; }
    const speed = (p.st === 1 ? TRAP_SPEED : BASE_SPEED + effSpd(p) * SPEED_STEP) * (p.wet > 0 ? WET_SLOW : 1);
    let dist = speed * dt;
    if (dx && dy) { // prefer an open axis
      const rc = Math.round(p.y), cc = Math.round(p.x);
      if (passable(g, p, cc + dx, rc)) dy = 0; else dx = 0;
    }
    p.dir = dy > 0 ? 0 : dy < 0 ? 1 : dx < 0 ? 2 : 3;
    const bx = p.x, by = p.y;
    while (dist > 0) {
      const step = Math.min(dist, 0.1); dist -= step;
      if (dx) moveAxis(g, p, 'x', dx, step); else moveAxis(g, p, 'y', dy, step);
    }
    p.moving = (Math.abs(p.x - bx) + Math.abs(p.y - by)) > 1e-4 ? 1 : 0;
  }

  function passableForBomb(g, b, cx, cy) {
    if (cx < 0 || cy < 0 || cx >= W || cy >= H) return false;
    const i = idx(cx, cy), c = g.map[i];
    if (c === '#' || c === 'x' || c === '~' || c === 'o' || c === 'C') return false;
    if (g.bombAt[i] && g.bombAt[i] !== b) return false;
    for (const q of g.players) if (q && q.st !== 2 && Math.round(q.x) === cx && Math.round(q.y) === cy) return false;
    return true;
  }

  function moveBombs(g, dt) {
    for (const b of g.bombs) {
      if (b.air) {
        const a = b.air; a.t += dt;
        const u = Math.min(1, a.t / a.dur);
        b.fx = a.x0 + (a.tx - a.x0) * u; b.fy = a.y0 + (a.ty - a.y0) * u; b.z = 4 * 1.1 * u * (1 - u) + (b.o === -2 ? 2 * (1 - u) : 0);
        if (u >= 1) {
          b.air = null; b.z = 0; b.x = a.tx; b.y = a.ty; b.fx = b.x; b.fy = b.y;
          const i = idx(b.x, b.y);
          if (!isFloor(g.map[i]) || (g.bombAt[i] && g.bombAt[i] !== b)) { b.t = 0; g.bombAt[i] = g.bombAt[i] || b; }
          else { g.bombAt[i] = b; b.t = Math.max(b.t, 0.6); }
          for (const q of g.players) if (q && q.st !== 2 && Math.abs(q.x - b.x) < 0.95 && Math.abs(q.y - b.y) < 0.95) q.ghost.add(b.id);
        }
        continue;
      }
      if (!b.vx && !b.vy) continue;
      let dist = KICK_SPEED * dt;
      while (dist > 0) {
        const step = Math.min(dist, 0.1); dist -= step;
        const nx = b.x + b.vx, ny = b.y + b.vy;
        const along = b.vx ? b.fx - b.x : b.fy - b.y, sgn = b.vx || b.vy;
        if (sgn * along >= -1e-6 && nx >= 0 && ny >= 0 && nx < W && ny < H && isGate(g.map[idx(nx, ny)])) { // slide into a gate, come out of the linked one
          const gi = idx(nx, ny), exits = gateExits(g, gi), ex = exits.length ? exits[(Math.random() * exits.length) | 0] : -1;
          const ox = ex % W + b.vx, oy = ((ex / W) | 0) + b.vy;
          if (ex >= 0 && passableForBomb(g, b, ox, oy)) {
            g.bombAt[idx(b.x, b.y)] = null; b.x = ox; b.y = oy; b.fx = ox; b.fy = oy; g.bombAt[idx(ox, oy)] = b;
            for (const q of g.players) if (q && q.st !== 2 && Math.abs(q.x - ox) < 0.95 && Math.abs(q.y - oy) < 0.95) q.ghost.add(b.id);
            ev(g, 'btele', -1, gi * 10000 + ex);
            continue;
          }
          b.fx = b.x; b.fy = b.y; b.vx = 0; b.vy = 0; break;
        }
        if (!passableForBomb(g, b, nx, ny) && sgn * along >= -1e-6) {
          b.fx = b.x; b.fy = b.y; b.vx = 0; b.vy = 0; break; // stop at cell center
        }
        b.fx += b.vx * step; b.fy += b.vy * step;
        if (Math.abs(b.fx - nx) + Math.abs(b.fy - ny) < 0.5) {
          g.bombAt[idx(b.x, b.y)] = null; b.x = nx; b.y = ny; g.bombAt[idx(nx, ny)] = b;
        }
      }
    }
  }

  // how much open ground can you walk to from cell i (bombs and crates block)? capped at `cap`
  function openRoom(g, i, cap) {
    const walk = j => { const c = g.map[j]; return (c === '.' || c === 'g' || c === '=' || c === 'o' || c === 'r') && !g.bombAt[j]; };
    const seen = new Set([i]), q = [i];
    while (q.length && seen.size < cap) {
      const k = q.pop();
      for (const d of [1, -1, W, -W]) { const j = k + d; if (j < 0 || j >= W * H || seen.has(j) || !walk(j)) continue; seen.add(j); q.push(j); }
    }
    return seen.size;
  }

  // ---- gates: the 4 portals ('o') are linked to each other, space rifts ('r') come in linked pairs
  const isGate = c => c === 'o' || c === 'r';
  function gateExits(g, i) {
    if (g.map[i] === 'r') { const r = g.rifts.find(r => r.a === i || r.b === i); if (!r) return []; const e = r.a === i ? r.b : r.a; return g.map[e] === 'r' ? [e] : []; }
    if (g.map[i] === 'o') return (g.portals || PORTALS).map(([x, y]) => idx(x, y)).filter(j => j !== i && g.map[j] === 'o');
    return [];
  }
  // rifts tear open as the round goes on: a new linked pair every ~20s, up to 6 pairs
  function riftStep(g) {
    const el = g.roundTime - g.timeLeft;
    const cyb = g.royale ? bioOf(g, 'cyber') : null;
    if (el < g.nextRift || g.rifts.length >= (cyb ? 3 : 6)) return;
    g.nextRift = el + 3; // if there's no good spot yet, look again shortly
    const gates = []; for (let i = 0; i < W * H; i++) if (isGate(g.map[i])) gates.push(i);
    const ok = i => {
      const c = g.map[i]; if (!(c === '.' || c === 'g') || g.bombAt[i] || g.items[i] || g.flames[i] > 0) return false;
      const x = i % W, y = (i / W) | 0;
      if (cyb ? !inRect(cyb, x, y) : nearSpawn(x, y)) return false;
      if (gates.some(j => Math.abs(j % W - x) + Math.abs(((j / W) | 0) - y) < 3)) return false;
      if (g.players.some(p => p && p.st !== 2 && Math.abs(p.x - x) < 1 && Math.abs(p.y - y) < 1)) return false;
      return openRoom(g, i, 6) >= 6; // never open a rift into a pocket you can't walk out of
    };
    const cand = []; for (let i = 0; i < W * H; i++) if (ok(i)) cand.push(i);
    if (cand.length < 2) return;
    const a = cand[(Math.random() * cand.length) | 0];
    const far = cand.filter(i => Math.abs(i % W - a % W) + Math.abs(((i / W) | 0) - ((a / W) | 0)) >= (cyb ? 6 : Math.max(6, (W + H) / 3)));
    if (!far.length) return;
    const b = far[(Math.random() * far.length) | 0];
    g.map[a] = 'r'; g.map[b] = 'r'; g.rifts.push({ a, b });
    g.nextRift = el + Math.max(18, 30 - g.rifts.length * 3);
    ev(g, 'rift', -1, a * 10000 + b);
  }

  function teleport(g, p, from) {
    p.lockT = 0.7;
    const D = dangerMap(g), cand = [], ok = [];
    for (let i = 0; i < W * H; i++) {
      const c = g.map[i]; if (!(c === '.' || c === 'g' || c === '=') || g.bombAt[i] || g.flames[i] > 0) continue;
      const x = i % W, y = (i / W) | 0;
      if (g.royale && !inRect(bioOf(g, 'cyber'), x, y, 1)) continue; // royale: a short hop around the gates
      if (g.players.some(q => q && q !== p && q.st !== 2 && Math.abs(q.x - x) + Math.abs(q.y - y) < 1.5)) continue;
      if (openRoom(g, i, 6) < 6) continue; // no dead-end pockets boxed in by crates and pillars
      cand.push(i); if (D[i] === Infinity) ok.push(i);
    }
    const pool = ok.length ? ok : cand; if (!pool.length) return;
    const to = pool[(g.rand() * pool.length) | 0];
    p.x = to % W; p.y = (to / W) | 0; p.ghost.clear(); p.tpCd = 1.2;
    ev(g, 'tele', p.seat, from * 10000 + to);
  }

  // ---- river geysers: now and then the river shoots water at a player (or a few random cells).
  // Whoever it lands on is soaked and crawls along for 4 seconds.
  const WET_TIME = 4, GEYSER_FLY = 1.6;
  function geyserStep(g, dt) {
    g.geyT -= dt;
    if (g.geyT <= 0) {
      const el = g.roundTime - g.timeLeft; // the fish get busier as the round goes on
      g.geyT = Math.max(1.6, 3.6 - el * 0.012) + Math.random() * 1.6;
      const src = []; for (let i = 0; i < W * H; i++) if (g.map[i] === '~') src.push(i);
      const rvb = g.royale ? bioOf(g, 'river') : null; // royale: the fish only reach the river's quarter
      const floor = []; for (let i = 0; i < W * H; i++) if (isFloor(g.map[i]) && (!rvb || inRect(rvb, i % W, (i / W) | 0, 2))) floor.push(i);
      const alive = g.players.filter(p => p && p.st === 0 && (!rvb || inRect(rvb, p.x, p.y, 2)));
      if (src.length && floor.length) {
        const targets = new Set();
        // a volley: one or two players are aimed at, plus a few random cells
        const shuffled = alive.slice().sort(() => Math.random() - 0.5), np = Math.min(shuffled.length, Math.random() < 0.5 ? 1 : 2);
        for (let k = 0; k < np; k++) { const p = shuffled[k]; targets.add(idx(Math.round(p.x), Math.round(p.y))); }
        const n = targets.size + 2 + ((Math.random() * 3) | 0) + (el > 90 ? 1 : 0);
        for (let k = 0; k < n * 4 && targets.size < n; k++) targets.add(floor[(Math.random() * floor.length) | 0]);
        for (const t of targets) { // the fish surfaces somewhere in the river not far from its target
          const tx = t % W, ty = (t / W) | 0;
          const near = src.map(i => [i, Math.hypot(i % W - tx, ((i / W) | 0) - ty)]).filter(([, d]) => d >= 1.5).sort((p, q) => p[1] - q[1]).slice(0, 6);
          const s = (near.length ? near[(Math.random() * near.length) | 0][0] : src[(Math.random() * src.length) | 0]);
          if (g.geysers.some(q => q.s === s)) continue;
          g.geysers.push({ s, t, k: 0 }); ev(g, 'geyser', -5, s);
        }
      }
    }
    for (let k = g.geysers.length - 1; k >= 0; k--) {
      const q = g.geysers[k]; q.k += dt;
      if (q.k < GEYSER_FLY) continue;
      g.geysers.splice(k, 1);
      const tx = q.t % W, ty = (q.t / W) | 0;
      ev(g, 'splash', -5, q.t);
      for (const p of g.players) if (p && p.st === 0 && Math.abs(p.x - tx) < 0.75 && Math.abs(p.y - ty) < 0.75) { p.wet = WET_TIME; ev(g, 'soak', -5, p.seat); }
    }
  }

  // ---- bees of the meadow: 2 bees roam the map in plain sight, now and then dive into a bush and pop out
  // of another one. Anyone who comes within 2 tiles gets chased and stung (2s daze).
  const BEE_COUNT = 2, BEE_WANDER = 1.7, BEE_SPEED = 4.8, BEE_BACK = 4, BEE_RANGE = 2, STUN_TIME = 2;
  const bushes = g => { const o = [], mb = g.royale ? bioOf(g, 'meadow') : null; for (let i = 0; i < W * H; i++) if (g.map[i] === 'g' && (!mb || inRect(mb, i % W, (i / W) | 0))) o.push(i); return o; };
  function beeTarget(b, g) { // a new spot to drift to, near where it is
    const mb = g && g.royale ? bioOf(g, 'meadow') : null, X0 = mb ? mb.x0 : 1, X1 = mb ? mb.x1 : W - 2, Y0 = mb ? mb.y0 : 1, Y1 = mb ? mb.y1 : H - 2;
    for (let k = 0; k < 8; k++) {
      const x = Math.max(X0, Math.min(X1, b.x + (Math.random() * 6 - 3))), y = Math.max(Y0, Math.min(Y1, b.y + (Math.random() * 6 - 3)));
      if (Math.hypot(x - b.x, y - b.y) > 1) { b.tx = x; b.ty = y; return; }
    }
    b.tx = X0 + Math.random() * (X1 - X0); b.ty = Y0 + Math.random() * (Y1 - Y0);
  }
  function beeAppear(g, b) {
    const list = bushes(g).filter(i => !g.players.some(p => p && p.st === 0 && Math.hypot(p.x - i % W, p.y - ((i / W) | 0)) < 3));
    const pool = list.length ? list : bushes(g);
    if (!pool.length) { b.hide = 2; return; }
    const i = pool[(Math.random() * pool.length) | 0];
    b.x = i % W; b.y = (i / W) | 0; b.z = 0; b.st = 0; b.hide = 0; b.roam = 7 + Math.random() * 6; b.home = null; b.tgt = -1; b.t = 0;
    beeTarget(b, g); ev(g, 'bee', -1, i);
  }
  function beesStep(g, dt) {
    if (!g.bees.length) for (let k = 0; k < (g.royale ? 3 : BEE_COUNT); k++) { const b = { id: ++g.beeId, x: 0, y: 0, z: 0, st: 3, hide: 1 + k * 2.5 }; g.bees.push(b); }
    for (const b of g.bees) {
      if (b.st === 3) { b.hide -= dt; if (b.hide <= 0) beeAppear(g, b); continue; } // hiding in a bush
      b.t += dt;
      if (b.z < 0.9 && g.flames[idx(Math.round(b.x), Math.round(b.y))] > 0) { // caught by a water blast: knocked back into the grass
        ev(g, 'beeDie', -1, idx(Math.round(b.x), Math.round(b.y))); b.st = 3; b.hide = 6 + Math.random() * 3; continue;
      }
      if (b.st === 0) { // roaming
        b.z = Math.min(0.6, b.z + dt * 2);
        const prey = g.players.filter(p => p && p.st === 0 && p.stun <= 0 && p.inv <= 0 && Math.hypot(p.x - b.x, p.y - b.y) <= BEE_RANGE)
          .sort((p, q) => Math.hypot(p.x - b.x, p.y - b.y) - Math.hypot(q.x - b.x, q.y - b.y))[0];
        if (prey) { b.st = 1; b.tgt = prey.seat; b.chase = 2.5; ev(g, 'beeChase', -1, prey.seat); continue; }
        b.roam -= dt;
        if (b.roam <= 0) { b.st = 2; b.home = null; continue; }
        const dx = b.tx - b.x, dy = b.ty - b.y, d = Math.hypot(dx, dy);
        if (d < 0.1) { beeTarget(b, g); continue; }
        const m = Math.min(d, BEE_WANDER * dt); b.x += dx / d * m; b.y += dy / d * m;
      } else if (b.st === 1) { // chasing
        const p = g.players[b.tgt]; b.chase -= dt;
        if (!p || p.st !== 0 || p.stun > 0 || b.chase <= 0) { b.st = 0; b.roam = Math.max(b.roam, 2); beeTarget(b, g); continue; }
        const dx = p.x - b.x, dy = p.y - b.y, d = Math.hypot(dx, dy);
        if (d < 0.4) {
          if (p.inv <= 0) { p.stun = STUN_TIME; p.moving = 0; ev(g, 'sting', -3, p.seat); }
          b.st = 2; b.home = null; continue; // job done: go hide
        }
        const m = Math.min(d, BEE_SPEED * dt); b.x += dx / d * m; b.y += dy / d * m;
      } else if (b.st === 2) { // heading into the nearest bush
        if (b.home == null) {
          let best = -1, bd = 1e9;
          for (const i of bushes(g)) { const d = Math.hypot(i % W - b.x, ((i / W) | 0) - b.y); if (d < bd) { bd = d; best = i; } }
          b.home = best;
        }
        if (b.home < 0) { b.st = 3; b.hide = 3; continue; }
        const hx = b.home % W, hy = (b.home / W) | 0, dx = hx - b.x, dy = hy - b.y, d = Math.hypot(dx, dy);
        if (d < 0.12) { b.st = 3; b.hide = 2.5 + Math.random() * 3; ev(g, 'beeHide', -1, b.home); continue; }
        const m = Math.min(d, BEE_BACK * dt); b.x += dx / d * m; b.y += dy / d * m; b.z = Math.max(0.05, Math.min(0.6, d * 0.5));
      }
    }
  }

  function npcStep(g, n, dt) {
    const dx = n.tx - n.x, dy = n.ty - n.y, d = Math.hypot(dx, dy);
    const rg = n.reg;
    if (d < 0.1) { if (rg) { n.tx = rg.x0 + g.rand() * (rg.x1 - rg.x0); n.ty = rg.y0 + g.rand() * (rg.y1 - rg.y0); } else { n.tx = 1 + g.rand() * (W - 3); n.ty = 1 + g.rand() * (H - 3); } }
    else { const m = Math.min(d, NPC_SPEED * dt); n.x += dx / d * m; n.y += dy / d * m; }
    if (n.anim > 0) n.anim -= dt;
    n.next -= dt;
    if (n.next > 0) return;
    // ramps up: slow at the start, faster and more bombs later
    const el = g.roundTime - g.timeLeft;
    const count = Math.min(4, 1 + (el > 50 ? 1 : 0) + (el > 100 ? 1 : 0) + (g.sd ? 1 : 0));
    n.next = Math.max(1.8, 8.5 - el * 0.045) + g.rand() * 1.5;
    const free = i => (g.map[i] === '.' || g.map[i] === 'g' || g.map[i] === '=') && !g.bombAt[i] && !g.bombs.some(b => b.air && idx(b.air.tx, b.air.ty) === i);
    const alive = g.players.filter(p => p && p.st === 0 && (!rg || inRect(rg, p.x, p.y, 1)));
    for (let k = 0; k < count; k++) {
      let target = -1;
      if (alive.length && g.rand() < 0.55) {
        const p = alive[(g.rand() * alive.length) | 0], c = [];
        for (let y = -2; y <= 2; y++) for (let x = -2; x <= 2; x++) {
          const cx = Math.round(p.x) + x, cy = Math.round(p.y) + y;
          if (cx < 1 || cy < 1 || cx > W - 2 || cy > H - 2) continue;
          if (Math.abs(x) + Math.abs(y) >= 1 && free(idx(cx, cy))) c.push(idx(cx, cy));
        }
        if (c.length) target = c[(g.rand() * c.length) | 0];
      }
      if (target < 0) { const c = []; for (let i = 0; i < W * H; i++) if (free(i) && (!rg || inRect(rg, i % W, (i / W) | 0))) c.push(i); if (c.length) target = c[(g.rand() * c.length) | 0]; }
      if (target < 0) break;
      const tx = target % W, ty = (target / W) | 0;
      const hasPower = g.items.includes('p') || g.flyItems.length > 0;
      if (k === 0 && !hasPower && el > 15 && g.rand() < POWER_CHANCE) {
        g.flyItems.push({ k: 'p', x0: n.x, y0: n.y, tx, ty, t: 0, dur: 0.9, fx: n.x, fy: n.y, z: 2 });
        ev(g, 'npcItem', -2, target);
        continue;
      }
      const b = { id: ++g.bombId, x: tx, y: ty, fx: n.x, fy: n.y, z: 2, vx: 0, vy: 0, t: BOMB_TIME + k * 0.25, o: -2, fire: NPC_FIRE,
        air: { x0: n.x, y0: n.y, tx, ty, t: 0, dur: 0.6 + Math.hypot(tx - n.x, ty - n.y) * 0.05 + k * 0.12 } };
      g.bombs.push(b);
      ev(g, 'npc', -2, target);
    }
    n.anim = 0.6;
  }

  function throwBomb(g, p, b) {
    const [dx, dy] = DIRS[p.dir];
    let tx = -1, ty = -1, k = 0;
    for (k = THROW_DIST; k < Math.max(W, H); k++) {
      const x = b.x + dx * k, y = b.y + dy * k;
      if (x < 1 || y < 1 || x > W - 2 || y > H - 2) break;
      const i = idx(x, y);
      if (isFloor(g.map[i]) && !g.bombAt[i]) { tx = x; ty = y; break; }
    }
    if (tx < 0) for (k = THROW_DIST - 1; k >= 1; k--) {
      const x = b.x + dx * k, y = b.y + dy * k;
      if (x < 1 || y < 1 || x > W - 2 || y > H - 2) continue;
      const i = idx(x, y);
      if (isFloor(g.map[i]) && !g.bombAt[i]) { tx = x; ty = y; break; }
    }
    if (tx < 0) return false;
    g.bombAt[idx(b.x, b.y)] = null;
    b.vx = b.vy = 0;
    b.air = { x0: b.x, y0: b.y, tx, ty, t: 0, dur: 0.18 + 0.08 * k };
    for (const q of g.players) if (q) q.ghost.delete(b.id);
    ev(g, 'throw', p.seat, -1);
    return true;
  }

  function blastCells(g, bx, by, fire, hit) {
    const out = [[bx, by]], used = new Set();
    const ray = (x0, y0, dx, dy, n) => {
      for (let k = 1; k <= n; k++) {
        const x = x0 + dx * k, y = y0 + dy * k, i = idx(x, y);
        if (x < 0 || y < 0 || x >= W || y >= H) break;
        const c = g.map[i];
        if (c === 'C') { if (hit) hit.giant = true; break; }
        if (c === '#') break;
        out.push([x, y]);
        if (c === 'x') break;
        if (isGate(c) && !used.has(i)) { // the blast goes in one gate and keeps going out of the linked one(s)
          used.add(i);
          for (const e of gateExits(g, i)) { if (used.has(e)) continue; used.add(e); out.push([e % W, (e / W) | 0]); ray(e % W, (e / W) | 0, dx, dy, n - k); }
          break;
        }
      }
    };
    for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) ray(bx, by, dx, dy, fire);
    return out;
  }

  function explode(g, b) {
    g.bombs.splice(g.bombs.indexOf(b), 1);
    if (g.bombAt[idx(b.x, b.y)] === b) g.bombAt[idx(b.x, b.y)] = null;
    for (const p of g.players) if (p) p.ghost.delete(b.id);
    const hit = { giant: false };
    for (const [x, y] of blastCells(g, b.x, b.y, b.fire, hit)) {
      const i = idx(x, y);
      if (g.map[i] === 'x') { g.map[i] = '.'; g.drops[i] = g.hid[i]; g.hid[i] = null; }
      if (g.items[i] && !g.drops[i]) g.items[i] = null;
      g.flames[i] = FLAME_TIME; g.flameOwner[i] = b.o;
      const ob = g.bombAt[i];
      if (ob && ob !== b) ob.t = Math.min(ob.t, 0.05);
      for (const mb of g.bombs) if (mb !== b && !mb.air && mb.x === x && mb.y === y) mb.t = Math.min(mb.t, 0.05);
    }
    if (hit.giant) wakeGiant(g, b.o);
  }

  // ---- the giant storm cloud asleep in the middle of the storm map. A blast that hits it wakes it up:
  // it marks 5 cells, then lightning strikes them (works like a bomb blast), and it falls asleep again.
  const GIANT_WARN = 1.1, GIANT_AWAKE = 2.4, GIANT_NAP = 3, GIANT_BOLTS = 5;
  function wakeGiant(g, by) {
    const G = g.giant; if (!G || G.st !== 0 || G.cd > 0) return;
    const free = i => isFloor(g.map[i]) && !g.bombAt[i];
    const gcx = G.x0 + 1, gcy = G.y0 + 0.5, near = (x, y) => !g.royale || Math.hypot(x - gcx, y - gcy) <= 9;
    const all = []; for (let i = 0; i < W * H; i++) if (free(i) && near(i % W, (i / W) | 0)) all.push(i);
    const alive = g.players.filter(p => p && p.st === 0 && near(p.x, p.y)), pick = new Set();
    for (let k = 0; k < GIANT_BOLTS * 6 && pick.size < GIANT_BOLTS && all.length; k++) {
      let i;
      if (alive.length && g.rand() < 0.5) { // half the bolts land around someone
        const p = alive[(g.rand() * alive.length) | 0], x = Math.round(p.x) + ((g.rand() * 3) | 0) - 1, y = Math.round(p.y) + ((g.rand() * 3) | 0) - 1;
        if (x < 1 || y < 1 || x > W - 2 || y > H - 2 || !free(idx(x, y))) continue;
        i = idx(x, y);
      } else i = all[(g.rand() * all.length) | 0];
      pick.add(i);
    }
    G.st = 1; G.t = 0; G.warn = [...pick]; G.by = by;
    ev(g, 'giantWake', by, -1);
  }
  function giantStep(g, dt) {
    const G = g.giant; if (!G) return;
    if (G.st === 0) { if (G.cd > 0) G.cd -= dt; return; }
    const t0 = G.t; G.t += dt;
    if (t0 < GIANT_WARN && G.t >= GIANT_WARN) {
      for (const i of G.warn) {
        if (g.map[i] === 'x') { g.map[i] = '.'; g.drops[i] = g.hid[i]; g.hid[i] = null; }
        if (g.items[i] && !g.drops[i]) g.items[i] = null;
        g.flames[i] = FLAME_TIME; g.flameOwner[i] = -4;
        const ob = g.bombAt[i]; if (ob) ob.t = Math.min(ob.t, 0.05);
      }
      ev(g, 'bolt', -4, G.warn.join('.'));
    }
    if (G.t >= GIANT_AWAKE) { G.st = 0; G.t = 0; G.warn = []; G.cd = GIANT_NAP; ev(g, 'giantSleep', -4, -1); }
  }

  function placeBomb(g, p, want) {
    if (p.st !== 0) return;
    let cx = Math.round(p.x), cy = Math.round(p.y);
    // remote players send the cell they saw themselves on (their screen is ahead of ours): trust it if adjacent
    if (typeof want === 'number' && want >= 0 && want < W * H) {
      const wx = want % W, wy = (want / W) | 0;
      if (Math.abs(wx - cx) + Math.abs(wy - cy) <= 1 && Math.abs(wx - p.x) < 1.6 && Math.abs(wy - p.y) < 1.6 && isFloor(g.map[want])) { cx = wx; cy = wy; }
    }
    const i = idx(cx, cy);
    if (g.bombAt[i] && p.thr && !g.bombAt[i].vx && !g.bombAt[i].vy) { throwBomb(g, p, g.bombAt[i]); return; }
    if (g.bombAt[i] || !isFloor(g.map[i])) return;
    const out = g.bombs.filter(b => b.o === p.seat).length;
    if (out >= effBombs(p)) return;
    const b = { id: ++g.bombId, x: cx, y: cy, fx: cx, fy: cy, z: 0, vx: 0, vy: 0, air: null, t: BOMB_TIME, o: p.seat, fire: effFire(p) };
    g.bombs.push(b); g.bombAt[i] = b;
    for (const q of g.players) if (q && q.st !== 2 && Math.abs(q.x - cx) < 0.95 && Math.abs(q.y - cy) < 0.95) q.ghost.add(b.id);
  }

  const SUDDEN_AT = 90;
  function suddenDeath(g, dt) {
    if (!g.sd) { g.sd = { k: 0, acc: 0 }; ev(g, 'sudden', -1, -1); }
    g.sd.acc += dt;
    while (g.sd.acc >= SUDDEN_STEP && g.sd.k < SPIRAL.length) {
      g.sd.acc -= SUDDEN_STEP;
      const i = SPIRAL[g.sd.k++];
      if (g.map[i] === '#' || g.map[i] === 'C') continue;
      if (g.map[i] === 'r') { const k = g.rifts.findIndex(r => r.a === i || r.b === i); if (k >= 0) { const r = g.rifts[k], o = r.a === i ? r.b : r.a; if (g.map[o] === 'r') g.map[o] = '.'; g.rifts.splice(k, 1); } }
      g.map[i] = '#'; g.items[i] = null; g.hid[i] = null; g.drops[i] = null; g.flames[i] = 0;
      const b = g.bombAt[i];
      if (b) { g.bombs.splice(g.bombs.indexOf(b), 1); g.bombAt[i] = null; }
      const x = i % W, y = (i / W) | 0;
      for (const p of g.players) if (p && p.st !== 2 && Math.round(p.x) === x && Math.round(p.y) === y) { p.st = 2; ev(g, 'crush', -1, p.seat); }
    }
  }

  function aliveTeams(g) {
    const s = new Set();
    for (const p of g.players) if (p && p.st !== 2) s.add(p.team);
    return s;
  }

  // inputs[seat] = {dx, dy, bomb, needle}
  function step(g, dt, inputs) {
    if (g.phase === 'count') {
      g.t -= dt;
      if (g.t <= 0) { g.phase = 'play'; ev(g, 'start', -1, -1); }
      return;
    }
    if (g.phase === 'end') { g.t -= dt; return; }
    if (g.phase !== 'play') return;
    g.timeLeft -= dt; g.stepN++;
    if (g.royale) zoneStep(g, dt);
    else if (g.timeLeft <= SUDDEN_AT) suddenDeath(g, dt);

    for (const p of g.players) {
      if (!p || p.st === 2) continue;
      const inp = inputs[p.seat] || {};
      if (p.inv > 0) p.inv -= dt;
      if (p.pw > 0) { p.pw -= dt; if (p.pw <= 0) { p.pw = 0; ev(g, 'powerEnd', p.seat, -1); } }
      if (p.st === 1) {
        p.trapT -= dt;
        if (inp.needle && p.needles > 0) { p.needles--; p.st = 0; p.inv = 1.2; ev(g, 'escape', p.seat, p.seat); }
        else if (p.trapT <= 0) {
          p.st = 2;
          const k = g.players[p.trapBy];
          if (k && k !== p && k.team !== p.team) { k.kills++; g.score[k.seat] += KILL_PTS; ev(g, 'drown', k.seat, p.seat); }
          else ev(g, 'drown', -1, p.seat);
          continue;
        }
      }
      p.sinceAcc = (p.sinceAcc || 0) + dt; if (p.lockT > 0) p.lockT -= dt;
      if (p.wet > 0) { p.wet -= dt; if (p.wet <= 0) p.wet = 0; }
      if (p.stun > 0) { p.stun -= dt; p.moving = 0; if (p.stun <= 0) p.stun = 0; continue; } // dazed by a bee: no moving, no bombs
      if (!(inp.pos && p.st === 0 && acceptPos(g, p, inp))) movePlayer(g, p, inp.dx | 0, inp.dy | 0, dt);
      if (inp.bomb) placeBomb(g, p, inp.cell);
      for (const id of [...p.ghost]) {
        const b = g.bombs.find(bb => bb.id === id);
        if (!b || Math.abs(p.x - b.x) >= 0.95 || Math.abs(p.y - b.y) >= 0.95) p.ghost.delete(id);
      }
    }

    for (const n of g.npcs) npcStep(g, n, dt);
    giantStep(g, dt);
    if (g.mapId === 'classic' || g.royale) beesStep(g, dt);
    if (g.mapId === 'river' || g.royale) geyserStep(g, dt);
    for (let k = g.flyItems.length - 1; k >= 0; k--) {
      const f = g.flyItems[k]; f.t += dt;
      const u = Math.min(1, f.t / f.dur);
      f.fx = f.x0 + (f.tx - f.x0) * u; f.fy = f.y0 + (f.ty - f.y0) * u; f.z = 2 * (1 - u) + 4 * 0.8 * u * (1 - u);
      if (u >= 1) { const i = idx(f.tx, f.ty); if (isFloor(g.map[i]) && !g.bombAt[i]) g.items[i] = f.k; g.flyItems.splice(k, 1); }
    }
    // portals and space rifts
    if (g.mapId === 'portal' || g.royale) {
      riftStep(g);
      for (const p of g.players) {
        if (!p || p.st !== 0) continue;
        const cx = Math.round(p.x), cy = Math.round(p.y), cell = idx(cx, cy);
        if (p.gateLock !== undefined && p.gateLock !== cell) p.gateLock = -1; // stepped off the rift we came out of
        if (p.tpCd > 0) { p.tpCd -= dt; continue; }
        if (Math.abs(p.x - cx) >= 0.35 || Math.abs(p.y - cy) >= 0.35 || cell === p.gateLock) continue;
        if (g.map[cell] === 'o') teleport(g, p, cell);
        else if (g.map[cell] === 'r') {
          const ex = gateExits(g, cell)[0]; if (ex === undefined || openRoom(g, ex, 3) < 3) continue; // far side blocked: stay put
          p.x = ex % W; p.y = (ex / W) | 0; p.ghost.clear(); p.lockT = 0.7; p.gateLock = ex; p.tpCd = 0.3;
          ev(g, 'tele', p.seat, cell * 10000 + ex);
        }
      }
    }
    // bombs
    moveBombs(g, dt);
    for (const b of g.bombs) b.t -= dt;
    let guard = 0;
    while (guard++ < 200) {
      const b = g.bombs.find(bb => bb.t <= 0 && !bb.air);
      if (!b) break;
      explode(g, b);
    }
    // flames
    for (let i = 0; i < W * H; i++) {
      if (g.flames[i] > 0) {
        g.flames[i] -= dt;
        if (g.flames[i] <= 0) { g.flames[i] = 0; g.flameOwner[i] = -1; if (g.drops[i]) { g.items[i] = g.drops[i]; g.drops[i] = null; } }
      }
    }
    // players vs flames / items
    for (const p of g.players) {
      if (!p || p.st === 2) continue;
      const i = idx(Math.round(p.x), Math.round(p.y));
      if (p.st === 0 && p.inv <= 0 && g.flames[i] > 0) {
        p.st = 1; p.trapT = TRAP_TIME; p.trapBy = g.flameOwner[i]; ev(g, 'trap', g.flameOwner[i], p.seat);
      }
      if (p.st === 0 && g.items[i]) {
        const it = g.items[i]; g.items[i] = null;
        if (it === 'b') p.maxBombs = Math.min(8, p.maxBombs + 1);
        else if (it === 'f') p.fire = Math.min(8, p.fire + 1);
        else if (it === 's') p.spd = Math.min(MAX_SPEED_LVL, p.spd + 1);
        else if (it === 'n') p.needles = Math.min(3, p.needles + 1);
        else if (it === 'k') p.kick = 1;
        else if (it === 't') p.thr = 1;
        else if (it === 'p') p.pw = POWER_TIME;
        ev(g, 'item', p.seat, it);
      }
    }
    // touch trapped players
    for (const a of g.players) {
      if (!a || a.st !== 0) continue;
      for (const b of g.players) {
        if (!b || b === a || b.st !== 1) continue;
        if (Math.abs(a.x - b.x) < 0.7 && Math.abs(a.y - b.y) < 0.7) {
          if (a.team !== b.team) { b.st = 2; a.kills++; g.score[a.seat] += KILL_PTS; ev(g, 'pop', a.seat, b.seat); }
          else if (g.mode === 'team') { b.st = 0; b.inv = 1.2; ev(g, 'rescue', a.seat, b.seat); }
        }
      }
    }
    // knock-out order, for the final standings
    for (const p of g.players) if (p && p.st === 2 && !p.out) p.out = (g.outN = (g.outN || 0) + 1);
    // end conditions
    const teams = aliveTeams(g);
    const total = new Set(g.players.filter(Boolean).map(p => p.team)).size;
    if ((total > 1 && teams.size <= 1) || (total <= 1 && teams.size === 0) || g.timeLeft <= 0) {
      g.endHold += dt;
      if (g.endHold > 0.6 || g.timeLeft <= 0) {
        g.phase = 'end'; g.t = END_TIME;
        if (teams.size === 1 && g.timeLeft > 0) {
          const team = [...teams][0];
          g.winner = team;
          for (const p of g.players) if (p && p.team === team) { g.wins[p.seat]++; g.score[p.seat] += WIN_PTS; }
          ev(g, 'win', team, -1);
        } else { g.winner = -2; ev(g, 'draw', -1, -1); }
      }
    } else g.endHold = 0;
  }

  // ===== bots =====
  function dangerMap(g) {
    const D = new Float32Array(W * H).fill(Infinity);
    for (let i = 0; i < W * H; i++) if (g.flames[i] > 0) D[i] = 0;
    const T = new Map(); for (const b of g.bombs) T.set(b, b.air ? Math.max(b.t, 0.6) : b.t);
    // chain relaxation
    for (let it = 0; it < 6; it++) {
      for (const b of g.bombs) {
        const tb = T.get(b);
        for (const [x, y] of blastCells(g, b.x, b.y, b.fire)) {
          const ob = g.bombAt[idx(x, y)];
          if (ob && T.get(ob) > tb) T.set(ob, tb);
        }
      }
    }
    for (const b of g.bombs) {
      const tb = T.get(b), bx = b.air ? b.air.tx : b.x, by = b.air ? b.air.ty : b.y;
      for (const [x, y] of blastCells(g, bx, by, b.fire)) { const i = idx(x, y); if (tb < D[i]) D[i] = tb; }
      if (b.vx || b.vy) for (let k = 1; k < 6; k++) { // sliding: mark the path as risky
        const x = b.x + b.vx * k, y = b.y + b.vy * k; if (!isFloor(g.map[idx(x, y)])) break;
        for (const [xx, yy] of blastCells(g, x, y, b.fire)) { const i = idx(xx, yy); if (tb < D[i]) D[i] = tb; }
      }
    }
    if (g.giant && g.giant.st === 1 && g.giant.t < GIANT_WARN) for (const i of g.giant.warn) D[i] = Math.min(D[i], GIANT_WARN - g.giant.t);
    if (g.sd) for (let j = 0; j < 10 && g.sd.k + j < SPIRAL.length; j++) {
      const i = SPIRAL[g.sd.k + j], tt = (j + 1) * SUDDEN_STEP - g.sd.acc;
      if (tt < D[i]) D[i] = Math.max(0, tt);
    }
    return D;
  }

  // BFS. mode 'flee': may cross danger cells if arrival safely before blast; 'safe': only D==Inf cells
  function bfs(g, p, D, mode, extraBlast, cap) {
    const sx = Math.round(p.x), sy = Math.round(p.y);
    const speed = BASE_SPEED + effSpd(p) * SPEED_STEP;
    const dist = new Int16Array(W * H).fill(-1), par = new Int16Array(W * H).fill(-1);
    const q = [idx(sx, sy)]; dist[q[0]] = 0;
    for (let h = 0; h < q.length; h++) {
      const c = q[h], cx = c % W, cy = (c / W) | 0;
      if (cap && dist[c] >= cap) continue; // big map: only look around nearby
      for (const [dx, dy] of [[1, 0], [-1, 0], [0, 1], [0, -1]]) {
        const nx = cx + dx, ny = cy + dy, n = idx(nx, ny);
        if (dist[n] >= 0 || !passable(g, p, nx, ny) || g.flames[n] > 0) continue;
        let d = D[n]; if (extraBlast && extraBlast.has(n)) d = Math.min(d, BOMB_TIME);
        const arrive = (dist[c] + 1) / speed;
        if (mode === 'safe' && (d !== Infinity || g.map[n] === 'o')) continue;
        if (mode === 'flee' && d !== Infinity && arrive + 0.45 > d) continue;
        dist[n] = dist[c] + 1; par[n] = c; q.push(n);
      }
    }
    return { dist, par, order: q, start: idx(sx, sy), speed };
  }

  function firstStep(r, target) {
    let c = target;
    while (r.par[c] !== -1 && r.par[c] !== r.start) c = r.par[c];
    return c;
  }

  function dirTo(p, cell) {
    const tx = cell % W, ty = (cell / W) | 0;
    const ex = tx - p.x, ey = ty - p.y;
    if (Math.abs(ex) < 0.06 && Math.abs(ey) < 0.06) return { dx: 0, dy: 0 };
    if (Math.abs(ex) > Math.abs(ey)) return { dx: Math.sign(ex), dy: 0 };
    return { dx: 0, dy: Math.sign(ey) };
  }

  function botThink(g, p) {
    const out = { dx: 0, dy: 0, bomb: false, needle: false };
    if (!p || p.st === 2) return out;
    if (p.st === 1) { if (p.needles > 0 && p.trapT < TRAP_TIME - 0.6) out.needle = true; return out; }
    // one danger map per tick is shared by every bot (16 bots on a 41x41 map add up)
    if (g._dmN !== g.stepN || !g._dm) { g._dm = dangerMap(g); g._dmN = g.stepN; }
    const D = g._dm, cap = g.royale ? 13 : 0;
    const sx = Math.round(p.x), sy = Math.round(p.y), si = idx(sx, sy);
    // battle royale: where the safe circle is heading, and how urgent it is to get there
    const Z = g.zone; let zx = 0, zy = 0, zr = 0, zw = 0;
    if (Z) {
      if (Z.st === 2) { zx = Z.x; zy = Z.y; zr = Z.r; } else { zx = Z.tx; zy = Z.ty; zr = Z.tr; }
      const outNow = Math.hypot(p.x - Z.x, p.y - Z.y) - Z.r, outNext = Math.hypot(p.x - zx, p.y - zy) - zr;
      zw = outNow > -1.5 ? 4 : outNext > 0 ? (Z.st === 1 || Z.t < 15 ? 2.2 : 0.9) : 0.5;
    }
    const zpen = (cx, cy) => Z ? Math.max(0, Math.hypot(cx - zx, cy - zy) - zr * 0.7) * zw : 0;
    const go = (r, target) => {
      if (target === r.start) return Object.assign(out, dirTo(p, target));
      return Object.assign(out, dirTo(p, firstStep(r, target)));
    };
    if (D[si] !== Infinity) {
      const r = bfs(g, p, D, 'flee', null, cap);
      let best = -1;
      for (const c of r.order) if (D[c] === Infinity && g.map[c] !== 'o') { best = c; break; }
      if (best >= 0) return go(r, best);
      return out;
    }
    const r = bfs(g, p, D, 'safe', null, cap);
    const enemies = g.players.filter(q => q && q !== p && q.st !== 2 && q.team !== p.team);
    // pop trapped enemies
    let tgt = -1, bd = 1e9;
    for (const e of enemies) if (e.st === 1) {
      const c = idx(Math.round(e.x), Math.round(e.y));
      if (r.dist[c] >= 0 && r.dist[c] < bd) { bd = r.dist[c]; tgt = c; }
    }
    // rescue teammates
    if (tgt < 0 && g.mode === 'team') for (const m of g.players) if (m && m !== p && m.team === p.team && m.st === 1) {
      const c = idx(Math.round(m.x), Math.round(m.y));
      if (r.dist[c] >= 0 && r.dist[c] < bd) { bd = r.dist[c]; tgt = c; }
    }
    if (tgt >= 0) return go(r, tgt);

    // bomb decision
    const myOut = g.bombs.filter(b => b.o === p.seat).length;
    if (myOut < effBombs(p) && !g.bombAt[si] && p.ai.cool <= 0) {
      const cells = blastCells(g, sx, sy, effFire(p));
      let crates = 0, hitEnemy = false;
      for (const [x, y] of cells) {
        if (g.map[idx(x, y)] === 'x') crates++;
        for (const e of enemies) if (e.st === 0 && Math.round(e.x) === x && Math.round(e.y) === y) hitEnemy = true;
      }
      const nearEnemy = enemies.some(e => e.st === 0 && Math.abs(e.x - sx) + Math.abs(e.y - sy) <= 2.2);
      if (crates > 0 || hitEnemy || nearEnemy) {
        const hb = { id: -1, x: sx, y: sy, t: BOMB_TIME, o: p.seat, fire: effFire(p) };
        g.bombs.push(hb); g.bombAt[si] = hb;
        const D2 = dangerMap(g);
        const gp = { ...p, ghost: new Set([...p.ghost, -1]) };
        const fr = bfs(g, gp, D2, 'flee', null, cap);
        g.bombs.pop(); g.bombAt[si] = null;
        let ok = false;
        for (const c of fr.order) if (D2[c] === Infinity && g.map[c] !== 'o' && fr.dist[c] / fr.speed < Math.min(BOMB_TIME, D2[si]) - 0.6) { ok = true; break; }
        if ((ok && g.rand() < 0.9) || (!ok && g.sd && hitEnemy && g.rand() < 0.08)) { out.bomb = true; p.ai.cool = 0.35; return out; }
      }
    }
    if (p.ai.cool > 0) p.ai.cool -= 1 / 30;

    // items
    tgt = -1; bd = 1e9;
    for (const c of r.order) if (g.items[c] && r.dist[c] < bd && r.dist[c] <= 9 && zpen(c % W, (c / W) | 0) < 2) { bd = r.dist[c]; tgt = c; }
    if (tgt >= 0) return go(r, tgt);
    // spot next to crate or enemy
    let bestScore = -1e9;
    for (const c of r.order) {
      const cx = c % W, cy = (c / W) | 0;
      let score = -r.dist[c] * 0.6;
      let crates = 0;
      for (const [x, y] of blastCells(g, cx, cy, p.fire)) if (g.map[idx(x, y)] === 'x') crates++;
      score += crates * 2 - zpen(cx, cy);
      for (const e of enemies) {
        const d = Math.abs(e.x - cx) + Math.abs(e.y - cy);
        if (e.st === 0) score += Math.max(0, 4 - d) * (g.sd ? 3 : 1.5);
      }
      if (score > bestScore) { bestScore = score; tgt = c; }
    }
    if (tgt >= 0 && tgt !== r.start) return go(r, tgt);
    if (tgt === r.start && bestScore > 0) {
      // already at a good spot; nothing safe to bomb -> idle
      return Object.assign(out, dirTo(p, r.start));
    }
    if (Z) { // nothing better to do: head for the safe circle
      let best = -1, bdd = 1e9;
      for (const c of r.order) { const d = Math.hypot(c % W - zx, ((c / W) | 0) - zy); if (d < bdd) { bdd = d; best = c; } }
      if (best >= 0 && best !== r.start) return go(r, best);
    }
    // wander toward nearest enemy via any path
    const e = enemies[0];
    if (e) {
      let best = -1, bdd = 1e9;
      for (const c of r.order) { const d = Math.abs(e.x - c % W) + Math.abs(e.y - ((c / W) | 0)); if (d < bdd) { bdd = d; best = c; } }
      if (best >= 0) return go(r, best);
    }
    return Object.assign(out, dirTo(p, r.start));
  }

  // ===== snapshot =====
  function encode(g) {
    let m = '';
    for (let i = 0; i < W * H; i++) {
      if (g.flames[i] > 0) m += '*';
      else if (g.map[i] !== '.') m += g.map[i];
      else m += g.items[i] || '.';
    }
    return {
      W, H, ph: g.phase, t: Math.round(g.t * 10) / 10, tl: Math.max(0, Math.ceil(g.timeLeft)), md: g.mode, m,
      p: g.players.map(p => p ? [Math.round(p.x * 100), Math.round(p.y * 100), p.st, p.dir, effBombs(p), effFire(p), effSpd(p), p.needles, p.kills, Math.max(0, Math.round(p.trapT * 10)), p.moving, p.team, p.inv > 0 ? 1 : 0, p.kick, p.thr, Math.ceil(p.pw * 10), Math.ceil((p.stun || 0) * 10), Math.ceil((p.wet || 0) * 10), Math.round((p.gas || 0) * 100), p.out || 0] : 0),
      zn: g.zone ? [g.zone.x, g.zone.y, g.zone.r, g.zone.tx, g.zone.ty, g.zone.tr].map(v => Math.round(v * 100)).concat([g.zone.ph, g.zone.st, Math.ceil(g.zone.t), ZONE.length]) : 0,
      bio: g.bioSpec || 0,
      rf: (g.rifts || []).map(r => [r.a, r.b]),
      gi: g.giant ? [g.giant.x0, g.giant.y0, g.giant.w, g.giant.h, g.giant.st, Math.round(g.giant.t * 10), g.giant.warn] : 0,
      gy: (g.geysers || []).map(q => [q.s, q.t, Math.round(q.k / GEYSER_FLY * 100)]),
      be: (g.bees || []).filter(b => b.st !== 3).map(b => [Math.round(b.x * 100), Math.round(b.y * 100), Math.round(b.z * 100), b.st === 1 ? 1 : 0, b.id]),
      fi: g.flyItems.map(f => [Math.round(f.fx * 100), Math.round(f.fy * 100), Math.round(f.z * 100), f.k, idx(f.tx, f.ty)]),
      b: g.bombs.map(b => [Math.round(b.fx * 100), Math.round(b.fy * 100), Math.round(Math.max(0, b.t) * 10), b.o, Math.round((b.z || 0) * 100), b.air ? idx(b.air.tx, b.air.ty) : -1]),
      e: g.events.slice(-8), w: g.wins, sc: g.score, wn: g.winner, mp: g.mapId,
      n: g.npcs.map(n => [Math.round(n.x * 100), Math.round(n.y * 100), n.anim > 0 ? 2 : n.next < 1.3 ? 1 : 0]), sd: g.sd ? 1 : 0,
    };
  }

  // preview map for lobby
  function preview(seed, mode) { const g = createGame({ seed, mode, players: [null, null, null, null] }); g.phase = 'lobby'; return g; }

  setDims('normal');
  // client-side prediction: move a lightweight copy of the player against a map snapshot
  function predictMove(world, p, dx, dy, dt) { movePlayer(world, p, dx, dy, dt); }
  function useDims(w, h) { if (w && h && (w !== W || h !== H)) { W = w; H = h; } }
  return { RANDOM_MAPS, maxSeats, ZONE, bioGrid, setDims, predictMove, useDims, get W() { return W; }, get H() { return H; }, SIZES, MAPS, COUNT_TIME, KILL_PTS, WIN_PTS, BOMB_TIME, TRAP_TIME, get ROUND_TIME() { return ROUND_TIME; }, createGame, step, botThink, encode, preview, blastCells };
})();



// ===== Boom room server: runs the match for everyone (Cloudflare Durable Object) =====
const BOT_NAMES = ['Bot Bánh Bao', 'Bot Trà Sữa', 'Bot Kẹo Dẻo', 'Bot Bắp Rang', 'Bot Bánh Mì', 'Bot Kem Que', 'Bot Xôi Gà', 'Bot Chè Bưởi', 'Bot Bún Chả', 'Bot Phở Bò', 'Bot Nem Rán', 'Bot Bánh Xèo', 'Bot Chả Giò', 'Bot Gỏi Cuốn', 'Bot Bánh Flan', 'Bot Sữa Chua'];
const MAXP = 16, Z = () => new Array(MAXP).fill(0);
const TEAM_NAME = ['Đội Đỏ-Vàng', 'Đội Xanh-Lá'];
const TRAIT_KEYS = ['b', 's', 'f', 'n'];
const PICK_TIME = 10, TICK_MS = 1000 / 30;
const clean = (s, n) => String(s ?? '').replace(/[\u0000-\u001f\u007f​-‏‪-‮⁠-⁯﻿]/g, '').trim().slice(0, n);
const AUTO = {
  trap: (a, b, self) => self ? [`Ối! ${b} tự nhốt mình trong bong bóng!`, `${b} dính chiêu của chính mình, tai hại quá!`] : [`${b} bị ${a} nhốt vào bong bóng rồi!`, `Pha đặt bóng tuyệt vời của ${a}! ${b} đang gặp nguy!`, `${b} dính đòn! Ai sẽ đến chọc bong bóng đây?`],
  pop: (a, b) => [`${a} chọc vỡ bong bóng, ${b} phải rời cuộc chơi!`, `Kết liễu gọn gàng! ${a} loại ${b}!`],
  drown: (a, b) => [`${b} không kịp thoát ra, đáng tiếc!`],
  rescue: (a, b) => [`${a} giải cứu đồng đội ${b} quá kịp thời!`, `Tinh thần đồng đội! ${a} cứu ${b}!`],
  escape: (a, b) => [`${b} dùng kim thoát hiểm ngoạn mục!`],
  crush: (a, b) => [`${b} bị tường đè, quá đen đủi!`],
  giantWake: (a) => [`${a} vừa đánh thức Mây Khổng Lồ! Sét sắp đánh, chạy mau!`, `Ầm! Mây Khổng Lồ tỉnh giấc, ai đứng trong ô vàng thì nguy rồi!`],
  soak: (a, b) => [`Con cá phun nước trúng ${b}, giờ đi chậm như rùa!`, `Ào! ${b} ướt sũng vì cá phun, 4 giây lết từng bước!`],
  rift: () => [`Không gian nứt toác! Một cặp vết nứt mới vừa mở, ai sẽ tận dụng được nó?`, `Vết nứt không gian xuất hiện! Coi chừng bom bay xuyên qua đấy!`],
  sting: (a, b) => [`Ối! ${b} bị ong đốt, đứng hình 2 giây!`, `Con ong trong bụi cỏ vừa chích ${b}! Cẩn thận kẻo dính bom!`],
  sudden: () => [`Đột tử! Tường đang sập, các bạn mau ra giữa sân!`],
  gas: (a, b) => [`${b} lạc ngoài bo, hít khí độc và bị nhốt vào bong bóng!`, `Khí độc không tha ai! ${b} chậm chân mất rồi!`],
  zone: () => [`Vòng bo bắt đầu thu hẹp! Ai còn ở ngoài thì chạy mau!`, `Bo đang khép lại, vào trong vòng trắng ngay các bạn ơi!`],
  start: () => [`Trận đấu bắt đầu! Chúc các bạn may mắn!`, `Vào trận! Ai sẽ là người trụ lại cuối cùng?`],
};

class RoomHost {
  constructor(room) {
    this.room = room; // { peers(): [{id, p, at}], srvSet(patch), feed(text) }
    Object.assign(this, {
      g: null, seats: [0, 1, 2, 3].map(i => ({ type: 'bot', peer: null, name: BOT_NAMES[i] })), seed: (Math.random() * 1e9) | 0, mode: 'ffa', paused: false,
      size: 'normal', mapSel: 'random', curMap: 'classic', npcN: 1, auto: true, autoCm: true, autoSeat: true,
      lastIn: {}, wins: Z(), score: Z(), botTraits: ['b', 's', 'f', 'n', 'b', 's', 'f', 'n'], occ: new Array(MAXP).fill(''), evId: 0,
      rk: (Math.random() * 1e6) | 0, tick: 0, cmQueue: [], cmLast: 0, cmId: 0, seenEv: 0, kicked: new Set(), forced: new Map(),
    });
    this.curMap = this.pickMap();
    this.rebuildLobby();
  }
  peers() { return this.room.peers(); }
  peer(id) { return this.peers().find(p => p.id === id); }
  seatTrait(i) {
    const s = this.seats[i];
    if (s.type === 'human') { const t = this.peer(s.peer)?.p?.tr; return TRAIT_KEYS.includes(t) ? t : 'b'; }
    return this.botTraits[i] || 'b';
  }
  playersCfg() { return this.seats.map((s, i) => s.type === 'empty' ? null : { name: s.type === 'bot' ? s.name || BOT_NAMES[i] : s.name, bot: s.type === 'bot', trait: this.seatTrait(i) }); }
  pickMap() { if (this.mapSel !== 'random') return this.mapSel; const o = (SIM.RANDOM_MAPS || SIM.MAPS).filter(m => m !== this.curMap); return o[(Math.random() * o.length) | 0]; }
  setCount(n) {
    while (this.seats.length < n) { const i = this.seats.length; this.seats.push({ type: 'bot', peer: null, name: BOT_NAMES[i] }); }
    while (this.seats.length > n) { const s = this.seats.pop(); if (s.type === 'human' && s.peer) this.kicked.add(s.peer); }
  }
  fitSeats() { const cap = SIM.maxSeats(this.curMap), n = this.seats.length; if ((cap > 8 && n < cap) || n > cap) this.setCount(cap); } // the battle royale takes 16 seats
  create() { const g = SIM.createGame({ seed: this.seed || 1, map: this.curMap, size: this.size, npc: this.npcN > 0, npcN: this.npcN + (this.curMap === 'storm' ? 1 : 0), mode: this.mode, players: this.playersCfg(), wins: this.wins, score: this.score, evId: this.evId }); g.__size = g.size || this.size; return g; }
  newGame(phase) {
    this.seed = (Math.random() * 1e9) | 0; this.botTraits = Z().map(() => TRAIT_KEYS[(Math.random() * 4) | 0]);
    this.curMap = this.pickMap(); this.rk++;
    this.g = this.create(); this.g.phase = phase; if (phase === 'pick') this.g.t = PICK_TIME; this.lastIn = {};
  }
  rebuildPick(t, phase) { this.g = this.create(); this.g.phase = phase; this.g.t = t; }
  rebuildLobby() { this.g = this.create(); this.g.phase = 'lobby'; }
  sameNames() { const g = this.g; return g.players.every((p, i) => (p ? p.name + '|' + p.trait : null) === (this.seats[i].type === 'empty' ? null : this.seats[i].name + '|' + this.seatTrait(i))); }
  seatMaintenance() {
    const g = this.g, canSeat = !g || g.phase === 'lobby' || g.phase === 'end' || g.phase === 'pick';
    const peers = this.peers(), ids = new Set(peers.map(p => p.id)), wanting = [];
    for (const pe of peers) {
      const pr = pe.p || {};
      if (this.forced.has(pe.id) && (pr.wv || 0) !== this.forced.get(pe.id)) this.forced.delete(pe.id);
      if (this.forced.has(pe.id)) { wanting.push({ peer: pe.id, name: clean(pr.n, 16) || 'Người chơi' }); continue; }
      if (pr.want !== 'play') this.kicked.delete(pe.id);
      else if (!this.kicked.has(pe.id)) wanting.push({ peer: pe.id, name: clean(pr.n, 16) || 'Người chơi', sr: pr.sr });
    }
    const wantSet = new Set(wanting.map(w => w.peer));
    let changed = false;
    this.seats.forEach((s, i) => {
      if (s.type !== 'human') return;
      if (!ids.has(s.peer) || !wantSet.has(s.peer)) {
        if (g && g.phase !== 'lobby' && g.phase !== 'end' && g.players[i]) g.players[i].bot = true;
        s.type = 'bot'; s.peer = null; s.name = BOT_NAMES[i]; changed = true;
      } else {
        const w = wanting.find(w => w.peer === s.peer);
        if (w && w.name !== s.name) { s.name = w.name; if (g && g.players[i]) g.players[i].name = w.name; changed = true; }
      }
    });
    if (canSeat) for (const w of wanting) { // a player picked a particular free seat in the waiting room
      const k = w.sr; if (!Number.isInteger(k) || k < 0 || k >= this.seats.length || this.forced.has(w.peer)) continue;
      if (this.seats[k].type === 'human') continue;
      const from = this.seats.findIndex(s => s.type === 'human' && s.peer === w.peer);
      if (from >= 0) this.seats[from] = { type: 'bot', peer: null, name: BOT_NAMES[from] };
      this.seats[k] = { type: 'human', peer: w.peer, name: w.name }; changed = true;
    }
    if (canSeat && this.autoSeat) for (const w of wanting) {
      if (this.seats.some(s => s.type === 'human' && s.peer === w.peer)) continue;
      let k = this.seats.findIndex(s => s.type === 'empty'); if (k < 0) k = this.seats.findIndex(s => s.type === 'bot'); if (k < 0) break;
      this.seats[k] = { type: 'human', peer: w.peer, name: w.name }; changed = true;
    }
    this.seats.forEach((s, i) => { const key = s.type === 'human' ? 'h:' + s.peer : s.type; if (this.occ[i] !== key) { if (this.occ[i]) { this.wins[i] = 0; this.score[i] = 0; if (g) { g.wins[i] = 0; g.score[i] = 0; } } this.occ[i] = key; } });
    if (changed || (g && (g.phase === 'lobby' || g.phase === 'pick') && !this.sameNames())) {
      if (g && g.phase === 'lobby') this.rebuildLobby(); else if (g && g.phase === 'pick') this.rebuildPick(g.t, 'pick');
    }
  }
  applySeat(i) {
    const g = this.g, s = this.seats[i];
    if (g.phase === 'lobby') return this.rebuildLobby();
    if (g.phase === 'pick') return this.rebuildPick(g.t, 'pick');
    const p = g.players[i]; if (!p) return;
    if (s.type === 'human') { p.bot = false; p.name = s.name; } else { p.bot = true; p.name = s.name || BOT_NAMES[i]; }
  }
  // commands from the room's admin (the player who runs the host panel)
  command(c, from) {
    const v = c.v, g = this.g, idle = g.phase === 'lobby' || g.phase === 'end';
    switch (c.k) {
      case 'mode': if (['ffa', 'team'].includes(v)) { this.mode = v; if (idle) this.rebuildLobby(); } break;
      case 'size': if (SIM.SIZES[v]) { this.size = v; if (idle) this.rebuildLobby(); } break;
      case 'map': if (v === 'random' || SIM.MAPS.includes(v)) { this.mapSel = v; if (idle) { this.curMap = this.pickMap(); this.fitSeats(); this.rebuildLobby(); } } break;
      case 'npcN': { const n = Math.round(+v); if (n >= 0 && n <= 10) { this.npcN = n; if (idle) this.rebuildLobby(); } break; }
      case 'count': {
        const n = Math.round(+v); if (!(n >= 2 && n <= SIM.maxSeats(this.curMap)) || !(idle || g.phase === 'pick')) break;
        this.setCount(n);
        if (g.phase === 'pick') this.rebuildPick(g.t, 'pick'); else this.rebuildLobby();
        break;
      }
      case 'auto': this.auto = !!v; break;
      case 'autoCm': this.autoCm = !!v; break;
      case 'autoSeat': this.autoSeat = !!v; break;
      case 'start': this.seatMaintenance(); if (this.g.players.some(Boolean)) this.newGame('pick'); break;
      case 'newmap': this.seed = (Math.random() * 1e9) | 0; if (g.phase === 'lobby') { this.curMap = this.pickMap(); this.rebuildLobby(); } else this.newGame('pick'); break;
      case 'stop': this.seed = (Math.random() * 1e9) | 0; this.rk++; this.paused = false; this.rebuildLobby(); break;
      case 'reset': this.wins = Z(); this.score = Z(); g.wins = g.wins.map(() => 0); g.score = g.score.map(() => 0); break;
      case 'pause': if (g.phase !== 'lobby') { this.paused = !this.paused; this.room.feed(this.paused ? '⏸ Host đã tạm dừng trận' : '▶ Trận đấu tiếp tục'); } break;
      case 'cm': this.comment(v); break;
      case 'seat': { const i = v && v.i; if (i >= 0 && i < this.seats.length && this.seats[i].type !== 'human') { this.seats[i] = v.type === 'bot' ? { type: 'bot', peer: null, name: BOT_NAMES[i] } : { type: 'empty', peer: null, name: '' }; if (g.phase === 'lobby') this.rebuildLobby(); else if (g.phase === 'pick') this.rebuildPick(g.t, 'pick'); } break; }
      case 'unseat': { const k = v | 0, s = this.seats[k]; if (s && s.type === 'human') { this.kicked.add(s.peer); this.forced.delete(s.peer); this.seats[k] = { type: 'bot', peer: null, name: BOT_NAMES[k] }; this.applySeat(k); } break; }
      case 'assign': {
        const peer = v && v.peer, k = v && v.k; const pe = this.peer(peer); if (!pe || !(k >= 0 && k < this.seats.length)) break;
        const from = this.seats.findIndex(s => s.type === 'human' && s.peer === peer); if (from === k) break;
        const target = this.seats[k], name = clean(pe.p?.n, 16) || 'Người chơi';
        if (from >= 0) { this.seats[from] = target.type === 'human' ? target : { type: 'bot', peer: null, name: BOT_NAMES[from] }; this.applySeat(from); }
        else if (target.type === 'human' && target.peer) { this.kicked.add(target.peer); this.forced.delete(target.peer); }
        this.seats[k] = { type: 'human', peer, name }; this.kicked.delete(peer); this.forced.set(peer, pe.p?.wv || 0);
        this.applySeat(k); this.room.feed(`🎙️ Host xếp ${name} vào ghế ${k + 1}`);
        break;
      }
    }
  }
  tickOnce(dt) {
    let g = this.g;
    this.dims();
    this.seatMaintenance(); g = this.g;
    const inputs = g.players.map(() => null);
    for (let i = 0; i < g.players.length; i++) {
      const p = g.players[i]; if (!p) continue;
      const seat = this.seats[i]; if (!seat) continue;
      if (p.bot || seat.type !== 'human') { inputs[i] = SIM.botThink(g, p); continue; }
      const src = this.peer(seat.peer)?.p?.inp || { dx: 0, dy: 0, b: 0, nd: 0 };
      const key = i + ':' + seat.peer, li = this.lastIn[key];
      const bomb = li ? src.b !== li.b : false, needle = li ? src.nd !== li.nd : false;
      this.lastIn[key] = { b: src.b, nd: src.nd };
      inputs[i] = { dx: Math.sign(src.dx | 0), dy: Math.sign(src.dy | 0), bomb, needle, cell: -1 };
    }
    if (this.paused && g.phase !== 'lobby') { /* frozen */ }
    else if (g.phase === 'pick') { g.t -= dt; if (g.t <= 0) this.rebuildPick(SIM.COUNT_TIME, 'count'); }
    else SIM.step(g, dt, inputs);
    g = this.g;
    this.evId = g.evId; g.wins.forEach((v, i) => { this.wins[i] = v; }); g.score.forEach((v, i) => { this.score[i] = v; });
    if (g.phase === 'end' && g.t <= 0) {
      { this.seed = (Math.random() * 1e9) | 0; this.curMap = this.pickMap(); if (this.seats.length > SIM.maxSeats(this.curMap)) this.fitSeats(); this.rebuildLobby(); }
    }
  }
  dims() { const d = SIM.SIZES[this.g.__size] || SIM.SIZES.normal; if (SIM.W !== d[0] || SIM.H !== d[1]) SIM.setDims(this.g.__size); } // another room in this process may have changed the size
  snapshot() {
    this.tick++; this.dims();
    const g = this.g, snap = SIM.encode(g);
    const chOf = peer => { const v = this.peer(peer)?.p?.ch; return Number.isInteger(v) && v >= -1 && v < 32 ? v : -1; };
    snap.s = this.seats.map((s, i) => s.type === 'empty' ? 0 : [s.type === 'bot' ? 1 : 2, s.name, s.peer || '', g.players[i]?.trait || '', s.type === 'human' ? chOf(s.peer) : -1]);
    snap.rk = this.rk; snap.auto = this.auto ? 1 : 0; snap.pz = this.paused ? 1 : 0; snap.k = this.tick;
    snap.cfg = { mode: this.mode, map: this.mapSel, size: this.size, npc: this.npcN > 0 ? 1 : 0, npcN: this.npcN, auto: this.auto ? 1 : 0, autoCm: this.autoCm ? 1 : 0, autoSeat: this.autoSeat ? 1 : 0 };
    for (const e of snap.e || []) if (e.i > this.seenEv) { this.seenEv = e.i; if (this.autoCm) this.autoComment(e, snap); }
    if (this.cmQueue.length && Date.now() - this.cmLast > 2600) this.comment(this.cmQueue.shift());
    return snap;
  }
  seatName(S, s) { if (s === -6) return 'Khí độc'; if (s === -2) return 'Ông Mây Giông'; if (s === -4) return 'Mây Khổng Lồ'; const st = S?.s?.[s]; return st ? (st[1] || 'Ghế ' + (s + 1)) : 'Ghế ' + (s + 1); }
  autoComment(e, S) {
    const f = AUTO[e.k]; let line = null;
    if (e.k === 'item' && e.b === 'p') line = `${this.seatName(S, e.a)} nhặt được Naruko! Bom, tốc độ, tia nổ đều tối đa trong 10 giây!`;
    else if (e.k === 'npcItem') line = 'Ông Mây Giông vừa ném xuống Naruko, ai sẽ nhanh tay hơn?';
    else if (e.k === 'win') line = S.md === 'team' ? `${TEAM_NAME[e.a]} giành chiến thắng chung cuộc!` : `${this.seatName(S, e.a)} là người chiến thắng!`;
    else if (e.k === 'draw') line = 'Hoà rồi! Không ai trụ lại được.';
    else if (f) { const arr = f(this.seatName(S, e.a), this.seatName(S, e.b), e.a === e.b); line = arr[(Math.random() * arr.length) | 0]; }
    if (!line) return;
    if (e.k === 'win' || e.k === 'draw' || e.k === 'start') this.cmQueue = [line]; else if (this.cmQueue.length < 2) this.cmQueue.push(line);
  }
  comment(text) {
    text = clean(text, 200); if (!text) return;
    this.cmLast = Date.now(); this.cmId++;
    this.room.srvSet({ cm: { i: this.cmId + ':' + this.room.born, t: text } });
  }
}

export class BoomRoom {
  constructor(state, env) {
    this.state = state; this.conns = new Map(); this.born = Date.now();
    this.srv = { n: 'Máy chủ', role: 'host', hs: 1, srv: 1 };
    this.host = null; this.timer = 0; this.mapSent = null; this.mapTick = 0;
  }
  peers() { const out = []; for (const [id, c] of this.conns) out.push({ id, p: c.p, at: c.at }); return out; }
  send(c, m) { try { c.ws.send(typeof m === 'string' ? m : JSON.stringify(m)); } catch (e) { /* closed */ } }
  bcast(m, except) { const raw = JSON.stringify(m); for (const [id, c] of this.conns) if (id !== except) this.send(c, raw); }
  srvSet(patch) { Object.assign(this.srv, patch); this.bcast({ t: 'p', id: 'srv', p: this.srv }); }
  feed(text) { this.bcast({ t: 'e', id: 'srv', k: 'feed', d: text }); }
  pickAdmin() {
    let best = null;
    for (const [id, c] of this.conns) {
      // claimers first (smallest claim wins), then people with no claim, last those who gave host up ('no')
      const rank = typeof c.p.adm === 'number' ? 0 : c.p.adm === 'no' ? 2 : 1, claim = rank === 0 ? c.p.adm : 0;
      if (!best || rank < best.rank || (rank === best.rank && (claim < best.claim || (claim === best.claim && c.joined < best.joined)))) best = { id, rank, claim, joined: c.joined };
    }
    const ad = best ? best.id : '';
    if (ad !== this.srv.ad) this.srvSet({ ad });
  }
  async fetch(req) {
    if (req.headers.get('Upgrade') !== 'websocket') return new Response('Boom room server', { status: 200 });
    const pair = new WebSocketPair(), ws = pair[1];
    ws.accept();
    const id = 'u' + crypto.randomUUID().replace(/-/g, '').slice(0, 10);
    const c = { ws, p: {}, at: Date.now(), joined: Date.now() };
    this.conns.set(id, c);
    if (!this.host) this.host = new RoomHost(this);
    this.send(c, { t: 'hi', id, peers: [['srv', this.srv], ...[...this.conns].filter(([k]) => k !== id).map(([k, v]) => [k, v.p])] });
    this.bcast({ t: 'p', id, p: c.p }, id);
    c.full = true; this.pickAdmin(); this.startLoop();
    ws.addEventListener('message', ev => {
      let m; try { m = JSON.parse(ev.data); } catch (e) { return; }
      if (!m || typeof m !== 'object') return;
      c.at = Date.now();
      if (m.t === 'p' && m.p && typeof m.p === 'object') {
        const n = { ...c.p }; for (const k in m.p) { if (m.p[k] === null) delete n[k]; else n[k] = m.p[k]; }
        c.p = n;
        const keys = Object.keys(m.p);
        if (!(keys.length === 1 && keys[0] === 'inp')) this.bcast({ t: 'p', id, p: n }, id); // inputs only matter to the server
        if ('adm' in m.p) this.pickAdmin();
      } else if (m.t === 'e' && typeof m.k === 'string') {
        if (m.k === 'adm') { if (this.srv.ad === id && m.d && typeof m.d === 'object') try { this.host.command(m.d, id); } catch (e) { /* ignore bad command */ } }
        else this.bcast({ t: 'e', id, k: m.k, d: m.d }, id);
      } else if (m.t === 'ping') this.send(c, { t: 'pong', c: m.c });
    });
    const bye = () => { if (this.conns.get(id) !== c) return; this.conns.delete(id); this.bcast({ t: 'bye', id }); this.pickAdmin(); if (!this.conns.size) this.stopLoop(); };
    ws.addEventListener('close', bye); ws.addEventListener('error', bye);
    return new Response(null, { status: 101, webSocket: pair[0] });
  }
  startLoop() {
    if (this.timer) return;
    let last = Date.now();
    this.timer = setInterval(() => {
      const now = Date.now(); let dt = Math.min(1, (now - last) / 1000); last = now;
      try {
        while (dt > 0) { const d = Math.min(dt, 0.05); dt -= d; this.host.tickOnce(d); }
        const snap = this.host.snapshot();
        const full = JSON.stringify({ t: 's', d: snap });
        let delta = full;
        if (snap.m === this.mapSent && this.host.tick - this.mapTick < 60) { const d = { ...snap }; delete d.m; delta = JSON.stringify({ t: 's', d }); }
        else { this.mapSent = snap.m; this.mapTick = this.host.tick; }
        for (const c of this.conns.values()) { this.send(c, c.full ? full : delta); c.full = false; }
        for (const [id, c] of this.conns) if (Date.now() - c.at > 20000) { try { c.ws.close(1000, 'idle'); } catch (e) { /* ignore */ } this.conns.delete(id); this.bcast({ t: 'bye', id }); this.pickAdmin(); }
      } catch (e) { console.log('tick error', e && e.stack || e); }
    }, TICK_MS);
  }
  stopLoop() { clearInterval(this.timer); this.timer = 0; }
}

export default {
  async fetch(req, env) {
    const url = new URL(req.url);
    const m = url.pathname.match(/^\/ws\/([a-z0-9_-]{1,40})$/i);
    if (!m) return new Response('Boom 2.5D server OK', { headers: { 'Access-Control-Allow-Origin': '*' } });
    const id = env.ROOMS.idFromName(m[1].toLowerCase());
    return env.ROOMS.get(id, { locationHint: 'apac' }).fetch(req);
  },
};
