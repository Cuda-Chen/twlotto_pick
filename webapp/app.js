/* twlottopick — Reactive Vanilla JS UI Controller
 * Connects webapp/engine.js to the 4 workspace tabs, inline SVG visualizers,
 * paginated bet table, live draw simulator, exports, and optional /api/verify.
 */
(function () {
  'use strict';

  const E = window.TWLottoEngine;
  const PAGE_SIZE = 100;

  const state = {
    gameKey: '39_2',
    classId: null,
    index: null,
    seed: null,
    shuffled: false,
    solution: null,
    showGroups: true,
    activeTab: 'studio',
    selectedPlane: 0,
    filterBalls: new Set(),
    searchQuery: '',
    page: 1,
    drawBalls: new Set(),
    lastEval: null,
    theme: 'light'
  };

  function $(id) { return document.getElementById(id); }

  function pad2(n) { return E.pad2(n); }
  function fmtInt(n) { return Number(n).toLocaleString('en-US'); }
  function fmtNTD(n) { return 'NT$' + Math.round(n).toLocaleString('en-US'); }
  function fmtBigStr(s) {
    return String(s).replace(/\B(?=(\d{3})+(?!\d))/g, ',');
  }

  function escapeHtml(s) {
    return String(s).replace(/[&<>"']/g, function (c) {
      return { '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&#39;' }[c];
    });
  }

  function getCatalog() { return E.CATALOG[state.gameKey]; }

  function initTheme() {
    let saved = 'light';
    try { saved = localStorage.getItem('twlottopick-theme') || 'light'; } catch (_) {}
    setTheme(saved);
  }

  function setTheme(theme) {
    state.theme = theme === 'dark' ? 'dark' : 'light';
    document.documentElement.setAttribute('data-theme', state.theme);
    const btn = $('btn-theme-toggle');
    if (btn) {
      btn.setAttribute('aria-pressed', state.theme === 'dark' ? 'true' : 'false');
      btn.textContent = state.theme === 'dark' ? 'Archival Paper' : 'Dark Ink';
    }
    try { localStorage.setItem('twlottopick-theme', state.theme); } catch (_) {}
  }

  function selectGame(gameKey) {
    if (!E.CATALOG[gameKey]) return;
    state.gameKey = gameKey;
    const cat = getCatalog();
    document.documentElement.setAttribute('data-game', String(cat.game));
    state.classId = cat.classes[0].class_id;
    state.index = null;
    state.shuffled = false;
    state.seed = null;
    state.filterBalls.clear();
    state.searchQuery = '';
    state.page = 1;
    state.selectedPlane = 0;
    state.drawBalls = new Set(cat.verification.sample_min_win_draw || []);
    $('input-bet-search').value = '';
    $('input-index').value = '0';

    // Update active game button
    document.querySelectorAll('.game-btn').forEach(function (btn) {
      btn.setAttribute('aria-selected', btn.dataset.key === gameKey ? 'true' : 'false');
    });

    populateClassSelect();
    rebuildSolution({ mode: 'canonical' });
    renderAllPickers();
    renderSim();
    renderBenchmarks();
  }

  function populateClassSelect() {
    const cat = getCatalog();
    const sel = $('select-class');
    sel.innerHTML = '';
    cat.classes.forEach(function (cls) {
      const opt = document.createElement('option');
      opt.value = cls.class_id;
      opt.textContent = cls.label;
      if (cls.class_id === state.classId) opt.selected = true;
      sel.appendChild(opt);
    });
  }

  function rebuildSolution(opts) {
    const cat = getCatalog();
    const t0 = performance.now();
    const genOpts = {};
    if (opts && opts.mode === 'index') {
      genOpts.index = opts.index;
      state.index = String(opts.index);
      state.shuffled = false;
    } else if (opts && opts.mode === 'shuffle') {
      genOpts.shuffle = true;
      genOpts.seed = opts.seed;
      state.shuffled = true;
      state.seed = opts.seed;
      state.index = null;
    } else {
      state.index = null;
      state.shuffled = false;
      state.seed = null;
    }

    try {
      state.solution = E.generateSolution(cat.game, cat.pick, state.classId, genOpts);
    } catch (err) {
      setStudioStatus('Error: ' + err.message, true);
      return;
    }
    const elapsed = (performance.now() - t0).toFixed(1);

    const statusMsg = state.index !== null
      ? 'Unranked exact index #' + fmtBigStr(state.index) + ' in ' + elapsed + ' ms (' + fmtInt(state.solution.bets.length) + ' bets).'
      : state.shuffled
        ? 'Relabelled solution (seed: ' + (state.seed || 'random') + ') in ' + elapsed + ' ms (' + fmtInt(state.solution.bets.length) + ' bets).'
        : 'Canonical order loaded in ' + elapsed + ' ms (' + fmtInt(state.solution.bets.length) + ' bets).';
    setStudioStatus(statusMsg, false);

    // Keep draw balls valid if pick count stayed same; if game changed already set
    state.page = 1;
    renderKPIs();
    renderStudioMeta();
    renderVisualizer();
    renderSlips();
    renderBetsTable();
    renderSim();
  }

  function setStudioStatus(msg, isError) {
    const el = $('studio-status');
    el.textContent = msg;
    el.className = 'alert-inline' + (isError ? ' alert-error' : ' alert-ok');
  }

  function renderKPIs() {
    const cat = getCatalog();
    const numBets = state.solution ? state.solution.bets.length : cat.bets;
    const econ = E.computeEconomics(cat.game, cat.pick, numBets, cat.verification.hits_histogram);
    $('kpi-problem').textContent = 'T(' + cat.game + ',' + cat.draw_size + ',' + cat.pick + ')';
    $('kpi-name').textContent = cat.name;
    $('kpi-bets').textContent = fmtInt(numBets);
    $('kpi-cost').textContent = fmtNTD(numBets * 25) + ' (NT$25/bet)';
    $('kpi-lb').textContent = fmtInt(cat.lb) + (cat.cond_lb && cat.cond_lb !== cat.lb ? ' / ' + fmtInt(cat.cond_lb) : '');
    $('kpi-status-text').textContent = cat.status === 'PROVEN_EXACT'
      ? 'Proven Exact (Turán)'
      : cat.cond_lb ? 'OPEN (Cond. LB ' + fmtInt(cat.cond_lb) + ')' : 'OPEN (Best Known UB)';
    $('kpi-draws').textContent = fmtInt(cat.total_draws);
    $('kpi-uncovered').textContent = '0 uncovered · min hit = ' + cat.verification.min_hits;
    $('kpi-rtp').textContent = (econ.rtp_net_cash * 100).toFixed(2) + '%';
    if (cat.pick === 2 || !state.solution.class_info.is_comparison) {
      $('kpi-be').textContent = 'BE ≥ ' + econ.break_even_hits_cash + ' hits (' + (econ.break_even_prob_cash * 100).toFixed(2) + '%)';
    } else {
      $('kpi-be').textContent = 'BE ≥ ' + econ.break_even_hits_cash + ' hits (comparison)';
    }
  }

  function renderStudioMeta() {
    const cat = getCatalog();
    const cls = state.solution.class_info;
    $('class-note').textContent = (cls.family ? cls.family + ' — ' : '') + (cls.note || '');
    $('formula-box').textContent = cat.formula;
    if (cat.pick === 2) {
      const maxIdx = (cat.game === 39 ? E.TOTAL_39_PICK_2 : E.TOTAL_49_PICK_2) - 1n;
      $('index-range-label').textContent = '#0 .. #' + fmtBigStr(maxIdx.toString());
    } else {
      const f = E.factorial(cat.game) - 1n;
      const fs = f.toString();
      $('index-range-label').textContent = 'Lehmer perm #0 .. ' + cat.game + '!−1 (' + fs.length + ' digits)';
    }
  }

  function renderSlips() {
    const cat = getCatalog();
    const show = cat.pick === 2 && state.solution && state.solution.groups;
    $('studio-slips-panel').hidden = !show;
    $('bets-slips-panel').hidden = !show;
    if (!show) return;

    const html = state.solution.groups.map(function (blk, idx) {
      const c = (blk.length * (blk.length - 1)) / 2;
      const gcls = 'ball-g' + (idx % 5);
      const balls = blk.map(function (b) {
        return '<span class="ball ball-sm ' + gcls + '">' + pad2(b) + '</span>';
      }).join('');
      return '<div class="slip-card">' +
        '<div class="slip-head"><strong>Slip ' + (idx + 1) + ' (' + blk.length + ' balls)</strong>' +
        '<span class="input-mono">' + c + ' bets · ' + fmtNTD(c * 25) + '</span></div>' +
        '<div class="slip-balls">' + balls + '</div></div>';
    }).join('');
    $('studio-slips-grid').innerHTML = html;
    $('bets-slips-grid').innerHTML = html;
  }

  // ---------------------------------------------------------------------------
  // Interactive Inline SVG Structure Visualizers
  // ---------------------------------------------------------------------------
  function groupPalette(idx) {
    const light = ['#c9492f', '#1a669c', '#2b8a5e', '#c9860e', '#7b5b43'];
    const dark = ['#e8745c', '#58a6dc', '#52ba86', '#e8aa38', '#b8947a'];
    return (state.theme === 'dark' ? dark : light)[idx % 5];
  }

  function renderVisualizer() {
    const cat = getCatalog();
    const stage = $('viz-stage');
    const ctrls = $('viz-controls');
    const cap = $('viz-caption');
    ctrls.innerHTML = '';

    if (!state.showGroups) {
      $('viz-title').textContent = 'Group Structure Hidden';
      $('viz-subtitle').textContent = 'Toggle "顯示號碼分群" to inspect the partition, grid, ring, Hadamard matrix, or AG(3,2) cube.';
      $('viz-badge').textContent = 'HIDDEN';
      stage.innerHTML = '<div class="meta-note" style="padding:2rem;">Structure visualization is hidden. Enable <strong>顯示號碼分群</strong> to show the diagram.</div>';
      cap.textContent = '';
      return;
    }

    if (cat.pick === 2) {
      $('viz-title').textContent = 'Turán Clique Partition (' + state.solution.groups.map(function (g) { return g.length; }).join(', ') + ')';
      $('viz-subtitle').textContent = 'Every draw of ' + cat.draw_size + ' balls hits at least 2 balls in the same clique by pigeonhole principle.';
      $('viz-badge').textContent = 'TURÁN';
      stage.innerHTML = svgPick2(state.solution.groups);
      cap.textContent = 'Each column is a complete K_m slip; zero edges exist between distinct columns.';
    } else if (cat.game === 39 && cat.pick === 3) {
      const cls = state.solution.class_info;
      if (cls.class_id === '39_p3_cmp_2clique') {
        $('viz-title').textContent = 'Comparison: 2-Clique Partition (20, 19)';
        $('viz-subtitle').textContent = 'Simple pigeonhole cover using C(20,3) + C(19,3) = 2,109 bets.';
        $('viz-badge').textContent = 'BASELINE';
        stage.innerHTML = svgPick2(state.solution.groups);
        cap.textContent = '9 more bets than the 3×3 C5-free grid optimum (2,100).';
      } else {
        $('viz-title').textContent = '3×3 Rook’s Grid (Induced-C₅-Free)';
        $('viz-subtitle').textContent = cls.complement ? 'Complement graph Ḡ — degree sequence (20, 19³⁸).' : 'Cells in same row/col are completely joined; diagonal cells have no edges.';
        $('viz-badge').textContent = cls.is_comparison ? '2,101' : 'M(39)=2,100';
        stage.innerHTML = svg39Pick3Grid(cls.ns || [[3, 4, 4], [5, 4, 3], [5, 5, 6]], cls.ds || [[1, 3, 3], [4, 2, 0], [0, 0, 2]], state.solution.groups, cls.complement);
        cap.textContent = 'Cell (0,0) uses Lemma 9 almost-regular (3,1) = K₂ + K₁; all other cells are exact regular C₅-free graphs.';
      }
    } else if (cat.game === 49 && cat.pick === 3) {
      const cls = state.solution.class_info;
      if (cls.fam === 'C') {
        $('viz-title').textContent = 'Sidorenko Z₅ Cyclic 5-Ring (' + cls.sizes.join(', ') + ')';
        $('viz-subtitle').textContent = 'Triples inside each Vᵢ plus 1 ball in Vᵢ & 2 balls in Vᵢ₊₁ (mod 5).';
        $('viz-badge').textContent = 'FAMILY C';
        stage.innerHTML = svgZ5Ring(cls.sizes, state.solution.groups);
        cap.textContent = 'Total = Σ C(sᵢ,3) + Σ sᵢ·C(sᵢ₊₁,2) = 2,679 bets.';
      } else if (cls.fam === 'A' || cls.fam === 'B') {
        const isA = cls.fam === 'A';
        $('viz-title').textContent = isA ? 'Kostochka (30,4,3) ⊔ K₁₉' : 'FdF (29,4,3) ⊔ K₂₀';
        $('viz-subtitle').textContent = 'Directed 3-cycle with nested onion orientation + disjoint complete clique.';
        $('viz-badge').textContent = 'FAMILY ' + cls.fam;
        stage.innerHTML = svgKostochka(cls.parts, isA ? 1710 : 1539, isA ? 969 : 1140);
        cap.textContent = 'Disjoint union yields ' + (isA ? '1,710 + 969' : '1,539 + 1,140') + ' = 2,679 bets.';
      } else {
        $('viz-title').textContent = 'Comparison: 2-Clique Partition (25, 24)';
        $('viz-subtitle').textContent = 'Naive pigeonhole cover C(25,3) + C(24,3) = 4,324 bets.';
        $('viz-badge').textContent = 'BASELINE';
        stage.innerHTML = svgPick2(state.solution.groups);
        cap.textContent = 'Families A/B/C cut 1,645 bets (−38.0%) relative to this 2-clique baseline.';
      }
    } else if (cat.game === 39 && cat.pick === 4) {
      $('viz-title').textContent = '19×20 Binary Parity Matrix — ' + state.solution.hall_class.replace(/_/g, ' ');
      $('viz-subtitle').textContent = 'Rows = X (19 balls), Columns = Y (20 balls). Dark = 1 (−1), Cream = 0 (+1).';
      $('viz-badge').textContent = 'H₂₀';
      stage.innerHTML = svgHadamardMatrix(state.solution.matrix, state.solution.groups[0], state.solution.groups[1]);
      cap.textContent = 'Any 3×2 or 2×3 submatrix contains an even 2×2 block (XOR pigeonhole), covering all (3,2) and (2,3) draws.';
    } else if (cat.game === 49 && cat.pick === 4) {
      const cls = state.solution.class_info;
      if (cls.mode === 'fano') {
        $('viz-title').textContent = 'Fano H₇ Complement Expansion (7⁷)';
        $('viz-subtitle').textContent = '7 vertices of weight 7 — 31,262 bets (465 above AG(3,2)).';
        $('viz-badge').textContent = '31,262';
        stage.innerHTML = svgFano7();
        cap.textContent = 'Each of the 7 four-edges is the complement of a Fano line.';
      } else {
        const ws = state.solution.weights || [6, 5, 6, 6, 6, 6, 7, 7];
        const planes = state.solution.planes || E.AG32.planes;
        $('viz-title').textContent = 'AG(3,2) = F₂³ Cube & 14 Affine Planes';
        $('viz-subtitle').textContent = 'Weights [' + ws.join(',') + '] — click any plane below to highlight its 4 vertices.';
        $('viz-badge').textContent = fmtInt(state.solution.bets.length);
        stage.innerHTML = svgAG32Cube(ws, planes[state.selectedPlane] || planes[0]);
        const pHtml = planes.map(function (pl, i) {
          return '<button type="button" class="plane-btn" data-plane="' + i + '" aria-pressed="' + (i === state.selectedPlane ? 'true' : 'false') + '">P' + (i + 1) + '</button>';
        }).join('');
        ctrls.innerHTML = pHtml;
        ctrls.querySelectorAll('.plane-btn').forEach(function (b) {
          b.addEventListener('click', function () {
            state.selectedPlane = parseInt(b.dataset.plane, 10);
            renderVisualizer();
          });
        });
        const selPl = planes[state.selectedPlane] || planes[0];
        const pWeight = selPl.reduce(function (acc, idx) { return acc + ws[idx]; }, 0);
        cap.textContent = 'Plane P' + (state.selectedPlane + 1) + ' = {' + selPl.join(', ') + '} · weight sum = ' + pWeight + ' · E₁₁₁₁ contributes ' + selPl.reduce(function (acc, idx) { return acc * ws[idx]; }, 1) + ' bets.';
      }
    }
  }

  function svgPick2(groups) {
    const colW = Math.min(115, 480 / Math.max(groups.length, 1));
    const W = Math.max(360, groups.length * colW + 40);
    const maxLen = Math.max.apply(null, groups.map(function (g) { return g.length; }));
    const H = Math.min(340, Math.max(220, 66 + maxLen * 24));
    const stepY = (H - 70) / Math.max(maxLen, 1);
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Clique partition diagram">';
    groups.forEach(function (g, gi) {
      const cx = 20 + gi * colW + colW / 2;
      const color = groupPalette(gi);
      out += '<rect x="' + (cx - colW * 0.42) + '" y="14" width="' + (colW * 0.84) + '" height="' + (H - 26) + '" rx="6" fill="none" stroke="' + color + '" stroke-dasharray="4 3" opacity="0.65"/>';
      out += '<text x="' + cx + '" y="33" text-anchor="middle" font-size="11" font-weight="700" fill="' + color + '">K' + g.length + ' (' + ((g.length * (g.length - 1)) / 2) + ')</text>';
      if (g.length <= 12) {
        g.forEach(function (b, bi) {
          const cy = 54 + bi * stepY;
          out += '<circle cx="' + cx + '" cy="' + cy + '" r="' + Math.min(10, stepY * 0.42) + '" fill="' + color + '" opacity="0.16" stroke="' + color + '"/>';
          out += '<text x="' + cx + '" y="' + (cy + 3.5) + '" text-anchor="middle" font-size="9.5" font-family="monospace" font-weight="700" fill="currentColor">' + pad2(b) + '</text>';
        });
      } else {
        out += '<text x="' + cx + '" y="' + (H / 2) + '" text-anchor="middle" font-size="11" font-family="monospace" fill="currentColor">' + pad2(g[0]) + '..' + pad2(g[g.length - 1]) + '</text>';
        out += '<text x="' + cx + '" y="' + (H / 2 + 18) + '" text-anchor="middle" font-size="10" fill="' + color + '">(' + g.length + ' balls)</text>';
      }
    });
    out += '</svg>';
    return out;
  }

  function svg39Pick3Grid(ns, ds, groups, isComp) {
    const W = 440, H = 290;
    const cellW = 108, cellH = 74, gap = 16;
    const ox = 42, oy = 32;
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="3x3 Rook grid diagram">';
    // Row and column join lines
    for (let r = 0; r < 3; r++) {
      const y = oy + r * (cellH + gap) + cellH / 2;
      out += '<line x1="' + (ox + 10) + '" y1="' + y + '" x2="' + (ox + 3 * cellW + 2 * gap - 10) + '" y2="' + y + '" stroke="currentColor" opacity="0.18" stroke-width="6"/>';
    }
    for (let c = 0; c < 3; c++) {
      const x = ox + c * (cellW + gap) + cellW / 2;
      out += '<line x1="' + x + '" y1="' + (oy + 10) + '" x2="' + x + '" y2="' + (oy + 3 * cellH + 2 * gap - 10) + '" stroke="currentColor" opacity="0.18" stroke-width="6"/>';
    }
    let idx = 0;
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const x = ox + c * (cellW + gap);
        const y = oy + r * (cellH + gap);
        const color = (r === 0 && c === 0) ? '#c9860e' : groupPalette(r);
        const n = ns[r][c], d = ds[r][c];
        const g = groups[idx] || [];
        const label = g.length <= 6 ? g.map(pad2).join(' ') : (pad2(g[0]) + '..' + pad2(g[g.length - 1]));
        out += '<rect x="' + x + '" y="' + y + '" width="' + cellW + '" height="' + cellH + '" rx="6" fill="var(--surface)" stroke="' + color + '" stroke-width="1.6"/>';
        out += '<text x="' + (x + cellW / 2) + '" y="' + (y + 22) + '" text-anchor="middle" font-size="11.5" font-weight="700" fill="' + color + '">(' + n + ', ' + d + ')' + ((r === 0 && c === 0) ? ' *' : '') + '</text>';
        out += '<text x="' + (x + cellW / 2) + '" y="' + (y + 40) + '" text-anchor="middle" font-size="9" font-family="monospace" fill="currentColor">' + label + '</text>';
        out += '<text x="' + (x + cellW / 2) + '" y="' + (y + 57) + '" text-anchor="middle" font-size="9" fill="var(--ink-secondary)">' + n + ' balls · deg ' + d + '</text>';
        idx++;
      }
    }
    out += '<text x="' + (W / 2) + '" y="' + (H - 8) + '" text-anchor="middle" font-size="10" fill="var(--ink-secondary)">' + (isComp ? 'Complement Ḡ: ' : '') + 'All pairs in same row/col joined · * almost-regular cell</text>';
    out += '</svg>';
    return out;
  }

  function svgZ5Ring(sizes, groups) {
    const W = 400, H = 300, cx = 200, cy = 152, R = 104;
    const pts = [];
    for (let i = 0; i < 5; i++) {
      const ang = -Math.PI / 2 + (i * 2 * Math.PI) / 5;
      pts.push([cx + R * Math.cos(ang), cy + R * Math.sin(ang)]);
    }
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Z5 cyclic 5-ring diagram">';
    out += '<defs><marker id="z5arrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#1a669c"/></marker></defs>';
    for (let i = 0; i < 5; i++) {
      const p1 = pts[i], p2 = pts[(i + 1) % 5];
      const dx = p2[0] - p1[0], dy = p2[1] - p1[1];
      const len = Math.hypot(dx, dy);
      const sx = p1[0] + (dx / len) * 36, sy = p1[1] + (dy / len) * 36;
      const ex = p2[0] - (dx / len) * 38, ey = p2[1] - (dy / len) * 38;
      out += '<line x1="' + sx + '" y1="' + sy + '" x2="' + ex + '" y2="' + ey + '" stroke="#1a669c" stroke-width="2" marker-end="url(#z5arrow)"/>';
      const mx = (sx + ex) / 2 + (-dy / len) * 14, my = (sy + ey) / 2 + (dx / len) * 14;
      const cnt = sizes[i] * ((sizes[(i + 1) % 5] * (sizes[(i + 1) % 5] - 1)) / 2);
      out += '<text x="' + mx + '" y="' + my + '" text-anchor="middle" font-size="9" font-family="monospace" fill="var(--ink-secondary)">' + cnt + '</text>';
    }
    for (let i = 0; i < 5; i++) {
      const p = pts[i], c = groupPalette(i);
      const g = groups[i] || [];
      out += '<circle cx="' + p[0] + '" cy="' + p[1] + '" r="31" fill="var(--surface)" stroke="' + c + '" stroke-width="2.2"/>';
      out += '<text x="' + p[0] + '" y="' + (p[1] - 5) + '" text-anchor="middle" font-size="11.5" font-weight="700" fill="' + c + '">V' + i + ' (' + sizes[i] + ')</text>';
      out += '<text x="' + p[0] + '" y="' + (p[1] + 10) + '" text-anchor="middle" font-size="8.5" font-family="monospace" fill="currentColor">' + (g.length ? pad2(g[0]) + '..' + pad2(g[g.length - 1]) : '') + '</text>';
    }
    out += '<text x="' + cx + '" y="' + (cy + 3) + '" text-anchor="middle" font-size="10.5" font-weight="700" fill="var(--ink-secondary)">1+2 arcs</text>';
    out += '</svg>';
    return out;
  }

  function svgKostochka(parts, tCount, kCount) {
    const W = 420, H = 270;
    const p0 = [110, 62], p1 = [190, 196], p2 = [36, 196];
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Kostochka or FdF union clique diagram">';
    out += '<defs><marker id="karrow" viewBox="0 0 10 10" refX="8" refY="5" markerWidth="6" markerHeight="6" orient="auto-start-reverse"><path d="M 0 1 L 10 5 L 0 9 z" fill="#1a669c"/></marker></defs>';
    const tri = [p0, p1, p2];
    for (let i = 0; i < 3; i++) {
      const a = tri[i], b = tri[(i + 1) % 3];
      const dx = b[0] - a[0], dy = b[1] - a[1], len = Math.hypot(dx, dy);
      out += '<line x1="' + (a[0] + dx / len * 32) + '" y1="' + (a[1] + dy / len * 32) + '" x2="' + (b[0] - dx / len * 34) + '" y2="' + (b[1] - dy / len * 34) + '" stroke="#1a669c" stroke-width="2" marker-end="url(#karrow)"/>';
    }
    tri.forEach(function (p, i) {
      out += '<circle cx="' + p[0] + '" cy="' + p[1] + '" r="28" fill="var(--surface)" stroke="' + groupPalette(i) + '" stroke-width="2"/>';
      out += '<text x="' + p[0] + '" y="' + (p[1] + 4) + '" text-anchor="middle" font-size="11" font-weight="700" fill="' + groupPalette(i) + '">V' + i + ' (' + parts[i] + ')</text>';
    });
    out += '<text x="112" y="252" text-anchor="middle" font-size="10.5" font-family="monospace" fill="var(--ink-secondary)">T(' + (parts[0] + parts[1] + parts[2]) + ',4,3) = ' + fmtInt(tCount) + '</text>';
    out += '<text x="242" y="138" text-anchor="middle" font-size="22" font-family="serif" fill="var(--ink-muted)">⊔</text>';
    out += '<circle cx="332" cy="134" r="56" fill="var(--surface)" stroke="' + groupPalette(3) + '" stroke-width="2.2" stroke-dasharray="5 3"/>';
    out += '<text x="332" y="130" text-anchor="middle" font-size="14" font-weight="700" font-family="serif" fill="' + groupPalette(3) + '">K' + parts[3] + '</text>';
    out += '<text x="332" y="150" text-anchor="middle" font-size="10" font-family="monospace" fill="currentColor">C(' + parts[3] + ',3) = ' + fmtInt(kCount) + '</text>';
    out += '<text x="332" y="252" text-anchor="middle" font-size="10.5" font-family="monospace" fill="var(--ink-secondary)">Disjoint 3-clique</text>';
    out += '</svg>';
    return out;
  }

  function svgHadamardMatrix(matrix, xBalls, yBalls) {
    const rows = matrix.length, cols = matrix[0].length;
    const cs = 14, ox = 30, oy = 26;
    const W = ox + cols * cs + 14;
    const H = oy + rows * cs + 18;
    const oneColor = state.theme === 'dark' ? '#e8745c' : '#213554';
    const zeroColor = state.theme === 'dark' ? '#242c3c' : '#f4eee2';
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="19x20 Hadamard parity matrix heatmap">';
    for (let c = 0; c < cols; c++) {
      if (c % 2 === 0 || c === cols - 1) {
        out += '<text x="' + (ox + c * cs + cs / 2) + '" y="' + (oy - 6) + '" text-anchor="middle" font-size="7.2" font-family="monospace" fill="var(--ink-secondary)">' + pad2(yBalls[c]) + '</text>';
      }
    }
    for (let r = 0; r < rows; r++) {
      out += '<text x="' + (ox - 5) + '" y="' + (oy + r * cs + 10) + '" text-anchor="end" font-size="7.2" font-family="monospace" fill="var(--ink-secondary)">' + pad2(xBalls[r]) + '</text>';
      for (let c = 0; c < cols; c++) {
        const v = matrix[r][c];
        out += '<rect x="' + (ox + c * cs) + '" y="' + (oy + r * cs) + '" width="' + (cs - 1) + '" height="' + (cs - 1) + '" rx="1.5" fill="' + (v ? oneColor : zeroColor) + '"><title>Row ' + pad2(xBalls[r]) + ', Col ' + pad2(yBalls[c]) + ' = ' + v + '</title></rect>';
      }
    }
    out += '</svg>';
    return out;
  }

  function svgAG32Cube(weights, activePlane) {
    const W = 400, H = 290;
    // Isometric projection of 8 vertices of {0,1}^3
    const pos = [
      [115, 225], [245, 225], [115, 115], [245, 115],
      [165, 175], [295, 175], [165, 65], [295, 65]
    ];
    const edges = [
      [0, 1], [0, 2], [1, 3], [2, 3],
      [4, 5], [4, 6], [5, 7], [6, 7],
      [0, 4], [1, 5], [2, 6], [3, 7]
    ];
    const inPlane = new Set(activePlane);
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="AG(3,2) cube with affine plane highlighted">';
    // Highlight plane polygon (order vertices by centroid angle)
    const pPts = activePlane.map(function (i) { return pos[i]; });
    const mx = pPts.reduce(function (a, p) { return a + p[0]; }, 0) / 4;
    const my = pPts.reduce(function (a, p) { return a + p[1]; }, 0) / 4;
    pPts.sort(function (a, b) {
      return Math.atan2(a[1] - my, a[0] - mx) - Math.atan2(b[1] - my, b[0] - mx);
    });
    const poly = pPts.map(function (p) { return p[0] + ',' + p[1]; }).join(' ');
    out += '<polygon points="' + poly + '" fill="#1a669c" fill-opacity="0.18" stroke="#1a669c" stroke-width="1.6" stroke-dasharray="4 2"/>';
    edges.forEach(function (e) {
      out += '<line x1="' + pos[e[0]][0] + '" y1="' + pos[e[0]][1] + '" x2="' + pos[e[1]][0] + '" y2="' + pos[e[1]][1] + '" stroke="currentColor" opacity="0.28" stroke-width="1.4"/>';
    });
    for (let i = 0; i < 8; i++) {
      const p = pos[i];
      const hi = inPlane.has(i);
      const bits = E.AG32.pts[i].join('');
      const col = hi ? '#1a669c' : (weights[i] === 7 ? '#c9492f' : (weights[i] === 5 ? '#c9860e' : '#586274'));
      out += '<circle cx="' + p[0] + '" cy="' + p[1] + '" r="' + (hi ? 21 : 17) + '" fill="var(--surface)" stroke="' + col + '" stroke-width="' + (hi ? 2.8 : 1.8) + '"/>';
      out += '<text x="' + p[0] + '" y="' + (p[1] + 2) + '" text-anchor="middle" font-size="11" font-weight="700" font-family="monospace" fill="' + col + '">w=' + weights[i] + '</text>';
      out += '<text x="' + p[0] + '" y="' + (p[1] + 13) + '" text-anchor="middle" font-size="7.5" font-family="monospace" fill="var(--ink-secondary)">' + bits + '</text>';
    }
    out += '</svg>';
    return out;
  }

  function svgFano7() {
    const W = 380, H = 260, cx = 190, cy = 152, R = 90;
    const pts = [
      [cx, cy - R],
      [cx + R * 0.866, cy + R * 0.5],
      [cx - R * 0.866, cy + R * 0.5],
      [cx + R * 0.433, cy - R * 0.25],
      [cx, cy + R * 0.5],
      [cx - R * 0.433, cy - R * 0.25],
      [cx, cy]
    ];
    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Fano plane H7 diagram">';
    out += '<circle cx="' + cx + '" cy="' + cy + '" r="' + (R * 0.5) + '" fill="none" stroke="currentColor" opacity="0.28" stroke-width="1.5"/>';
    [[0, 1], [1, 2], [2, 0], [0, 4], [1, 5], [2, 3]].forEach(function (e) {
      out += '<line x1="' + pts[e[0]][0] + '" y1="' + pts[e[0]][1] + '" x2="' + pts[e[1]][0] + '" y2="' + pts[e[1]][1] + '" stroke="currentColor" opacity="0.28" stroke-width="1.5"/>';
    });
    pts.forEach(function (p, i) {
      out += '<circle cx="' + p[0] + '" cy="' + p[1] + '" r="15" fill="var(--surface)" stroke="#1a669c" stroke-width="1.8"/>';
      out += '<text x="' + p[0] + '" y="' + (p[1] + 4) + '" text-anchor="middle" font-size="10" font-family="monospace" font-weight="700" fill="#1a669c">7</text>';
    });
    out += '</svg>';
    return out;
  }

  // ---------------------------------------------------------------------------
  // Paginated Bet Table & Filtering
  // ---------------------------------------------------------------------------
  function renderAllPickers() {
    const cat = getCatalog();
    // Filter ball picker
    const fp = $('filter-ball-picker');
    fp.innerHTML = '';
    for (let b = 1; b <= cat.game; b++) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'ball-pick-btn';
      btn.textContent = pad2(b);
      btn.dataset.ball = String(b);
      btn.setAttribute('aria-pressed', state.filterBalls.has(b) ? 'true' : 'false');
      btn.addEventListener('click', function () {
        if (state.filterBalls.has(b)) state.filterBalls.delete(b);
        else state.filterBalls.add(b);
        btn.setAttribute('aria-pressed', state.filterBalls.has(b) ? 'true' : 'false');
        state.page = 1;
        renderBetsTable();
      });
      fp.appendChild(btn);
    }

    // Draw simulator ball picker
    const sp = $('sim-ball-picker');
    sp.innerHTML = '';
    for (let b = 1; b <= cat.game; b++) {
      const btn = document.createElement('button');
      btn.type = 'button';
      btn.className = 'ball-pick-btn' + (state.drawBalls.has(b) ? ' draw-selected' : '');
      btn.textContent = pad2(b);
      btn.dataset.ball = String(b);
      btn.setAttribute('aria-pressed', state.drawBalls.has(b) ? 'true' : 'false');
      btn.addEventListener('click', function () {
        if (state.drawBalls.has(b)) {
          state.drawBalls.delete(b);
        } else if (state.drawBalls.size < cat.draw_size) {
          state.drawBalls.add(b);
        }
        renderSimBallStyles();
        renderSim();
      });
      sp.appendChild(btn);
    }
  }

  function renderSimBallStyles() {
    document.querySelectorAll('#sim-ball-picker .ball-pick-btn').forEach(function (btn) {
      const b = parseInt(btn.dataset.ball, 10);
      const on = state.drawBalls.has(b);
      btn.classList.toggle('draw-selected', on);
      btn.setAttribute('aria-pressed', on ? 'true' : 'false');
    });
  }

  function getFilteredBets() {
    const all = state.solution ? state.solution.bets : [];
    const required = new Set(state.filterBalls);
    if (state.searchQuery.trim()) {
      const parts = state.searchQuery.split(/[,\s]+/);
      parts.forEach(function (tok) {
        const num = parseInt(tok, 10);
        if (!isNaN(num) && num >= 1 && num <= getCatalog().game) required.add(num);
      });
    }
    if (required.size === 0) return all;
    const reqArr = Array.from(required);
    return all.filter(function (b) {
      for (let i = 0; i < reqArr.length; i++) {
        if (b.indexOf(reqArr[i]) === -1) return false;
      }
      return true;
    });
  }

  function renderBetsTable() {
    const filtered = getFilteredBets();
    const total = filtered.length;
    const totalPages = Math.max(1, Math.ceil(total / PAGE_SIZE));
    if (state.page > totalPages) state.page = totalPages;
    if (state.page < 1) state.page = 1;
    const start = (state.page - 1) * PAGE_SIZE;
    const end = Math.min(total, start + PAGE_SIZE);
    const slice = filtered.slice(start, end);

    const drawSet = state.drawBalls.size === getCatalog().draw_size ? state.drawBalls : null;
    const html = slice.map(function (b, idx) {
      const isWin = drawSet && b.every(function (x) { return drawSet.has(x); });
      return '<div class="bet-chip' + (isWin ? ' is-winner' : '') + '">' +
        '<span class="bet-chip-idx">#' + (start + idx + 1) + '</span>' +
        '<span class="bet-chip-nums">' + b.map(pad2).join(' ') + '</span></div>';
    }).join('');
    $('bets-grid').innerHTML = html || '<div class="meta-note">No bets match your current filter.</div>';
    $('page-info').textContent = total === 0
      ? '0 matching bets'
      : 'Showing ' + fmtInt(start + 1) + '–' + fmtInt(end) + ' of ' + fmtInt(total) + ' bets';
    $('page-indicator').textContent = 'Page ' + state.page + ' / ' + fmtInt(totalPages);
    $('btn-page-first').disabled = state.page <= 1;
    $('btn-page-prev').disabled = state.page <= 1;
    $('btn-page-next').disabled = state.page >= totalPages;
    $('btn-page-last').disabled = state.page >= totalPages;
  }

  // ---------------------------------------------------------------------------
  // Draw Simulator & Exact Exhaustive Histogram SVG
  // ---------------------------------------------------------------------------
  function renderSim() {
    const cat = getCatalog();
    $('sim-desc').textContent = 'Pick any ' + cat.draw_size + ' drawn numbers (01–' + cat.game + ') to test your active solution and inspect exact tax-adjusted payouts.';
    const drawn = Array.from(state.drawBalls).sort(function (a, b) { return a - b; });
    if (drawn.length < cat.draw_size) {
      $('sim-draw-readout').textContent = 'Selected ' + drawn.length + ' / ' + cat.draw_size + ' balls: ' + (drawn.map(pad2).join(' ') || 'none') + '. Select ' + (cat.draw_size - drawn.length) + ' more to evaluate.';
      $('sim-hits').textContent = '—';
      $('sim-gross').textContent = '—';
      $('sim-profit-cash').textContent = '—';
      $('sim-profit-cash').className = 'stat-tile-val';
      $('sim-profit-check').textContent = '—';
      $('sim-profit-check').className = 'stat-tile-val';
      $('sim-tax-note').textContent = 'Tax rule: prizes > NT$2,000 per bet pay 20% withholding income tax; cash payouts also pay 0.4% stamp duty.';
      $('sim-winners-grid').innerHTML = '';
      renderHistogram(null);
      return;
    }

    const res = E.evaluateDraw(cat.game, cat.pick, state.solution.bets, drawn);
    state.lastEval = res;
    $('sim-draw-readout').innerHTML = 'Evaluated draw: ' + drawn.map(function (b) {
      return '<span class="ball ball-sm ball-win" style="margin-right:0.25rem;">' + pad2(b) + '</span>';
    }).join('') + ' · Guarantee check: <strong>' + (res.hits >= 1 ? 'COVERED (≥ 1 hit)' : 'UNCOVERED') + '</strong>';

    $('sim-hits').textContent = res.hits + ' / ' + fmtInt(res.total_bets);
    $('sim-gross').textContent = fmtNTD(res.gross_payout);
    $('sim-profit-cash').textContent = (res.cash_profit >= 0 ? '+' : '−') + fmtNTD(Math.abs(res.cash_profit));
    $('sim-profit-cash').className = 'stat-tile-val ' + (res.cash_profit >= 0 ? 'pos' : 'neg');
    $('sim-profit-check').textContent = (res.check_profit >= 0 ? '+' : '−') + fmtNTD(Math.abs(res.check_profit));
    $('sim-profit-check').className = 'stat-tile-val ' + (res.check_profit >= 0 ? 'pos' : 'neg');

    const tax = res.cash_tax_per_bet;
    $('sim-tax-note').textContent = tax.taxable
      ? 'Per winning bet: ' + fmtNTD(tax.gross_prize) + ' gross − ' + fmtNTD(tax.income_tax) + ' (20% tax) − ' + fmtNTD(tax.stamp_duty) + ' (0.4% cash stamp) = ' + fmtNTD(tax.net_prize) + ' cash net (' + fmtNTD(res.check_tax_per_bet.net_prize) + ' check net).'
      : 'Per winning bet: ' + fmtNTD(tax.gross_prize) + ' gross (≤ NT$2,000 threshold — tax & stamp-duty exempt!).';

    const showWinners = res.winners.slice(0, 60).map(function (w, i) {
      return '<div class="bet-chip is-winner"><span class="bet-chip-idx">W' + (i + 1) + '</span><span class="bet-chip-nums">' + w.map(pad2).join(' ') + '</span></div>';
    }).join('');
    $('sim-winners-grid').innerHTML = showWinners;
    $('winners-subtitle').textContent = res.winners.length > 60
      ? 'Showing first 60 of ' + res.winners.length + ' winning bets.'
      : 'Showing all ' + res.winners.length + ' winning bet(s) from the active solution.';
    renderHistogram(res.hits);
  }

  function renderHistogram(highlightHits) {
    const cat = getCatalog();
    const cls = state.solution ? state.solution.class_info : null;
    const hist = (cls && cls.hits_histogram) ? cls.hits_histogram : cat.verification.hits_histogram;
    const total = cat.total_draws;
    const keys = Object.keys(hist).map(function (k) { return parseInt(k, 10); }).sort(function (a, b) { return a - b; });
    const maxCnt = Math.max.apply(null, keys.map(function (k) { return hist[String(k)]; }));

    const W = 480, H = 250, padL = 48, padR = 16, padT = 20, padB = 40;
    const plotW = W - padL - padR, plotH = H - padT - padB;
    const bw = Math.max(10, Math.min(44, (plotW / keys.length) - 5));
    const step = plotW / keys.length;
    const baseColor = cat.game === 39 ? '#c9492f' : '#1a669c';

    let out = '<svg viewBox="0 0 ' + W + ' ' + H + '" role="img" aria-label="Exact exhaustive hit count histogram">';
    out += '<line x1="' + padL + '" y1="' + (padT + plotH) + '" x2="' + (W - padR) + '" y2="' + (padT + plotH) + '" stroke="currentColor" opacity="0.35"/>';
    keys.forEach(function (k, i) {
      const cnt = hist[String(k)];
      const bh = Math.max(2, (cnt / maxCnt) * plotH);
      const x = padL + i * step + (step - bw) / 2;
      const y = padT + plotH - bh;
      const isHi = highlightHits !== null && k === highlightHits;
      const pct = ((cnt / total) * 100).toFixed(2);
      out += '<rect x="' + x + '" y="' + y + '" width="' + bw + '" height="' + bh + '" rx="2" fill="' + (isHi ? '#d48d0d' : baseColor) + '" opacity="' + (isHi ? '1' : '0.82') + '"><title>' + k + ' hits: ' + fmtInt(cnt) + ' draws (' + pct + '%)</title></rect>';
      out += '<text x="' + (x + bw / 2) + '" y="' + (padT + plotH + 15) + '" text-anchor="middle" font-size="9.5" font-family="monospace" font-weight="' + (isHi ? '700' : '400') + '" fill="currentColor">' + k + '</text>';
      if (isHi || cnt === maxCnt) {
        out += '<text x="' + (x + bw / 2) + '" y="' + (y - 4) + '" text-anchor="middle" font-size="8.5" font-family="monospace" fill="currentColor">' + pct + '%</text>';
      }
    });
    out += '<text x="' + (W / 2) + '" y="' + (H - 6) + '" text-anchor="middle" font-size="10" fill="var(--ink-secondary)">Winning bets per draw (exhaustive over ' + fmtInt(total) + ' draws)</text>';
    out += '</svg>';
    $('hist-stage').innerHTML = out;
    if (highlightHits !== null && hist[String(highlightHits)] !== undefined) {
      const c = hist[String(highlightHits)];
      $('hist-caption').textContent = 'Draws with exactly ' + highlightHits + ' hit(s): ' + fmtInt(c) + ' / ' + fmtInt(total) + ' (' + ((c / total) * 100).toFixed(3) + '%).';
    } else {
      $('hist-caption').textContent = 'Min hits = ' + cat.verification.min_hits + ' · Max hits = ' + cat.verification.max_hits + ' · Mean = ' + cat.verification.mean_hits.toFixed(4) + '.';
    }
  }

  // ---------------------------------------------------------------------------
  // Benchmarks & Verification Tab
  // ---------------------------------------------------------------------------
  function renderBenchmarks() {
    const keys = ['39_2', '49_2', '39_3', '49_3', '39_4', '49_4'];
    $('bench-summary-tbody').innerHTML = keys.map(function (k) {
      const g = E.CATALOG[k];
      const econ = E.computeEconomics(g.game, g.pick, g.bets, g.verification.hits_histogram);
      const isCur = k === state.gameKey;
      const badge = g.status === 'PROVEN_EXACT'
        ? '<span class="tag tag-exact">EXACT</span>'
        : '<span class="tag tag-open">OPEN</span>';
      return '<tr class="' + (isCur ? 'is-current' : '') + '" data-jump-game="' + k + '" style="cursor:pointer;">' +
        '<td><strong>' + g.name + '</strong></td>' +
        '<td class="input-mono">T(' + g.game + ',' + g.draw_size + ',' + g.pick + ')</td>' +
        '<td class="num"><strong>' + fmtInt(g.bets) + '</strong></td>' +
        '<td class="num">' + fmtInt(g.bets * 25) + '</td>' +
        '<td class="num">' + fmtInt(g.lb) + '</td>' +
        '<td>' + badge + '</td>' +
        '<td class="num">0</td>' +
        '<td class="num">' + g.verification.elapsed_ms.toFixed(1) + ' ms</td>' +
        '<td class="num">' + econ.break_even_hits_cash + '</td>' +
        '<td class="num">' + (econ.break_even_prob_cash * 100).toFixed(2) + '%</td></tr>';
    }).join('');
    document.querySelectorAll('[data-jump-game]').forEach(function (tr) {
      tr.addEventListener('click', function () {
        selectGame(tr.dataset.jumpGame);
        switchTab('studio');
      });
    });

    // Optimizer table
    $('bench-opt-tbody').innerHTML = keys.filter(function (k) { return E.CATALOG[k].optimizer; }).map(function (k) {
      const g = E.CATALOG[k];
      const o = g.optimizer;
      return '<tr><td><strong>' + g.name + '</strong></td>' +
        '<td class="num">' + fmtInt(o.initial_bets) + '</td>' +
        '<td class="num"><strong>' + o.removable_single_bets + '</strong></td>' +
        '<td class="num">' + fmtInt(o.min_unique_draws_per_bet) + '</td>' +
        '<td class="num">' + fmtInt(o.max_unique_draws_per_bet) + '</td></tr>';
    }).join('');

    // Active game baselines
    const cur = getCatalog();
    const naive = cur.baselines[0].bets;
    $('bench-baseline-desc').textContent = 'Covering progression for ' + cur.name + ' compared to naive C(' + cur.game + ',' + cur.pick + ') = ' + fmtInt(naive) + '.';
    $('bench-baseline-tbody').innerHTML = cur.baselines.map(function (b) {
      const pct = ((1 - b.bets / naive) * 100).toFixed(1);
      return '<tr><td>' + escapeHtml(b.name) + '</td>' +
        '<td class="num"><strong>' + fmtInt(b.bets) + '</strong></td>' +
        '<td class="num">' + fmtInt(b.bets * 25) + '</td>' +
        '<td class="num">−' + pct + '%</td>' +
        '<td><span class="tag tag-exact">YES</span></td></tr>';
    }).join('');

    // H20 classes
    $('bench-h20-tbody').innerHTML = E.HADAMARD_H20_CLASSES.map(function (h) {
      const p6 = h.six_row_hall_set_profile;
      return '<tr><td><strong>' + h.label + '</strong></td>' +
        '<td class="input-mono">{4: ' + h.four_row_profile['4'] + ', 12: ' + h.four_row_profile['12'] + '}</td>' +
        '<td class="input-mono">{0: ' + fmtInt(p6['0']) + ', 1: ' + fmtInt(p6['1']) + ', 2: ' + fmtInt(p6['2']) + ', 3: ' + fmtInt(p6['3']) + '}</td></tr>';
    }).join('');
  }

  // ---------------------------------------------------------------------------
  // Downloads & Live Server API
  // ---------------------------------------------------------------------------
  function downloadText(filename, content, mime) {
    const blob = new Blob([content], { type: mime });
    const url = URL.createObjectURL(blob);
    const a = document.createElement('a');
    a.href = url;
    a.download = filename;
    document.body.appendChild(a);
    a.click();
    a.remove();
    setTimeout(function () { URL.revokeObjectURL(url); }, 1000);
  }

  function runLiveVerify() {
    const st = $('live-verify-status');
    st.hidden = false;
    if (window.location.protocol === 'file:') {
      st.className = 'alert-inline alert-error';
      st.textContent = 'Offline file:// mode detected. Start webapp/server.py to run live C++ OpenMP verification via POST /api/verify. (All counts shown above are already pre-verified by cpp/verifier.)';
      return;
    }
    st.className = 'alert-inline';
    st.textContent = 'Running C++ OpenMP verifier for ' + getCatalog().name + '...';
    const verifyUrl = '/api/verify?game=' + encodeURIComponent(state.solution.game) +
      '&pick=' + encodeURIComponent(state.solution.pick) +
      '&class_id=' + encodeURIComponent(state.classId || 'canonical') +
      (state.index !== null && state.index !== undefined && !state.shuffled ? '&index=' + encodeURIComponent(String(state.index)) : '');
    const handleResult = function (data) {
      st.className = 'alert-inline ' + (data.uncovered_draws === 0 ? 'alert-ok' : 'alert-error');
      st.textContent = 'C++ Verified: ' + fmtInt(data.num_bets) + ' bets across all ' + fmtInt(data.total_draws) + ' draws · uncovered=' + data.uncovered_draws + ' · min_hits=' + data.min_hits + ' · max_hits=' + data.max_hits + ' · ' + data.elapsed_ms + ' ms.';
    };
    fetch('/api/verify', {
      method: 'POST',
      headers: { 'Content-Type': 'application/json' },
      body: JSON.stringify({
        game: state.solution.game,
        pick: state.solution.pick,
        bets: state.solution.bets
      })
    }).then(function (r) {
      if (r.status === 403) {
        return fetch(verifyUrl).then(function (r2) {
          if (!r2.ok) throw new Error('HTTP ' + r2.status);
          return r2.json();
        });
      }
      if (!r.ok) throw new Error('HTTP ' + r.status);
      return r.json();
    }).then(handleResult).catch(function (err) {
      st.className = 'alert-inline alert-error';
      st.textContent = 'Live verification unavailable: ' + err.message + '. Run via `python3 webapp/server.py --port 8080`.';
    });
  }

  // ---------------------------------------------------------------------------
  // Tab Switching & Event Wiring
  // ---------------------------------------------------------------------------
  function switchTab(tab) {
    state.activeTab = tab;
    document.querySelectorAll('.tab-btn').forEach(function (btn) {
      btn.setAttribute('aria-selected', btn.dataset.tab === tab ? 'true' : 'false');
    });
    ['studio', 'bets', 'sim', 'bench'].forEach(function (t) {
      $('panel-' + t).hidden = t !== tab;
    });
  }

  function wireEvents() {
    $('btn-theme-toggle').addEventListener('click', function () {
      setTheme(state.theme === 'dark' ? 'light' : 'dark');
      renderVisualizer();
      if (state.lastEval) renderHistogram(state.lastEval.hits);
      else renderHistogram(null);
    });

    document.querySelectorAll('.game-btn').forEach(function (btn) {
      btn.addEventListener('click', function () { selectGame(btn.dataset.key); });
    });

    document.querySelectorAll('.tab-btn').forEach(function (btn) {
      btn.addEventListener('click', function () { switchTab(btn.dataset.tab); });
    });

    $('select-class').addEventListener('change', function (e) {
      state.classId = e.target.value;
      rebuildSolution({ mode: 'canonical' });
    });

    $('toggle-groups').addEventListener('change', function (e) {
      state.showGroups = e.target.checked;
      renderVisualizer();
    });

    $('btn-idx-go').addEventListener('click', function () {
      const raw = $('input-index').value.replace(/[,\s_]/g, '');
      if (!/^\d+$/.test(raw)) {
        setStudioStatus('Please enter a non-negative integer BigInt index.', true);
        return;
      }
      rebuildSolution({ mode: 'index', index: raw });
    });

    $('btn-idx-prev').addEventListener('click', function () {
      const cur = state.index !== null ? BigInt(state.index) : 0n;
      const next = cur > 0n ? cur - 1n : 0n;
      $('input-index').value = next.toString();
      rebuildSolution({ mode: 'index', index: next.toString() });
    });

    $('btn-idx-next').addEventListener('click', function () {
      const cur = state.index !== null ? BigInt(state.index) : -1n;
      const next = cur + 1n;
      $('input-index').value = next.toString();
      rebuildSolution({ mode: 'index', index: next.toString() });
    });

    $('btn-shuffle').addEventListener('click', function () {
      const seed = $('input-seed').value.trim();
      rebuildSolution({ mode: 'shuffle', seed: seed || undefined });
    });

    $('btn-reset').addEventListener('click', function () {
      $('input-index').value = '0';
      rebuildSolution({ mode: 'canonical' });
    });

    $('btn-studio-open-bets').addEventListener('click', function () { switchTab('bets'); });
    $('btn-studio-open-sim').addEventListener('click', function () { switchTab('sim'); });
    $('btn-studio-dl-txt').addEventListener('click', function () {
      downloadText('twlottopick_' + state.gameKey + '_' + state.classId + '.txt', E.formatTXT(state.solution), 'text/plain;charset=utf-8');
    });

    $('btn-copy-slips').addEventListener('click', function () {
      if (!state.solution || !state.solution.groups) return;
      const txt = state.solution.groups.map(function (blk, idx) {
        return 'Slip ' + (idx + 1) + ' (' + blk.length + ' balls): ' + blk.map(pad2).join(' ');
      }).join('\n');
      if (navigator.clipboard) navigator.clipboard.writeText(txt).catch(function () {});
      $('btn-copy-slips').textContent = 'Copied!';
      setTimeout(function () { $('btn-copy-slips').textContent = 'Copy Slip Summary'; }, 1400);
    });

    $('btn-print-slips').addEventListener('click', function () { window.print(); });

    $('btn-export-csv').addEventListener('click', function () {
      downloadText('twlottopick_' + state.gameKey + '.csv', E.formatCSV(state.solution.bets, state.solution.pick), 'text/csv;charset=utf-8');
    });
    $('btn-export-json').addEventListener('click', function () {
      downloadText('twlottopick_' + state.gameKey + '.json', E.formatJSON(state.solution), 'application/json;charset=utf-8');
    });
    $('btn-export-txt').addEventListener('click', function () {
      downloadText('twlottopick_' + state.gameKey + '.txt', E.formatTXT(state.solution), 'text/plain;charset=utf-8');
    });

    $('input-bet-search').addEventListener('input', function (e) {
      state.searchQuery = e.target.value;
      state.page = 1;
      renderBetsTable();
    });

    $('btn-clear-filter').addEventListener('click', function () {
      state.filterBalls.clear();
      state.searchQuery = '';
      $('input-bet-search').value = '';
      document.querySelectorAll('#filter-ball-picker .ball-pick-btn').forEach(function (b) {
        b.setAttribute('aria-pressed', 'false');
      });
      state.page = 1;
      renderBetsTable();
    });

    $('btn-page-first').addEventListener('click', function () { state.page = 1; renderBetsTable(); });
    $('btn-page-prev').addEventListener('click', function () { state.page--; renderBetsTable(); });
    $('btn-page-next').addEventListener('click', function () { state.page++; renderBetsTable(); });
    $('btn-page-last').addEventListener('click', function () {
      state.page = Math.ceil(getFilteredBets().length / PAGE_SIZE);
      renderBetsTable();
    });

    $('btn-sim-random').addEventListener('click', function () {
      const cat = getCatalog();
      const pool = [];
      for (let i = 1; i <= cat.game; i++) pool.push(i);
      for (let i = pool.length - 1; i > 0; i--) {
        const j = Math.floor(Math.random() * (i + 1));
        const t = pool[i]; pool[i] = pool[j]; pool[j] = t;
      }
      state.drawBalls = new Set(pool.slice(0, cat.draw_size));
      renderSimBallStyles();
      renderSim();
    });

    $('btn-sim-minwin').addEventListener('click', function () {
      const cat = getCatalog();
      const cls = state.solution.class_info;
      const baseDraw = cls.sample_min_win_draw || cat.verification.sample_min_win_draw;
      // Map through active permutation if shuffled / unranked with perm
      if (state.solution.perm) {
        state.drawBalls = new Set(baseDraw.map(function (x) { return state.solution.perm[x - 1]; }));
      } else if (state.index !== null && cat.pick === 2 && state.solution.groups) {
        // Pick 2 balls from the first group and 1 from each remaining group -> guaranteed hits == 1!
        const g = state.solution.groups;
        const pick = [g[0][0], g[0][1]];
        for (let i = 1; i < g.length; i++) pick.push(g[i][0]);
        state.drawBalls = new Set(pick);
      } else {
        state.drawBalls = new Set(baseDraw);
      }
      renderSimBallStyles();
      renderSim();
    });

    $('btn-sim-clear').addEventListener('click', function () {
      state.drawBalls.clear();
      renderSimBallStyles();
      renderSim();
    });

    $('btn-live-verify').addEventListener('click', runLiveVerify);
  }

  document.addEventListener('DOMContentLoaded', function () {
    initTheme();
    wireEvents();
    selectGame('39_2');
  });
}());
