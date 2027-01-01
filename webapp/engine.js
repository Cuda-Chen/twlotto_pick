/* twlottopick — 100% self-contained offline JS math engine
 * Exact generators, BigInt bijective unranking, Lehmer permutation unranking,
 * draw evaluator, tax/economics engine, and embedded C++-verified catalog data.
 * Zero external dependencies. Works in browsers (file:// or HTTP) and Node.js.
 */
(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    module.exports = factory();
  } else {
    root.TWLottoEngine = factory();
  }
}(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // ---------------------------------------------------------------------------
  // Embedded exact Hadamard order-20 binary matrices (all 3 Marshall Hall classes)
  // Extracted verbatim from core/hadamard.py: to_binary(H) (+1 -> 0, -1 -> 1)
  // Each string is a 20-bit row in hexadecimal (5 hex chars).
  // ---------------------------------------------------------------------------
  const H20_HEX = {
    hall_1_paley: [
      '00000', '67a86', '33d43', '59ea1', '6cf50', '367a8', '1b3d4', '0d9ea',
      '06cf5', '4367a', '21b3d', '50d9e', '286cf', '54367', '6a1b3', '750d9',
      '7a86c', '3d436', '1ea1b', '4f50d'
    ],
    hall_2_williamson: [
      '00000', '2f718', '4716b', '0cdad', '56e31', '7c01f', '6a8f8', '61e8b',
      '1ba4d', '595d1', '4e6c6', '77984', '14bda', '252f5', '3dc62', '49b36',
      '7076c', '134be', '22d57', '3a3a3'
    ],
    hall_3_switched: [
      '00000', '67a86', '33d43', '1dca5', '289f6', '725ac', '5f1d0', '49f4c',
      '42ef1', '0747e', '65939', '14f9a', '6c4cb', '54367', '2e715', '312dd',
      '3ea68', '79632', '5a81f', '0b3ab'
    ]
  };

  function decodeHexMatrix(hexRows, cols) {
    return hexRows.map(function (h) {
      const v = parseInt(h, 16);
      const row = new Uint8Array(cols);
      for (let c = 0; c < cols; c++) {
        row[c] = (v >> (cols - 1 - c)) & 1;
      }
      return row;
    });
  }

  // Exact optimal small T(n,5,4) binary parity matrices (core/hadamard.py)
  const SMALL_T_N_5_4 = {
    4: [[0, 1], [0, 0]],
    5: [[1, 0, 0], [0, 1, 0]],
    6: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    7: [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0]],
    8: [[0, 0, 0, 0], [0, 1, 0, 1], [0, 0, 1, 1], [0, 1, 1, 0]],
    9: [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0]],
    10: [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 1, 0, 0], [0, 0, 0, 1, 0], [0, 0, 0, 0, 1]]
  };

  // ---------------------------------------------------------------------------
  // Embedded verified catalog summary (exact from data/catalog.json)
  // ---------------------------------------------------------------------------
  const OFFICIAL_RULES = {
    bet_cost_ntd: 25,
    tax_threshold_ntd: 2000,
    income_tax_rate: 0.2,
    cash_stamp_duty_rate: 0.004
  };

  const EXTERNAL_BENCHMARKS = {
    source: 'https://twlotto.vercel.app/',
    jincai_539_bets: 23,
    big_lotto_649_bets: 117,
    power_lotto_bets: 28,
    uk_6_59_bets: 27
  };

  const HADAMARD_H20_CLASSES = [
    {
      id: 'hall_1_paley',
      label: 'Hall-I (Paley p=19)',
      four_row_profile: { '4': 4560, '12': 285 },
      five_row_profile: { '0': 8208, '4': 3648, '8': 3420, '12': 228 },
      six_row_hall_set_profile: { '0': 10830, '1': 22230, '2': 5130, '3': 570 }
    },
    {
      id: 'hall_2_williamson',
      label: 'Hall-II (Williamson 4x5)',
      four_row_profile: { '4': 4560, '12': 285 },
      five_row_profile: { '0': 8208, '4': 3648, '8': 3420, '12': 228 },
      six_row_hall_set_profile: { '0': 10080, '1': 24480, '2': 2880, '3': 1320 }
    },
    {
      id: 'hall_3_switched',
      label: 'Hall-III (Hall-set switched Paley)',
      four_row_profile: { '4': 4560, '12': 285 },
      five_row_profile: { '0': 8208, '4': 3648, '8': 3420, '12': 228 },
      six_row_hall_set_profile: { '0': 10560, '1': 23040, '2': 4320, '3': 840 }
    }
  ];

  const CATALOG = {
    '39_2': {
      key: '39_2', game: 39, pick: 2, draw_size: 5,
      name: '39 樂合彩 二合', short_name: '二合 (Pick-2)',
      status: 'PROVEN_EXACT', bets: 171, lb: 171, cond_lb: 171,
      gross_prize: 1125,
      labelled_solutions: '196056702961398759480',
      total_draws: 575757,
      formula: '3·C(10,2) + C(9,2) = 135 + 36 = 171',
      verification: {
        num_bets: 171, uncovered_draws: 0, min_hits: 1, max_hits: 10,
        mean_hits: 2.3076923077, elapsed_ms: 21.36, threads: 4,
        sample_min_win_draw: [4, 5, 11, 21, 31],
        hits_histogram: { '1': 157500, '2': 212625, '3': 126000, '4': 56700, '6': 22050, '10': 882 }
      },
      optimizer: null,
      baselines: [
        { name: 'Naive C(39,2)', bets: 741, valid_cover: true },
        { name: '3-clique (13,13,13)', bets: 234, valid_cover: true },
        { name: 'Optimal Turán (10,10,10,9)', bets: 171, valid_cover: true }
      ],
      classes: [
        {
          class_id: '39_p2_turan_unique',
          label: 'Turán unique partition (10, 10, 10, 9)',
          family: 'Turán Theorem (exact unique)',
          bets: 171,
          sizes: [10, 10, 10, 9],
          note: 'Proven unique minimum up to ball relabelling (Lean 4 & TLA+ verified).'
        }
      ]
    },
    '49_2': {
      key: '49_2', game: 49, pick: 2, draw_size: 6,
      name: '49 樂合彩 二合', short_name: '二合 (Pick-2)',
      status: 'PROVEN_EXACT', bets: 216, lb: 216, cond_lb: 216,
      gross_prize: 1250,
      labelled_solutions: '402789797982510165934296910320',
      total_draws: 13983816,
      formula: '4·C(10,2) + C(9,2) = 180 + 36 = 216',
      verification: {
        num_bets: 216, uncovered_draws: 0, min_hits: 1, max_hits: 15,
        mean_hits: 2.7551020408, elapsed_ms: 1234.23, threads: 4,
        sample_min_win_draw: [4, 5, 11, 21, 31, 41],
        hits_histogram: {
          '1': 1980000, '2': 5346000, '3': 2913900, '4': 2851200,
          '6': 681120, '7': 166320, '10': 44352, '15': 924
        }
      },
      optimizer: null,
      baselines: [
        { name: 'Naive C(49,2)', bets: 1176, valid_cover: true },
        { name: '4-clique (13,12,12,12)', bets: 276, valid_cover: true },
        { name: 'Optimal Turán (10,10,10,10,9)', bets: 216, valid_cover: true }
      ],
      classes: [
        {
          class_id: '49_p2_turan_unique',
          label: 'Turán unique partition (10, 10, 10, 10, 9)',
          family: 'Turán Theorem (exact unique)',
          bets: 216,
          sizes: [10, 10, 10, 10, 9],
          note: 'Proven unique minimum up to ball relabelling (Lean 4 & TLA+ verified).'
        }
      ]
    },
    '39_3': {
      key: '39_3', game: 39, pick: 3, draw_size: 5,
      name: '39 樂合彩 三合', short_name: '三合 (Pick-3)',
      status: 'OPEN', bets: 2100, lb: 1875, cond_lb: 2100,
      gross_prize: 11250,
      labelled_solutions: null,
      total_draws: 575757,
      formula: 'T(G) + A(G) = C(39,3) − ½ Σ dᵢ(38 − dᵢ) = 2,100',
      verification: {
        num_bets: 2100, uncovered_draws: 0, min_hits: 1, max_hits: 10,
        mean_hits: 2.2978444031, elapsed_ms: 14.89, threads: 4,
        sample_min_win_draw: [4, 5, 6, 12, 13],
        hits_histogram: { '1': 185825, '2': 203412, '3': 81336, '4': 70756, '5': 23070, '7': 8537, '10': 2821 }
      },
      optimizer: {
        initial_bets: 2100, removable_single_bets: 0,
        min_unique_draws_per_bet: 50, max_unique_draws_per_bet: 132,
        search_iterations: 38960, best_uncovered_after_drop: 50, elapsed_ms: 12000.28
      },
      baselines: [
        { name: 'Naive C(39,3)', bets: 9139, valid_cover: true },
        { name: '2-clique (20,19)', bets: 2109, valid_cover: true },
        { name: 'AG(2,3) / M(39)+1 variant', bets: 2101, valid_cover: true },
        { name: 'Bluskov–de Heer–Sidorenko (2023) 3×3 grid', bets: 2100, valid_cover: true }
      ],
      classes: [
        {
          class_id: '39_p3_canonical',
          label: 'Grid Class 1 — [[3,4,4],[5,4,3],[5,5,6]], ds=[[1,3,3],[4,2,0],[0,0,2]]',
          family: 'Bluskov–de Heer–Sidorenko (2023) 3×3 C5-free grid',
          bets: 2100,
          ns: [[3, 4, 4], [5, 4, 3], [5, 5, 6]],
          ds: [[1, 3, 3], [4, 2, 0], [0, 0, 2]],
          complement: false,
          sample_min_win_draw: [4, 5, 6, 12, 13],
          note: 'Degree sequence (18, 19³⁸) — hits Goodman minimum M(39) = 2,100.'
        },
        {
          class_id: '39_p3_canonical_comp',
          label: 'Grid Class 1 (Complement) — degree seq (20, 19³⁸)',
          family: 'Complement of canonical C5-free grid',
          bets: 2100,
          ns: [[3, 4, 4], [5, 4, 3], [5, 5, 6]],
          ds: [[1, 3, 3], [4, 2, 0], [0, 0, 2]],
          complement: true,
          sample_min_win_draw: [4, 5, 6, 12, 13],
          note: 'Complement graph Ḡ retains induced-C5-freeness and identical T+A = 2,100.'
        },
        {
          class_id: '39_p3_grid_2',
          label: 'Grid Class 2 — [[3,3,5],[4,5,4],[6,4,5]], ds=[[1,2,4],[1,4,0],[3,0,0]]',
          family: 'Bluskov–de Heer–Sidorenko (2023) 3×3 C5-free grid',
          bets: 2100,
          ns: [[3, 3, 5], [4, 5, 4], [6, 4, 5]],
          ds: [[1, 2, 4], [1, 4, 0], [3, 0, 0]],
          complement: false,
          note: 'Distinct non-isomorphic 3×3 C5-free grid invariant class achieving 2,100.'
        },
        {
          class_id: '39_p3_grid_3',
          label: 'Grid Class 3 — [[3,4,4],[4,4,4],[6,5,5]], ds=[[1,3,3],[2,2,2],[2,0,0]]',
          family: 'Bluskov–de Heer–Sidorenko (2023) 3×3 C5-free grid',
          bets: 2100,
          ns: [[3, 4, 4], [4, 4, 4], [6, 5, 5]],
          ds: [[1, 3, 3], [2, 2, 2], [2, 0, 0]],
          complement: false,
          note: 'Distinct non-isomorphic 3×3 C5-free grid invariant class achieving 2,100.'
        },
        {
          class_id: '39_p3_grid_4',
          label: 'Grid Class 4 — [[3,4,5],[4,6,4],[5,4,4]], ds=[[1,1,4],[1,3,0],[4,0,1]]',
          family: 'Bluskov–de Heer–Sidorenko (2023) 3×3 C5-free grid',
          bets: 2100,
          ns: [[3, 4, 5], [4, 6, 4], [5, 4, 4]],
          ds: [[1, 1, 4], [1, 3, 0], [4, 0, 1]],
          complement: false,
          note: 'Distinct non-isomorphic 3×3 C5-free grid invariant class achieving 2,100.'
        },
        {
          class_id: '39_p3_cmp_ag23',
          label: 'Comparison: AG(2,3) / M(39)+1 variant (2,101 bets)',
          family: 'Comparison baseline',
          bets: 2101,
          is_comparison: true,
          note: 'Degree sequence (18, 20, 20, 19³⁶); 1 bet above Goodman minimum 2,100.'
        },
        {
          class_id: '39_p3_cmp_2clique',
          label: 'Comparison: 2-clique partition (20, 19) (2,109 bets)',
          family: 'Comparison baseline',
          bets: 2109,
          is_comparison: true,
          note: 'C(20,3) + C(19,3) = 1,140 + 969 = 2,109 bets; 9 bets above 2,100.'
        }
      ]
    },
    '49_3': {
      key: '49_3', game: 49, pick: 3, draw_size: 6,
      name: '49 樂合彩 三合', short_name: '三合 (Pick-3)',
      status: 'OPEN', bets: 2679, lb: 2279, cond_lb: null,
      gross_prize: 12500,
      labelled_solutions: null,
      total_draws: 13983816,
      formula: 'Family A: T(30,4,3)+C(19,3) = 1,710+969 = 2,679 · Family C: Z₅ ring = 564+2,115 = 2,679',
      verification: {
        num_bets: 2679, uncovered_draws: 0, min_hits: 1, max_hits: 20,
        mean_hits: 2.9081632653, elapsed_ms: 1284.06, threads: 4,
        sample_min_win_draw: [2, 3, 4, 11, 31, 32],
        hits_histogram: {
          '1': 5201250, '2': 2695815, '3': 1154250, '4': 3520890,
          '6': 91125, '7': 469800, '8': 190350, '10': 553464,
          '11': 43200, '16': 28350, '20': 35322
        }
      },
      optimizer: {
        initial_bets: 2679, removable_single_bets: 0,
        min_unique_draws_per_bet: 1710, max_unique_draws_per_bet: 2350,
        search_iterations: 809, best_uncovered_after_drop: 1710, elapsed_ms: 12009.18
      },
      baselines: [
        { name: 'Naive C(49,3)', bets: 18424, valid_cover: true },
        { name: '2-clique (25,24)', bets: 4324, valid_cover: true },
        { name: 'Family A/B/C (Kostochka / FdF / Z₅ ring)', bets: 2679, valid_cover: true }
      ],
      classes: [
        {
          class_id: '49_p3_famA_1',
          label: 'Family A — Kostochka (30,4,3) ⊔ K₁₉ [comp (10)]',
          family: 'Family A (127 invariant classes / 256 compositions)',
          bets: 2679, fam: 'A', composition: [10], parts: [10, 10, 10, 19],
          sample_min_win_draw: [2, 3, 4, 11, 31, 32],
          hits_histogram: {
            '1': 5201250, '2': 2695815, '3': 1154250, '4': 3520890,
            '6': 91125, '7': 469800, '8': 190350, '10': 553464,
            '11': 43200, '16': 28350, '20': 35322
          },
          note: 'T(30,4,3) = 1,710 + C(19,3) = 969 = 2,679 bets.'
        },
        {
          class_id: '49_p3_famB_1',
          label: 'Family B — FdF (29,4,3) ⊔ K₂₀ [comp (10)]',
          family: 'Family B (128 invariant classes / 256 compositions)',
          bets: 2679, fam: 'B', composition: [10], parts: [10, 10, 9, 20],
          sample_min_win_draw: [1, 2, 3, 11, 30, 31],
          hits_histogram: {
            '1': 5226900, '2': 2754810, '3': 1012500, '4': 3638610,
            '6': 72900, '7': 399600, '8': 152280, '10': 623664,
            '11': 34560, '16': 22680, '20': 45312
          },
          note: 'T(29,4,3) = 1,539 + C(20,3) = 1,140 = 2,679 bets.'
        },
        {
          class_id: '49_p3_famC_2',
          label: 'Family C — Z₅ ring (10, 10, 10, 10, 9)',
          family: 'Family C (Sidorenko Z₅ cyclic 5-ring)',
          bets: 2679, fam: 'C', sizes: [10, 10, 10, 10, 9],
          sample_min_win_draw: [1, 2, 3, 10, 20, 30],
          hits_histogram: {
            '1': 4767780, '2': 2731590, '3': 1759680, '4': 3310560,
            '7': 703980, '8': 276390, '10': 317424, '11': 62280,
            '16': 41490, '20': 12642
          },
          note: 'Cyclic shift-symmetric 5-ring (rotationally equivalent to [9,10,10,10,10]).'
        },
        {
          class_id: '49_p3_famC_1',
          label: 'Family C — Z₅ ring (9, 10, 10, 9, 11)',
          family: 'Family C (Sidorenko Z₅ cyclic 5-ring)',
          bets: 2679, fam: 'C', sizes: [9, 10, 10, 9, 11],
          sample_min_win_draw: [1, 2, 3, 11, 21, 31],
          hits_histogram: {
            '1': 4765200, '2': 2721510, '3': 1782000, '4': 3295710,
            '7': 712800, '8': 279180, '10': 310464, '11': 63360,
            '16': 41580, '20': 12012
          },
          note: 'Second optimal Z₅ ring class with uneven weights (9,10,10,9,11) — still 2,679!'
        },
        {
          class_id: '49_p3_cmp_2clique',
          label: 'Comparison: 2-clique partition (25, 24) (4,324 bets)',
          family: 'Comparison baseline',
          bets: 4324, fam: 'CMP_2C', is_comparison: true,
          note: 'C(25,3) + C(24,3) = 2,300 + 2,024 = 4,324 bets; 38.0% worse than 2,679.'
        }
      ]
    },
    '39_4': {
      key: '39_4', game: 39, pick: 4, draw_size: 5,
      name: '39 樂合彩 四合', short_name: '四合 (Pick-4)',
      status: 'OPEN', bets: 24111, lb: 21740, cond_lb: null,
      gross_prize: 212500,
      labelled_solutions: null,
      total_draws: 575757,
      formula: 'E₄₀ + E₀₄ + E₂₂ = C(19,4) + C(20,4) + 171·90 = 3,876 + 4,845 + 15,390 = 24,111',
      verification: {
        num_bets: 24111, uncovered_draws: 0, min_hits: 1, max_hits: 5,
        mean_hits: 1.4656964657, elapsed_ms: 46.27, threads: 4,
        sample_min_win_draw: [3, 4, 5, 6, 20],
        hits_histogram: { '1': 468825, '3': 79800, '5': 27132 }
      },
      optimizer: {
        initial_bets: 24111, removable_single_bets: 0,
        min_unique_draws_per_bet: 19, max_unique_draws_per_bet: 20,
        search_iterations: 36322, best_uncovered_after_drop: 19, elapsed_ms: 12000.11
      },
      baselines: [
        { name: 'Naive C(39,4)', bets: 82251, valid_cover: true },
        { name: 'Giraud/Sidorenko E₄₀ ∪ E₀₄ ∪ E₂₂ (H₂₀)', bets: 24111, valid_cover: true }
      ],
      classes: [
        {
          class_id: '39_p4_hall_1_paley_orb0',
          label: 'Hall-I (Paley p=19) — 19×20 parity matrix',
          family: 'Marshall Hall Class I of H₂₀',
          hall_class: 'hall_1_paley', drop_row: 0, bets: 24111,
          sample_min_win_draw: [3, 4, 5, 6, 20],
          note: '6-row Hall-set profile {0:10830, 1:22230, 2:5130, 3:570}.'
        },
        {
          class_id: '39_p4_hall_2_williamson_orb0',
          label: 'Hall-II (Williamson 4×5) — 19×20 parity matrix',
          family: 'Marshall Hall Class II of H₂₀',
          hall_class: 'hall_2_williamson', drop_row: 0, bets: 24111,
          sample_min_win_draw: [2, 3, 4, 5, 20],
          note: '6-row Hall-set profile {0:10080, 1:24480, 2:2880, 3:1320}.'
        },
        {
          class_id: '39_p4_hall_3_switched_orb0',
          label: 'Hall-III (Hall-set switched Paley) — 19×20 parity matrix',
          family: 'Marshall Hall Class III of H₂₀',
          hall_class: 'hall_3_switched', drop_row: 0, bets: 24111,
          sample_min_win_draw: [3, 4, 5, 6, 20],
          note: '6-row Hall-set profile {0:10560, 1:23040, 2:4320, 3:840}.'
        }
      ]
    },
    '49_4': {
      key: '49_4', game: 49, pick: 4, draw_size: 6,
      name: '49 樂合彩 四合', short_name: '四合 (Pick-4)',
      status: 'OPEN', bets: 30797, lb: 22331, cond_lb: null,
      gross_prize: 200000,
      labelled_solutions: null,
      total_draws: 13983816,
      formula: 'E₁₁₁₁ + E₂₂ + E₃₁ + E_w = 19,542 + 7,011 + 4,214 + 30 = 30,797',
      verification: {
        num_bets: 30797, uncovered_draws: 0, min_hits: 1, max_hits: 15,
        mean_hits: 2.1803082935, elapsed_ms: 1007.94, threads: 4,
        sample_min_win_draw: [1, 2, 3, 4, 5, 24],
        hits_histogram: {
          '1': 4866383, '2': 5390278, '3': 1989449, '4': 252898,
          '5': 1233372, '6': 200694, '7': 17862, '8': 5664,
          '9': 5267, '10': 3588, '11': 2598, '12': 8168,
          '14': 3020, '15': 4575
        }
      },
      optimizer: {
        initial_bets: 30797, removable_single_bets: 0,
        min_unique_draws_per_bet: 7, max_unique_draws_per_bet: 481,
        search_iterations: 988, best_uncovered_after_drop: 7, elapsed_ms: 12003.16
      },
      baselines: [
        { name: 'Naive C(49,4)', bets: 211876, valid_cover: true },
        { name: 'Sidorenko 1995 C₈ (literature)', bets: 34406, valid_cover: true },
        { name: 'Fano H₇ (7⁷)', bets: 31262, valid_cover: true },
        { name: 'Sidorenko 2021 sym (7,6⁷)', bets: 30874, valid_cover: true },
        { name: 'Sidorenko 2021 Ex. 3.4', bets: 30808, valid_cover: true },
        { name: 'AG(3,2) optimal (6,5,6,6,6,6,7,7)', bets: 30797, valid_cover: true }
      ],
      classes: [
        {
          class_id: '49_p4_ag32_opt',
          label: 'AG(3,2) optimal (6,5,6,6,6,6,7,7) — 30,797 bets',
          family: 'Sidorenko (2021) AG(3,2) 14-plane expansion',
          bets: 30797,
          weights: [6, 5, 6, 6, 6, 6, 7, 7],
          mode: 'ag32_opt',
          note: 'Unique optimal orbit among all 103 partitions of 49 into 8 parts and 135 AGL(3,2) orbits.'
        },
        {
          class_id: '49_p4_cmp_ex34',
          label: 'Comparison: Sidorenko 2021 Ex. 3.4 [6,6,7,7,7,6,5,5] (30,808 bets)',
          family: 'Comparison baseline',
          bets: 30808,
          weights: [6, 6, 7, 7, 7, 6, 5, 5],
          mode: 'ex34', is_comparison: true,
          note: 'Published critical-subset choice; 11 bets above our optimal 30,797.'
        },
        {
          class_id: '49_p4_cmp_sym',
          label: 'Comparison: Sidorenko 2021 non-opt (7,6⁷) (30,874 bets)',
          family: 'Comparison baseline',
          bets: 30874,
          weights: [7, 6, 6, 6, 6, 6, 6, 6],
          mode: 'sym_30874', is_comparison: true,
          note: 'Unoptimized hyperplane pairings on (7,6⁷); 77 bets above 30,797.'
        },
        {
          class_id: '49_p4_cmp_fano',
          label: 'Comparison: Fano H₇ complement expansion (7⁷) (31,262 bets)',
          family: 'Comparison baseline',
          bets: 31262,
          weights: [7, 7, 7, 7, 7, 7, 7],
          mode: 'fano', is_comparison: true,
          note: '7-vertex Fano plane complement expansion; 465 bets above 30,797.'
        }
      ]
    }
  };

  // ---------------------------------------------------------------------------
  // BigInt Combinatorics & Exact Bijective Unranking (matches core/unrank.py)
  // ---------------------------------------------------------------------------
  const FACT_CACHE = [1n];
  function factorial(n) {
    while (FACT_CACHE.length <= n) {
      FACT_CACHE.push(FACT_CACHE[FACT_CACHE.length - 1] * BigInt(FACT_CACHE.length));
    }
    return FACT_CACHE[n];
  }

  function combBig(n, r) {
    if (r < 0 || r > n) return 0n;
    if (r === 0 || r === n) return 1n;
    if (r > n - r) r = n - r;
    let res = 1n;
    for (let i = 1; i <= r; i++) {
      res = (res * BigInt(n - r + i)) / BigInt(i);
    }
    return res;
  }

  function countUnorderedPartitions(sizes) {
    let n = 0;
    let denom = 1n;
    const freq = new Map();
    for (let i = 0; i < sizes.length; i++) {
      const s = sizes[i];
      n += s;
      denom *= factorial(s);
      freq.set(s, (freq.get(s) || 0) + 1);
    }
    freq.forEach(function (c) {
      denom *= factorial(c);
    });
    return factorial(n) / denom;
  }

  const TOTAL_39_PICK_2 = countUnorderedPartitions([10, 10, 10, 9]);
  const TOTAL_49_PICK_2 = countUnorderedPartitions([10, 10, 10, 10, 9]);

  function unrankCombination(n, r, rank) {
    const chosen = [];
    const remaining = [];
    let rem = rank;
    let need = r;
    for (let i = 0; i < n; i++) {
      if (need === 0) {
        remaining.push(i);
        continue;
      }
      const left = n - i - 1;
      const c = left >= need - 1 ? combBig(left, need - 1) : 0n;
      if (rem < c) {
        chosen.push(i);
        need--;
      } else {
        rem -= c;
        remaining.push(i);
      }
    }
    return { chosen: chosen, remaining: remaining };
  }

  function unrankPartition(sizes, index) {
    const idxBig = BigInt(index);
    const total = countUnorderedPartitions(sizes);
    if (idxBig < 0n || idxBig >= total) {
      throw new RangeError('Index out of range [0, ' + total.toString() + ')');
    }
    const remCounts = new Map();
    let totalN = 0;
    for (const s of sizes) {
      remCounts.set(s, (remCounts.get(s) || 0) + 1);
      totalN += s;
    }
    let remItems = [];
    for (let i = 1; i <= totalN; i++) remItems.push(i);
    const blocks = [];
    let idx = idxBig;

    while (remItems.length > 0) {
      const anchor = remItems[0];
      const rest = remItems.slice(1);
      // Match Python core/unrank.py: ascending sort of available sizes
      const avail = Array.from(remCounts.keys()).sort(function (a, b) { return a - b; });
      for (let ai = 0; ai < avail.length; ai++) {
        const s = avail[ai];
        const nextCounts = new Map(remCounts);
        const curC = nextCounts.get(s) - 1;
        if (curC === 0) nextCounts.delete(s);
        else nextCounts.set(s, curC);
        const nextSizes = [];
        nextCounts.forEach(function (cnt, sz) {
          for (let j = 0; j < cnt; j++) nextSizes.push(sz);
        });
        const waysChoose = combBig(rest.length, s - 1);
        const waysRest = nextSizes.length > 0 ? countUnorderedPartitions(nextSizes) : 1n;
        const branch = waysChoose * waysRest;
        if (idx < branch) {
          const combRank = idx / waysRest;
          const subIdx = idx % waysRest;
          const res = unrankCombination(rest.length, s - 1, combRank);
          const block = [anchor];
          for (let j = 0; j < res.chosen.length; j++) block.push(rest[res.chosen[j]]);
          blocks.push(block);
          remItems = res.remaining.map(function (p) { return rest[p]; });
          remCounts.clear();
          nextCounts.forEach(function (v, k) { remCounts.set(k, v); });
          idx = subIdx;
          break;
        }
        idx -= branch;
      }
    }
    return blocks;
  }

  function partitionToBets(blocks) {
    const bets = [];
    for (let bi = 0; bi < blocks.length; bi++) {
      const sb = blocks[bi].slice().sort(function (a, b) { return a - b; });
      for (let i = 0; i < sb.length; i++) {
        for (let j = i + 1; j < sb.length; j++) {
          bets.push([sb[i], sb[j]]);
        }
      }
    }
    bets.sort(compareBets);
    return bets;
  }

  function unrankPick2(game, index) {
    const sizes = game === 39 ? [10, 10, 10, 9] : [10, 10, 10, 10, 9];
    const blocks = unrankPartition(sizes, index);
    return { blocks: blocks, bets: partitionToBets(blocks) };
  }

  function unrankPermutation(n, index) {
    const total = factorial(n);
    let rem = BigInt(index);
    if (rem < 0n || rem >= total) {
      throw new RangeError('Permutation index out of range [0, ' + n + '!)');
    }
    const pool = [];
    for (let i = 1; i <= n; i++) pool.push(i);
    const perm = [];
    for (let k = n; k >= 1; k--) {
      const f = factorial(k - 1);
      const q = Number(rem / f);
      rem = rem % f;
      perm.push(pool.splice(q, 1)[0]);
    }
    return perm;
  }

  // Fast deterministic PRNG (Mulberry32) from numeric or string seed
  function hashSeedToUint32(seed) {
    if (typeof seed === 'number' && Number.isFinite(seed)) {
      return (seed >>> 0) || 1;
    }
    const s = String(seed);
    let h = 2166136261 >>> 0;
    for (let i = 0; i < s.length; i++) {
      h ^= s.charCodeAt(i);
      h = Math.imul(h, 16777619);
    }
    return (h >>> 0) || 1;
  }

  function makeRng(seed) {
    if (seed === null || seed === undefined || seed === '') {
      return function () { return Math.random(); };
    }
    let a = hashSeedToUint32(seed);
    return function () {
      a |= 0;
      a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  function randomPermutation(n, seed) {
    const rng = makeRng(seed);
    const perm = [];
    for (let i = 1; i <= n; i++) perm.push(i);
    for (let i = n - 1; i > 0; i--) {
      const j = Math.floor(rng() * (i + 1));
      const tmp = perm[i];
      perm[i] = perm[j];
      perm[j] = tmp;
    }
    return perm;
  }

  function compareBets(a, b) {
    for (let i = 0; i < a.length; i++) {
      if (a[i] !== b[i]) return a[i] - b[i];
    }
    return 0;
  }

  function applyPermutation(bets, perm) {
    const k = bets[0].length;
    const out = new Array(bets.length);
    for (let i = 0; i < bets.length; i++) {
      const src = bets[i];
      const dst = new Array(k);
      for (let j = 0; j < k; j++) dst[j] = perm[src[j] - 1];
      dst.sort(function (x, y) { return x - y; });
      out[i] = dst;
    }
    out.sort(compareBets);
    return out;
  }

  // ---------------------------------------------------------------------------
  // Generators for all 6 games + structural & comparison classes
  // ---------------------------------------------------------------------------
  function cliquePartitionBets(sizes, k) {
    const bets = [];
    let cur = 1;
    for (let si = 0; si < sizes.length; si++) {
      const s = sizes[si];
      if (k === 2) {
        for (let a = cur; a < cur + s; a++) {
          for (let b = a + 1; b < cur + s; b++) bets.push([a, b]);
        }
      } else if (k === 3) {
        for (let a = cur; a < cur + s; a++) {
          for (let b = a + 1; b < cur + s; b++) {
            for (let c = b + 1; c < cur + s; c++) bets.push([a, b, c]);
          }
        }
      }
      cur += s;
    }
    return bets;
  }

  // --- Induced-C5-free graph builders (39-pick-3) ---
  function adjComplement(adj) {
    const n = adj.length;
    const out = Array.from({ length: n }, function () { return new Uint8Array(n); });
    for (let i = 0; i < n; i++) {
      for (let j = 0; j < n; j++) {
        if (i !== j) out[i][j] = adj[i][j] ? 0 : 1;
      }
    }
    return out;
  }

  function adjDisjointUnion(a, b) {
    const n = a.length;
    const m = b.length;
    const out = Array.from({ length: n + m }, function () { return new Uint8Array(n + m); });
    for (let i = 0; i < n; i++) out[i].set(a[i], 0);
    for (let i = 0; i < m; i++) out[n + i].set(b[i], n);
    return out;
  }

  function zerosAdj(n) {
    return Array.from({ length: n }, function () { return new Uint8Array(n); });
  }

  function buildC5FreeRegular(n, d) {
    if (n === 0) return [];
    if (n === 1 || d === 0) return zerosAdj(n);
    if (d === n - 1) return adjComplement(zerosAdj(n));
    if (n % 2 === 0) {
      const m = n >> 1;
      if (d === m - 1) {
        const km = buildC5FreeRegular(m, m - 1);
        return adjDisjointUnion(km, km);
      }
      if (d <= m - 2) {
        const r = ((d + 1) % 2 === 0) ? d + 1 : d + 2;
        return adjDisjointUnion(buildC5FreeRegular(r, d), buildC5FreeRegular(n - r, d));
      }
      return adjComplement(buildC5FreeRegular(n, (n - 1) - d));
    }
    const m = (n - 1) >> 1;
    if (d <= m - 1) {
      return adjDisjointUnion(buildC5FreeRegular(n - d - 1, d), buildC5FreeRegular(d + 1, d));
    }
    return adjComplement(buildC5FreeRegular(n, (n - 1) - d));
  }

  function buildC5FreeAlmostRegular(n, d) {
    if (n === 3 && d === 1) {
      const g = zerosAdj(3);
      g[0][1] = g[1][0] = 1;
      return g;
    }
    if (n === 3 && d === 2) {
      return adjComplement(buildC5FreeAlmostRegular(3, 1));
    }
    const m = (n - 3) >> 2;
    if (d <= 2 * m - 1) {
      const h = adjComplement(zerosAdj(d + 2));
      for (let i = 0; i < ((d + 1) >> 1); i++) {
        h[2 * i][2 * i + 1] = h[2 * i + 1][2 * i] = 0;
      }
      return adjDisjointUnion(buildC5FreeRegular(n - d - 2, d), h);
    }
    return adjComplement(buildC5FreeAlmostRegular(n, (n - 1) - d));
  }

  function buildGridGraph(ns, ds, complement) {
    const cells = [];
    const offsets = [];
    let totalN = 0;
    for (let r = 0; r < 3; r++) {
      for (let c = 0; c < 3; c++) {
        const nrc = ns[r][c];
        const drc = ds[r][c];
        let g;
        if (r === 0 && c === 0 && ((nrc % 2 === 1 && drc % 2 === 1) || (nrc === 3 && drc === 2))) {
          g = buildC5FreeAlmostRegular(nrc, drc);
        } else {
          g = buildC5FreeRegular(nrc, drc);
        }
        cells.push({ r: r, c: c, g: g, s: totalN, e: totalN + nrc });
        offsets.push([totalN, totalN + nrc]);
        totalN += nrc;
      }
    }
    let adj = zerosAdj(totalN);
    for (let i = 0; i < cells.length; i++) {
      const ci = cells[i];
      for (let a = 0; a < ci.g.length; a++) {
        for (let b = 0; b < ci.g.length; b++) {
          adj[ci.s + a][ci.s + b] = ci.g[a][b];
        }
      }
      for (let j = 0; j < cells.length; j++) {
        if (i === j) continue;
        const cj = cells[j];
        if (ci.r === cj.r || ci.c === cj.c) {
          for (let a = ci.s; a < ci.e; a++) {
            for (let b = cj.s; b < cj.e; b++) adj[a][b] = 1;
          }
        }
      }
    }
    if (complement) adj = adjComplement(adj);
    return { adj: adj, cells: cells };
  }

  function trianglesAndAntiTriangles(adj) {
    const n = adj.length;
    const bets = [];
    for (let a = 0; a < n; a++) {
      const ra = adj[a];
      for (let b = a + 1; b < n; b++) {
        const eab = ra[b];
        const rb = adj[b];
        for (let c = b + 1; c < n; c++) {
          if (ra[c] === eab && rb[c] === eab) {
            bets.push([a + 1, b + 1, c + 1]);
          }
        }
      }
    }
    return bets;
  }

  function build39Pick3(cls) {
    if (cls.class_id === '39_p3_cmp_2clique') {
      return { bets: cliquePartitionBets([20, 19], 3), groups: [range(1, 20), range(21, 39)] };
    }
    const baseNs = [[3, 4, 4], [5, 4, 3], [5, 5, 6]];
    const baseDs = [[1, 3, 3], [4, 2, 0], [0, 0, 2]];
    const ns = cls.ns || baseNs;
    const ds = cls.ds || baseDs;
    const built = buildGridGraph(ns, ds, Boolean(cls.complement));
    if (cls.class_id === '39_p3_cmp_ag23') {
      // Adding 1 edge inside cell (1,1) (vertices 16..19, a C_4) yields degree seq (18, 20, 20, 19^36) -> 2,101
      const a = built.adj;
      for (let u = 16; u < 20; u++) {
        for (let w = u + 1; w < 20; w++) {
          if (a[u][w] === 0) {
            a[u][w] = a[w][u] = 1;
            break;
          }
        }
        break;
      }
    }
    const bets = trianglesAndAntiTriangles(built.adj);
    const groups = built.cells.map(function (c) { return range(c.s + 1, c.e); });
    return { bets: bets, groups: groups };
  }

  // --- 49-pick-3 constructions ---
  function kostochkaOnion(comp, dropLast) {
    let m = 0;
    const s = comp.length;
    const lvl = [];
    for (let t = 0; t < s; t++) {
      m += comp[t];
      for (let j = 0; j < comp[t]; j++) lvl.push(t);
    }
    const n = 3 * m - (dropLast ? 1 : 0);
    const outAdj = Array.from({ length: n }, function () { return []; });
    for (let i = 0; i < 3; i++) {
      const j = (i + 1) % 3;
      for (let a = 0; a < m; a++) {
        const u = i * m + a;
        if (u >= n) continue;
        const ta = lvl[a];
        for (let b = 0; b < m; b++) {
          const v = j * m + b;
          if (v >= n) continue;
          const tb = lvl[b];
          if (((s - 1 - Math.min(ta, tb)) & 1) === 0) outAdj[u].push(v);
          else outAdj[v].push(u);
        }
      }
    }
    const partSizes = [m, m, m - (dropLast ? 1 : 0)];
    const bets = [];
    const seen = new Set();
    let off = 0;
    for (let pi = 0; pi < 3; pi++) {
      const ps = partSizes[pi];
      for (let a = off; a < off + ps; a++) {
        for (let b = a + 1; b < off + ps; b++) {
          for (let c = b + 1; c < off + ps; c++) {
            const key = ((a + 1) << 12) | ((b + 1) << 6) | (c + 1);
            if (!seen.has(key)) { seen.add(key); bets.push([a + 1, b + 1, c + 1]); }
          }
        }
      }
      off += ps;
    }
    for (let u = 0; u < n; u++) {
      const nbrs = outAdj[u];
      for (let i1 = 0; i1 < nbrs.length; i1++) {
        const v = nbrs[i1];
        for (let i2 = i1 + 1; i2 < nbrs.length; i2++) {
          const w = nbrs[i2];
          const t = [u + 1, v + 1, w + 1].sort(function (x, y) { return x - y; });
          const key = (t[0] << 12) | (t[1] << 6) | t[2];
          if (!seen.has(key)) { seen.add(key); bets.push(t); }
        }
      }
    }
    bets.sort(compareBets);
    return bets;
  }

  function build49Pick3(cls) {
    if (cls.fam === 'CMP_2C') {
      return { bets: cliquePartitionBets([25, 24], 3), groups: [range(1, 25), range(26, 49)] };
    }
    if (cls.fam === 'A') {
      const t30 = kostochkaOnion(cls.composition || [10], false);
      const k19 = cliquePartitionBets([19], 3).map(function (b) { return [b[0] + 30, b[1] + 30, b[2] + 30]; });
      const bets = t30.concat(k19).sort(compareBets);
      return { bets: bets, groups: [range(1, 10), range(11, 20), range(21, 30), range(31, 49)] };
    }
    if (cls.fam === 'B') {
      const t29 = kostochkaOnion(cls.composition || [10], true);
      const k20 = cliquePartitionBets([20], 3).map(function (b) { return [b[0] + 29, b[1] + 29, b[2] + 29]; });
      const bets = t29.concat(k20).sort(compareBets);
      return { bets: bets, groups: [range(1, 10), range(11, 20), range(21, 29), range(30, 49)] };
    }
    // Family C: Z_5 5-ring
    const sizes = cls.sizes || [10, 10, 10, 10, 9];
    const parts = [];
    let cur = 1;
    for (let i = 0; i < sizes.length; i++) {
      parts.push(range(cur, cur + sizes[i] - 1));
      cur += sizes[i];
    }
    const bets = [];
    for (let i = 0; i < 5; i++) {
      const vi = parts[i];
      const vj = parts[(i + 1) % 5];
      for (let a = 0; a < vi.length; a++) {
        for (let b = a + 1; b < vi.length; b++) {
          for (let c = b + 1; c < vi.length; c++) {
            bets.push([vi[a], vi[b], vi[c]]);
          }
        }
      }
      for (let a = 0; a < vi.length; a++) {
        const va = vi[a];
        for (let b = 0; b < vj.length; b++) {
          const vb = vj[b];
          for (let c = b + 1; c < vj.length; c++) {
            const vc = vj[c];
            const t = [va, vb, vc].sort(function (x, y) { return x - y; });
            bets.push(t);
          }
        }
      }
    }
    bets.sort(compareBets);
    return { bets: bets, groups: parts };
  }

  // --- 39-pick-4: Giraud/Sidorenko parity 4-graph from H_20 ---
  function giraudSidorenkoBets(A) {
    const n = A.length;
    const m = A[0].length;
    const bets = [];
    // E40
    for (let a = 1; a <= n; a++) {
      for (let b = a + 1; b <= n; b++) {
        for (let c = b + 1; c <= n; c++) {
          for (let d = c + 1; d <= n; d++) bets.push([a, b, c, d]);
        }
      }
    }
    // E04
    for (let a = n + 1; a <= n + m; a++) {
      for (let b = a + 1; b <= n + m; b++) {
        for (let c = b + 1; c <= n + m; c++) {
          for (let d = c + 1; d <= n + m; d++) bets.push([a, b, c, d]);
        }
      }
    }
    // E22
    const ones = [];
    const zeros = [];
    for (let i = 0; i < n; i++) {
      const ri = A[i];
      for (let j = i + 1; j < n; j++) {
        const rj = A[j];
        ones.length = 0;
        zeros.length = 0;
        for (let k = 0; k < m; k++) {
          if ((ri[k] ^ rj[k]) === 1) ones.push(n + k + 1);
          else zeros.push(n + k + 1);
        }
        const bi = i + 1;
        const bj = j + 1;
        for (let p = 0; p < ones.length; p++) {
          for (let q = p + 1; q < ones.length; q++) {
            bets.push([bi, bj, ones[p], ones[q]]);
          }
        }
        for (let p = 0; p < zeros.length; p++) {
          for (let q = p + 1; q < zeros.length; q++) {
            bets.push([bi, bj, zeros[p], zeros[q]]);
          }
        }
      }
    }
    bets.sort(compareBets);
    return bets;
  }

  function build39Pick4(cls) {
    const hc = cls.hall_class || 'hall_1_paley';
    const dropRow = cls.drop_row || 0;
    const B = decodeHexMatrix(H20_HEX[hc], 20);
    const A = [];
    for (let r = 0; r < 20; r++) {
      if (r !== dropRow) A.push(B[r]);
    }
    const bets = giraudSidorenkoBets(A);
    return {
      bets: bets,
      groups: [range(1, 19), range(20, 39)],
      matrix: A,
      hall_class: hc
    };
  }

  // --- 49-pick-4: Sidorenko (2021) AG(3,2) = F_2^3 14-plane expansion ---
  function ag32PointsAndPlanes() {
    const pts = [];
    for (let x = 0; x < 2; x++) {
      for (let y = 0; y < 2; y++) {
        for (let z = 0; z < 2; z++) pts.push([x, y, z]);
      }
    }
    const planes = [];
    for (let ai = 1; ai < pts.length; ai++) {
      const a = pts[ai];
      for (let b = 0; b < 2; b++) {
        const pl = [];
        for (let pi = 0; pi < pts.length; pi++) {
          const p = pts[pi];
          if ((a[0] * p[0] + a[1] * p[1] + a[2] * p[2]) % 2 === b) pl.push(pi);
        }
        planes.push(pl);
      }
    }
    return { pts: pts, planes: planes };
  }

  const AG32 = ag32PointsAndPlanes();

  function tripleParityCounts(n) {
    const a = Math.floor(n / 2);
    const b = n - a;
    const even = c2(a) * b + c3(b);
    const odd = a * c2(b) + c3(a);
    return [even, odd];
  }

  function c2(n) { return n < 2 ? 0 : (n * (n - 1)) / 2; }
  function c3(n) { return n < 3 ? 0 : (n * (n - 1) * (n - 2)) / 6; }

  function sidorenkoExpansionBets(hyperedges, weights, planeChoices) {
    const m = weights.length;
    const groups = [];
    let cur = 1;
    for (let i = 0; i < m; i++) {
      groups.push(range(cur, cur + weights[i] - 1));
      cur += weights[i];
    }
    const bets = [];
    // 1. E1111
    for (let hi = 0; hi < hyperedges.length; hi++) {
      const he = hyperedges[hi];
      const g0 = groups[he[0]], g1 = groups[he[1]], g2 = groups[he[2]], g3 = groups[he[3]];
      for (let i0 = 0; i0 < g0.length; i0++) {
        for (let i1 = 0; i1 < g1.length; i1++) {
          for (let i2 = 0; i2 < g2.length; i2++) {
            for (let i3 = 0; i3 < g3.length; i3++) {
              bets.push([g0[i0], g1[i1], g2[i2], g3[i3]].sort(numAsc));
            }
          }
        }
      }
    }
    // 2. E22
    for (let i = 0; i < m; i++) {
      const gi = groups[i];
      for (let j = i + 1; j < m; j++) {
        const gj = groups[j];
        for (let a = 0; a < gi.length; a++) {
          for (let b = a + 1; b < gi.length; b++) {
            for (let c = 0; c < gj.length; c++) {
              for (let d = c + 1; d < gj.length; d++) {
                bets.push([gi[a], gi[b], gj[c], gj[d]].sort(numAsc));
              }
            }
          }
        }
      }
    }
    // 3. E31 and Ew
    for (let w = 0; w < m; w++) {
      const gw = groups[w];
      const nw = gw.length;
      const A = SMALL_T_N_5_4[nw];
      const xSize = A.length;
      const xSet = new Set(gw.slice(0, xSize));

      const localEw = giraudSidorenkoBets(A);
      for (let ei = 0; ei < localEw.length; ei++) {
        const e = localEw[ei];
        bets.push([gw[e[0] - 1], gw[e[1] - 1], gw[e[2] - 1], gw[e[3] - 1]].sort(numAsc));
      }

      const ch = planeChoices[w];
      const ext0 = [];
      const ext1 = [];
      ch[0].slice().sort(numAsc).forEach(function (u) {
        groups[u].forEach(function (v) { ext0.push(v); });
      });
      ch[1].slice().sort(numAsc).forEach(function (u) {
        groups[u].forEach(function (v) { ext1.push(v); });
      });
      for (let a = 0; a < nw; a++) {
        for (let b = a + 1; b < nw; b++) {
          for (let c = b + 1; c < nw; c++) {
            const va = gw[a], vb = gw[b], vc = gw[c];
            const parity = ((xSet.has(va) ? 1 : 0) + (xSet.has(vb) ? 1 : 0) + (xSet.has(vc) ? 1 : 0)) & 1;
            const ext = parity === 0 ? ext0 : ext1;
            for (let di = 0; di < ext.length; di++) {
              bets.push([va, vb, vc, ext[di]].sort(numAsc));
            }
          }
        }
      }
    }
    bets.sort(compareBets);
    return { bets: bets, groups: groups };
  }

  function build49Pick4(cls) {
    const mode = cls.mode || 'ag32_opt';
    if (mode === 'ex34') {
      const ex33Edges = [
        [0, 1, 2, 3], [4, 5, 6, 7], [0, 1, 4, 5], [2, 3, 6, 7], [0, 1, 6, 7], [2, 3, 4, 5], [0, 2, 4, 6],
        [1, 3, 5, 7], [0, 2, 5, 7], [1, 3, 4, 6], [0, 3, 4, 7], [1, 2, 5, 6], [0, 3, 5, 6], [1, 2, 4, 7]
      ];
      const ex34Choices = [
        [[4, 5, 6, 7], [2, 3, 6, 7]],
        [[4, 5, 6, 7], [2, 3, 6, 7]],
        [[4, 5, 6, 7], [0, 1, 6, 7]],
        [[4, 5, 6, 7], [0, 1, 6, 7]],
        [[2, 3, 6, 7], [0, 1, 6, 7]],
        [[2, 3, 6, 7], [0, 1, 6, 7]],
        [[1, 3, 5, 7], [0, 2, 5, 7]],
        [[1, 2, 5, 6], [0, 3, 5, 6]]
      ];
      const ws = [6, 6, 7, 7, 7, 6, 5, 5];
      const res = sidorenkoExpansionBets(ex33Edges, ws, ex34Choices);
      res.weights = ws;
      res.planes = ex33Edges;
      res.points = AG32.pts;
      res.breakdown = { E1111: 19539, E22: 7020, E31: 4215, Ew: 34 };
      return res;
    }
    if (mode === 'sym_30874') {
      const ws = [7, 6, 6, 6, 6, 6, 6, 6];
      const chosen = [];
      for (let w = 0; w < 8; w++) {
        if (w === 0 || w === 7) {
          const av = [];
          for (let i = 0; i < 14; i++) {
            const pl = AG32.planes[i];
            if (pl.indexOf(0) === -1 && pl.indexOf(w) === -1) av.push(pl);
          }
          chosen.push([av[0], av[1]]);
        } else {
          const inc = [];
          const av = [];
          for (let i = 0; i < 14; i++) {
            const pl = AG32.planes[i];
            if (pl.indexOf(0) !== -1 && pl.indexOf(w) === -1) inc.push(pl);
            if (pl.indexOf(0) === -1 && pl.indexOf(w) === -1) av.push(pl);
          }
          chosen.push([inc[0], av[0]]);
        }
      }
      const res = sidorenkoExpansionBets(AG32.planes, ws, chosen);
      res.weights = ws;
      res.planes = AG32.planes;
      res.points = AG32.pts;
      return res;
    }
    if (mode === 'fano') {
      const fanoLines = [[0, 1, 3], [1, 2, 4], [2, 3, 5], [3, 4, 6], [4, 5, 0], [5, 6, 1], [6, 0, 2]];
      const fano4 = fanoLines.map(function (l) {
        const out = [];
        for (let i = 0; i < 7; i++) if (l.indexOf(i) === -1) out.push(i);
        return out;
      });
      const ws = [7, 7, 7, 7, 7, 7, 7];
      const chosen = [];
      for (let w = 0; w < 7; w++) {
        const av = fanoLines.filter(function (l) { return l.indexOf(w) === -1; });
        chosen.push([av[0], av[1]]);
      }
      const res = sidorenkoExpansionBets(fano4, ws, chosen);
      res.weights = ws;
      res.planes = fano4;
      return res;
    }
    // Optimal AG(3,2) [6, 5, 6, 6, 6, 6, 7, 7]
    const ws = cls.weights || [6, 5, 6, 6, 6, 6, 7, 7];
    const chosen = [];
    const chosenIndices = [];
    let e31 = 0;
    for (let w = 0; w < 8; w++) {
      const nonInc = [];
      for (let i = 0; i < 14; i++) {
        const pl = AG32.planes[i];
        if (pl.indexOf(w) === -1) {
          let sum = 0;
          for (let j = 0; j < pl.length; j++) sum += ws[pl[j]];
          nonInc.push({ sum: sum, idx: i, pl: pl });
        }
      }
      nonInc.sort(function (a, b) { return a.sum !== b.sum ? a.sum - b.sum : a.idx - b.idx; });
      const evod = tripleParityCounts(ws[w]);
      if (evod[0] >= evod[1]) {
        e31 += evod[0] * nonInc[0].sum + evod[1] * nonInc[1].sum;
        chosen.push([nonInc[0].pl, nonInc[1].pl]);
        chosenIndices.push([nonInc[0].idx, nonInc[1].idx]);
      } else {
        e31 += evod[1] * nonInc[0].sum + evod[0] * nonInc[1].sum;
        chosen.push([nonInc[1].pl, nonInc[0].pl]);
        chosenIndices.push([nonInc[1].idx, nonInc[0].idx]);
      }
    }
    const res = sidorenkoExpansionBets(AG32.planes, ws, chosen);
    res.weights = ws;
    res.planes = AG32.planes;
    res.points = AG32.pts;
    res.planeChoices = chosenIndices;
    res.breakdown = { E1111: 19542, E22: 7011, E31: e31, Ew: 30 };
    return res;
  }

  function range(a, b) {
    const out = [];
    for (let i = a; i <= b; i++) out.push(i);
    return out;
  }

  function numAsc(a, b) { return a - b; }

  // ---------------------------------------------------------------------------
  // High-level generate API
  // ---------------------------------------------------------------------------
  function generateSolution(game, pick, classId, opts) {
    const options = opts || {};
    const key = game + '_' + pick;
    const entry = CATALOG[key];
    if (!entry) throw new Error('Unknown game/pick: ' + key);
    let cls = entry.classes[0];
    if (classId) {
      const found = entry.classes.find(function (c) { return c.class_id === classId; });
      if (found) cls = found;
    }

    let result;
    if (pick === 2) {
      if (options.index !== undefined && options.index !== null && options.index !== '') {
        const un = unrankPick2(game, options.index);
        result = { bets: un.bets, groups: un.blocks, index: String(options.index) };
      } else {
        const sizes = game === 39 ? [10, 10, 10, 9] : [10, 10, 10, 10, 9];
        const blocks = [];
        let cur = 1;
        sizes.forEach(function (s) { blocks.push(range(cur, cur + s - 1)); cur += s; });
        result = { bets: partitionToBets(blocks), groups: blocks, index: null };
      }
    } else if (game === 39 && pick === 3) {
      result = build39Pick3(cls);
    } else if (game === 49 && pick === 3) {
      result = build49Pick3(cls);
    } else if (game === 39 && pick === 4) {
      result = build39Pick4(cls);
    } else if (game === 49 && pick === 4) {
      result = build49Pick4(cls);
    }

    // Optional Lehmer permutation unranking for pick-3 / pick-4
    let perm = null;
    if (pick !== 2 && options.index !== undefined && options.index !== null && options.index !== '') {
      perm = unrankPermutation(game, options.index);
      result.bets = applyPermutation(result.bets, perm);
      if (result.groups) {
        result.groups = result.groups.map(function (g) {
          return g.map(function (x) { return perm[x - 1]; }).sort(numAsc);
        });
      }
      result.index = String(options.index);
    } else if (options.shuffle) {
      perm = randomPermutation(game, options.seed);
      result.bets = applyPermutation(result.bets, perm);
      if (result.groups) {
        result.groups = result.groups.map(function (g) {
          return g.map(function (x) { return perm[x - 1]; }).sort(numAsc);
        });
      }
      result.shuffled = true;
      result.seed = options.seed !== undefined ? String(options.seed) : 'random';
      result.index = null;
    }

    result.game = game;
    result.pick = pick;
    result.class_id = cls.class_id;
    result.class_info = cls;
    result.perm = perm;
    return result;
  }

  // ---------------------------------------------------------------------------
  // Economics, Taxes & Draw Evaluation
  // ---------------------------------------------------------------------------
  function netPrizePerBet(grossPrize, cashPayout) {
    if (grossPrize <= OFFICIAL_RULES.tax_threshold_ntd) {
      return {
        gross_prize: grossPrize, taxable: false,
        income_tax: 0, stamp_duty: 0, net_prize: grossPrize
      };
    }
    const incomeTax = Math.round(grossPrize * OFFICIAL_RULES.income_tax_rate);
    const stampDuty = cashPayout ? Math.round(grossPrize * OFFICIAL_RULES.cash_stamp_duty_rate) : 0;
    return {
      gross_prize: grossPrize, taxable: true,
      income_tax: incomeTax, stamp_duty: stampDuty,
      net_prize: grossPrize - incomeTax - stampDuty
    };
  }

  function computeEconomics(game, pick, numBets, histogram) {
    const entry = CATALOG[game + '_' + pick];
    const v = game;
    const p = entry.draw_size;
    const k = pick;
    const gross = entry.gross_prize;
    const cashTax = netPrizePerBet(gross, true);
    const checkTax = netPrizePerBet(gross, false);
    const totalCost = numBets * OFFICIAL_RULES.bet_cost_ntd;
    const totalDraws = Number(combBig(v, p));
    const expectedHits = numBets * Number(combBig(v - k, p - k)) / totalDraws;
    const evGross = expectedHits * gross;
    const evCash = expectedHits * cashTax.net_prize;
    const evCheck = expectedHits * checkTax.net_prize;
    const beGross = Math.ceil(totalCost / gross);
    const beCash = Math.ceil(totalCost / cashTax.net_prize);
    const beCheck = Math.ceil(totalCost / checkTax.net_prize);

    const out = {
      bet_cost: OFFICIAL_RULES.bet_cost_ntd,
      num_bets: numBets,
      total_cost: totalCost,
      total_draws: totalDraws,
      gross_prize: gross,
      cash_payout: cashTax,
      check_payout: checkTax,
      expected_hits: expectedHits,
      ev_gross: evGross,
      ev_net_cash: evCash,
      ev_net_check: evCheck,
      rtp_gross: evGross / totalCost,
      rtp_net_cash: evCash / totalCost,
      rtp_net_check: evCheck / totalCost,
      break_even_hits_gross: beGross,
      break_even_hits_cash: beCash,
      break_even_hits_check: beCheck
    };
    if (histogram) {
      let beDrawsCash = 0, beDrawsCheck = 0, beDrawsGross = 0;
      let minH = Infinity, maxH = -1;
      Object.keys(histogram).forEach(function (hk) {
        const h = parseInt(hk, 10);
        const cnt = histogram[hk];
        if (h < minH) minH = h;
        if (h > maxH) maxH = h;
        if (h >= beGross) beDrawsGross += cnt;
        if (h >= beCash) beDrawsCash += cnt;
        if (h >= beCheck) beDrawsCheck += cnt;
      });
      out.min_hits = minH;
      out.max_hits = maxH;
      out.break_even_draws_cash = beDrawsCash;
      out.break_even_prob_cash = beDrawsCash / totalDraws;
      out.break_even_prob_check = beDrawsCheck / totalDraws;
      out.break_even_prob_gross = beDrawsGross / totalDraws;
    }
    return out;
  }

  function evaluateDraw(game, pick, bets, drawNumbers) {
    const entry = CATALOG[game + '_' + pick];
    const drawSet = new Uint8Array(game + 1);
    for (let i = 0; i < drawNumbers.length; i++) drawSet[drawNumbers[i]] = 1;
    const winners = [];
    for (let i = 0; i < bets.length; i++) {
      const b = bets[i];
      let ok = true;
      for (let j = 0; j < b.length; j++) {
        if (!drawSet[b[j]]) { ok = false; break; }
      }
      if (ok) winners.push(b);
    }
    const hits = winners.length;
    const totalCost = bets.length * OFFICIAL_RULES.bet_cost_ntd;
    const cashTax = netPrizePerBet(entry.gross_prize, true);
    const checkTax = netPrizePerBet(entry.gross_prize, false);
    const grossTotal = hits * entry.gross_prize;
    const cashNetTotal = hits * cashTax.net_prize;
    const checkNetTotal = hits * checkTax.net_prize;
    return {
      draw: drawNumbers.slice().sort(numAsc),
      hits: hits,
      winners: winners,
      total_bets: bets.length,
      total_cost: totalCost,
      gross_per_bet: entry.gross_prize,
      cash_tax_per_bet: cashTax,
      check_tax_per_bet: checkTax,
      gross_payout: grossTotal,
      cash_income_tax: hits * cashTax.income_tax,
      cash_stamp_duty: hits * cashTax.stamp_duty,
      cash_net_payout: cashNetTotal,
      check_net_payout: checkNetTotal,
      cash_profit: cashNetTotal - totalCost,
      check_profit: checkNetTotal - totalCost
    };
  }

  // ---------------------------------------------------------------------------
  // Exporters (CSV, JSON, Printable TXT, System-Bet Slips)
  // ---------------------------------------------------------------------------
  function pad2(n) { return n < 10 ? '0' + n : String(n); }

  function formatCSV(bets, pick) {
    const header = [];
    for (let i = 1; i <= pick; i++) header.push('b' + i);
    const lines = [header.join(',')];
    for (let i = 0; i < bets.length; i++) lines.push(bets[i].join(','));
    return lines.join('\n') + '\n';
  }

  function formatJSON(solution) {
    return JSON.stringify({
      game: solution.game,
      pick: solution.pick,
      draw_size: solution.game === 39 ? 5 : 6,
      class_id: solution.class_id,
      index: solution.index !== undefined ? solution.index : null,
      num_bets: solution.bets.length,
      cost_ntd: solution.bets.length * OFFICIAL_RULES.bet_cost_ntd,
      groups: solution.groups || null,
      bets: solution.bets
    }, null, 2);
  }

  function formatTXT(solution) {
    const lines = [
      '# twlottopick — ' + solution.game + ' 樂合彩 pick-' + solution.pick,
      '# Class: ' + solution.class_id + ' | Bets: ' + solution.bets.length + ' | Cost: NT$' + (solution.bets.length * 25).toLocaleString()
    ];
    if (solution.pick === 2 && solution.groups) {
      lines.push('#');
      lines.push('# Taiwan Lottery System-Bet Slips (系統包牌):');
      solution.groups.forEach(function (blk, idx) {
        const c = (blk.length * (blk.length - 1)) / 2;
        lines.push('#   Slip ' + (idx + 1) + ' (' + blk.length + ' balls -> ' + c + ' bets, NT$' + (c * 25).toLocaleString() + '): ' + blk.map(pad2).join(' '));
      });
    }
    lines.push('#');
    for (let i = 0; i < solution.bets.length; i++) {
      lines.push(String(i + 1).padStart(5, ' ') + ': ' + solution.bets[i].map(pad2).join(' '));
    }
    return lines.join('\n') + '\n';
  }

  return {
    OFFICIAL_RULES: OFFICIAL_RULES,
    EXTERNAL_BENCHMARKS: EXTERNAL_BENCHMARKS,
    HADAMARD_H20_CLASSES: HADAMARD_H20_CLASSES,
    H20_HEX: H20_HEX,
    SMALL_T_N_5_4: SMALL_T_N_5_4,
    CATALOG: CATALOG,
    AG32: AG32,
    TOTAL_39_PICK_2: TOTAL_39_PICK_2,
    TOTAL_49_PICK_2: TOTAL_49_PICK_2,
    factorial: factorial,
    combBig: combBig,
    countUnorderedPartitions: countUnorderedPartitions,
    unrankPartition: unrankPartition,
    unrankPick2: unrankPick2,
    unrankPermutation: unrankPermutation,
    randomPermutation: randomPermutation,
    applyPermutation: applyPermutation,
    generateSolution: generateSolution,
    netPrizePerBet: netPrizePerBet,
    computeEconomics: computeEconomics,
    evaluateDraw: evaluateDraw,
    formatCSV: formatCSV,
    formatJSON: formatJSON,
    formatTXT: formatTXT,
    pad2: pad2
  };
}));
