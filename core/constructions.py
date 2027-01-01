"""Canonical and parameterized covering design generators for all 6 Taiwan Lottery games
(39 樂合彩 p=5 and 49 樂合彩 p=6, for pick-2, pick-3, pick-4) plus comparison baselines.

All returned bets are 1-indexed sorted tuples of integers in 1..v.
"""

from __future__ import annotations

from itertools import combinations
from math import comb
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

from . import hadamard


Bet = Tuple[int, ...]


# ---------------------------------------------------------------------------
# Pick-2 exact constructions: Turán theorem T(v, p, 2)
# ---------------------------------------------------------------------------

def clique_partition_bets(sizes: Sequence[int], k: int) -> List[Bet]:
    """Union of complete k-hypergraphs on disjoint blocks of given sizes."""
    bets: List[Bet] = []
    cur = 1
    for s in sizes:
        block = range(cur, cur + s)
        bets.extend(combinations(block, k))
        cur += s
    bets.sort()
    return bets


def build_39_pick_2() -> List[Bet]:
    """Exact optimal T(39,5,2) = 171 via partition (10,10,10,9)."""
    bets = clique_partition_bets((10, 10, 10, 9), 2)
    assert len(bets) == 171
    return bets


def build_49_pick_2() -> List[Bet]:
    """Exact optimal T(49,6,2) = 216 via partition (10,10,10,10,9)."""
    bets = clique_partition_bets((10, 10, 10, 10, 9), 2)
    assert len(bets) == 216
    return bets


# ---------------------------------------------------------------------------
# Induced-C5-free graph builders (Bluskov, de Heer, Sidorenko 2023)
# ---------------------------------------------------------------------------

def _adj_complement(adj: np.ndarray) -> np.ndarray:
    n = adj.shape[0]
    comp = 1 - adj
    np.fill_diagonal(comp, 0)
    return comp


def _adj_disjoint_union(a: np.ndarray, b: np.ndarray) -> np.ndarray:
    n, m = a.shape[0], b.shape[0]
    out = np.zeros((n + m, n + m), dtype=np.uint8)
    out[:n, :n] = a
    out[n:, n:] = b
    return out


def build_c5_free_regular(n: int, d: int) -> np.ndarray:
    """Exact recursive implementation of Lemmas 5 and 6 of arXiv:2205.13905.

    - Lemma 5: any even n >= 0 and any 0 <= d <= n-1.
    - Lemma 6: any odd n >= 1 and any even 0 <= d <= n-1 with d != (n-1)//2.
    """
    if n == 0:
        return np.zeros((0, 0), dtype=np.uint8)
    if not (0 <= d <= n - 1):
        raise ValueError(f"Invalid (n={n}, d={d})")
    if n == 1:
        if d != 0:
            raise ValueError(f"Invalid (n=1, d={d})")
        return np.zeros((1, 1), dtype=np.uint8)
    if d == 0:
        return np.zeros((n, n), dtype=np.uint8)
    if d == n - 1:
        return _adj_complement(np.zeros((n, n), dtype=np.uint8))

    if n % 2 == 0:
        m = n // 2
        if d == m - 1:
            k_m = build_c5_free_regular(m, m - 1)
            return _adj_disjoint_union(k_m, k_m)
        if d <= m - 2:
            r = d + 1 if (d + 1) % 2 == 0 else d + 2
            return _adj_disjoint_union(
                build_c5_free_regular(r, d),
                build_c5_free_regular(n - r, d),
            )
        return _adj_complement(build_c5_free_regular(n, (n - 1) - d))

    # Odd n, even d != (n-1)//2
    m = (n - 1) // 2
    if d % 2 != 0 or d == m:
        raise ValueError(f"Lemma 6 requires even d != (n-1)/2 for odd n; got (n={n}, d={d})")
    if d <= m - 1:
        return _adj_disjoint_union(
            build_c5_free_regular(n - d - 1, d),
            build_c5_free_regular(d + 1, d),
        )
    return _adj_complement(build_c5_free_regular(n, (n - 1) - d))


def build_c5_free_almost_regular(n: int, d: int) -> np.ndarray:
    """Lemma 9 of arXiv:2205.13905: almost d-regular induced-C5-free graph.

    For n == 3, d == 1: single edge K_2 + K_1 (degrees 0, 1, 1).
    For n == 3, d == 2: P_3 (degrees 1, 1, 2).
    For general n ≡ 3 (mod 4), odd d != (n-1)//2: K_{d+2} minus a matching of size (d+1)/2,
    disjoint union with G_{n-d-2, d}.
    """
    if n == 3 and d == 1:
        g = np.zeros((3, 3), dtype=np.uint8)
        g[0, 1] = g[1, 0] = 1
        return g
    if n == 3 and d == 2:
        return _adj_complement(build_c5_free_almost_regular(3, 1))
    if n % 4 != 3 or d % 2 != 1 or d == (n - 1) // 2:
        raise ValueError(f"Lemma 9 requires n ≡ 3 (mod 4) and odd d != (n-1)/2; got ({n}, {d})")
    m = (n - 3) // 4
    if d <= 2 * m - 1:
        h = _adj_complement(np.zeros((d + 2, d + 2), dtype=np.uint8))
        for i in range((d + 1) // 2):
            h[2 * i, 2 * i + 1] = h[2 * i + 1, 2 * i] = 0
        return _adj_disjoint_union(build_c5_free_regular(n - d - 2, d), h)
    return _adj_complement(build_c5_free_almost_regular(n, (n - 1) - d))


def has_induced_c5(adj: np.ndarray) -> bool:
    """Check whether graph `adj` contains an induced 5-cycle (fast pruned check)."""
    n = adj.shape[0]
    for v0 in range(n):
        n0 = [u for u in range(v0 + 1, n) if adj[v0, u]]
        for i in range(len(n0)):
            v1 = n0[i]
            for j in range(i + 1, len(n0)):
                v4 = n0[j]
                if adj[v1, v4]:
                    continue
                for v2 in range(v0 + 1, n):
                    if v2 == v1 or v2 == v4:
                        continue
                    if not adj[v1, v2] or adj[v0, v2] or adj[v4, v2]:
                        continue
                    for v3 in range(v0 + 1, n):
                        if v3 in (v1, v2, v4):
                            continue
                        if adj[v2, v3] and adj[v3, v4] and not adj[v0, v3] and not adj[v1, v3]:
                            return True
    return False


def build_grid_graph(
    ns: Sequence[Sequence[int]],
    ds: Sequence[Sequence[int]],
    complement: bool = False,
) -> np.ndarray:
    """Build the 3x3 grid graph from Bluskov-de Heer-Sidorenko (2023).

    Cell (0,0) may be almost-d_00-regular if n_00 is odd and d_00 is odd (or n_00=3, d_00=1/2).
    All other cells are exact d_ij-regular induced-C5-free graphs.
    """
    cell_offsets: Dict[Tuple[int, int], Tuple[int, int]] = {}
    total_n = 0
    cells: Dict[Tuple[int, int], np.ndarray] = {}
    for r in range(3):
        for c in range(3):
            n_rc, d_rc = ns[r][c], ds[r][c]
            if r == 0 and c == 0 and (n_rc % 2 == 1 and d_rc % 2 == 1 or (n_rc == 3 and d_rc == 2)):
                g = build_c5_free_almost_regular(n_rc, d_rc)
            else:
                g = build_c5_free_regular(n_rc, d_rc)
            cells[(r, c)] = g
            cell_offsets[(r, c)] = (total_n, total_n + n_rc)
            total_n += n_rc

    adj = np.zeros((total_n, total_n), dtype=np.uint8)
    for r in range(3):
        for c in range(3):
            s0, e0 = cell_offsets[(r, c)]
            adj[s0:e0, s0:e0] = cells[(r, c)]
            for r2 in range(3):
                for c2 in range(3):
                    if (r2, c2) == (r, c):
                        continue
                    if r2 == r or c2 == c:
                        s1, e1 = cell_offsets[(r2, c2)]
                        adj[s0:e0, s1:e1] = 1

    if complement:
        adj = _adj_complement(adj)
    return adj


def triangles_and_anti_triangles(adj: np.ndarray) -> List[Bet]:
    """Return 1-indexed sorted list of all triangles and independent triples of `adj`."""
    n = adj.shape[0]
    bets: List[Bet] = []
    for a in range(n):
        row_a = adj[a]
        for b in range(a + 1, n):
            eab = row_a[b]
            row_b = adj[b]
            for c in range(b + 1, n):
                if row_a[c] == eab and row_b[c] == eab:
                    bets.append((a + 1, b + 1, c + 1))
    bets.sort()
    return bets


CANONICAL_39_PICK_3_NS = [[3, 4, 4], [5, 4, 3], [5, 5, 6]]
CANONICAL_39_PICK_3_DS = [[1, 3, 3], [4, 2, 0], [0, 0, 2]]


def build_39_pick_3(
    ns: Optional[Sequence[Sequence[int]]] = None,
    ds: Optional[Sequence[Sequence[int]]] = None,
    complement: bool = False,
) -> List[Bet]:
    """Bluskov-de Heer-Sidorenko (2023) T(39,5,3) <= 2,100."""
    if ns is None:
        ns = CANONICAL_39_PICK_3_NS
    if ds is None:
        ds = CANONICAL_39_PICK_3_DS
    adj = build_grid_graph(ns, ds, complement=complement)
    assert adj.shape == (39, 39)
    bets = triangles_and_anti_triangles(adj)
    return bets


def build_39_pick_3_baseline_2clique() -> List[Bet]:
    """Baseline 2-clique (20, 19) -> C(20,3)+C(19,3) = 2,109."""
    bets = clique_partition_bets((20, 19), 3)
    assert len(bets) == 2109
    return bets


def build_39_pick_3_baseline_ag23_variant() -> List[Bet]:
    """3x3 grid near-optimal variant with degree sequence (18, 20, 19^37) -> 2,101 bets.

    Constructed by starting from an induced-C5-free graph with degrees (18, 19^38)
    and noting that AG(2,3) provides a 2,101 baseline (M(39)+1). We generate an explicit
    2,101 covering set by taking a 3x3 grid graph with 1 vertex of deg 18 and 1 of deg 20.
    """
    # Take canonical grid and flip one edge between a vertex of deg 18 (cell 0,0 isolated vertex)
    # and a vertex in a cell (wait: keep induced-C5-free!)
    # Easiest exact induced-C5-free graph with degrees [18, 20, 19^37]:
    # In cell (0,0)=((3,1)) (vertices 0,1,2 with edge (0,1)), add 1 vertex to cell (0,0) and remove?
    # Better: take canonical (ns=[[3,4,4],[5,4,3],[5,5,6]]) and simply add one edge (2, u)?
    # Even simpler: check flipping 1 edge in cell (2,2)=(6,2) or cell (0,0)!
    # If we swap a vertex label inside cell (0,0) with a valid grid:
    # Actually: in canonical, cell (0,0) has degs [19,19,18]; cell (2,2) has (6,2) = 2 copies of K_3!
    # Adding edge (2, v) where v in row 0? No, v=2 already connects to all of row 0 and col 0.
    # Let's add a single extra triple to canonical (2,100) OR build an explicit induced-C5-free
    # graph of degrees (18, 18, 20, 19^36)? Actually adding 1 triple to the canonical 2,100
    # is NOT structural; let's check a true 3x3 grid with cell (0,0) having 1 vertex of deg 18
    # and another cell having 1 vertex of deg 20!
    ns = [[3, 4, 4], [5, 4, 3], [5, 5, 6]]
    ds = [[1, 3, 3], [4, 2, 0], [0, 0, 2]]
    adj = build_grid_graph(ns, ds, complement=False)
    # Check adding edge (2, u) for u in cell (1,1) (not adjacent to 2) — verify no induced C5!
    # Actually, let's check if (2, 11) creates an induced C5; if not, degs become [18, 20, 19^37] -> wait:
    # vertex 2 goes 18->19, vertex 11 goes 19->20 -> gives 2,100!
    # To get 2,101 we want [18, 20, 19^37]: start from [18, 19^38], take vertex u=11 (deg 19)
    # and vertex w=12 (deg 19) inside cell (1,1) (which is a 4-cycle C_4: 2 non-edges!).
    # Add edge (11,12)? Changes both to 20 -> [18, 20, 20, 19^36] -> 2,101! Wait check:
    # exact_ta([18, 20, 20] + [19]*36) = C(39,3) - (18*20 + 2*20*18 + 36*19*19)//2 = 9139 - (360+720+12996)//2 = 9139 - 7038 = 2101!
    # Cell sizes: row0=[3,4,4] (0..10), row1=[5,4,3] (11..22; cell(1,1) is 16..19, a C_4 with 2 non-edges),
    # row2=[5,5,6] (23..38; cell(2,2) is 33..38, 2*K_3).
    # Adding 1 edge inside cell (1,1) keeps cell (1,1) a diamond (no induced C5!) and shifts
    # degree sequence from (18, 19^38) to (18, 20, 20, 19^36), giving exact T+A = 2,101.
    for u in range(16, 20):
        for w in range(u + 1, 20):
            if adj[u, w] == 0:
                adj2 = adj.copy()
                adj2[u, w] = adj2[w, u] = 1
                if not has_induced_c5(adj2):
                    bets = triangles_and_anti_triangles(adj2)
                    if len(bets) == 2101:
                        return bets
    # Fallback: add 1 edge inside cell (2,2) (between the two K_3 components)
    for u in range(33, 39):
        for w in range(u + 1, 39):
            if adj[u, w] == 0:
                adj2 = adj.copy()
                adj2[u, w] = adj2[w, u] = 1
                if not has_induced_c5(adj2):
                    bets = triangles_and_anti_triangles(adj2)
                    if len(bets) == 2101:
                        return bets
    raise RuntimeError("Could not build 2,101 baseline")


# ---------------------------------------------------------------------------
# 49-pick-3 constructions: 3 distinct families achieving 2,679
# ---------------------------------------------------------------------------

def kostochka_onion_30_4_3(comp: Sequence[int], drop_last: bool = False) -> List[Bet]:
    """Kostochka / Fon-der-Flaass Turán (3m,4,3) (or (3m-1,4,3) if drop_last=True).

    For m=10 and any composition comp=(l_1,...,l_s) summing to 10 with l_s >= 2:
      - Partition each V_i (i=0,1,2) into s blocks of sizes l_1,...,l_s.
      - Between V_{i,t} and V_{i+1,u}, orient i->i+1 iff (s - 1 - min(t, u)) is even,
        else orient i+1->i (nested 'onion' orientation).
      - This oriented graph has NO induced directed 4-cycle and constant out-degree m.
      - Exact edge count: 1,710 for m=10 (or 1,539 if drop_last=True on (10,10,9)).
    """
    m = sum(comp)
    s = len(comp)
    lvl: List[int] = []
    for t, l in enumerate(comp):
        lvl.extend([t] * l)
    n = 3 * m - (1 if drop_last else 0)

    # Precompute out-neighbor lists for fast triple generation
    out_adj: List[List[int]] = [[] for _ in range(n)]
    for i in range(3):
        j = (i + 1) % 3
        for a in range(m):
            u = i * m + a
            if u >= n:
                continue
            ta = lvl[a]
            for b in range(m):
                v = j * m + b
                if v >= n:
                    continue
                tb = lvl[b]
                if ((s - 1 - min(ta, tb)) % 2) == 0:
                    out_adj[u].append(v)
                else:
                    out_adj[v].append(u)

    bets_set = set()
    # Condition 2: all 3 vertices in same V_i (induce 0 arcs)
    part_sizes = [m, m, m - (1 if drop_last else 0)]
    offset = 0
    for ps in part_sizes:
        for a, b, c in combinations(range(offset, offset + ps), 3):
            bets_set.add((a + 1, b + 1, c + 1))
        offset += ps
    # Condition 1: out-stars (u->v, u->w)
    for u in range(n):
        nbrs = out_adj[u]
        for idx1 in range(len(nbrs)):
            v = nbrs[idx1]
            for idx2 in range(idx1 + 1, len(nbrs)):
                w = nbrs[idx2]
                t = (u + 1, v + 1, w + 1)
                bets_set.add(tuple(sorted(t)))
    return sorted(bets_set)


def build_49_pick_3_family_a(comp: Sequence[int] = (10,)) -> List[Bet]:
    """Family A: Kostochka (30,4,3) on {1..30} union K_19^(3) on {31..49} -> 1710+969 = 2,679."""
    assert sum(comp) == 10 and comp[-1] >= 2
    t30 = kostochka_onion_30_4_3(comp, drop_last=False)
    k19 = list(combinations(range(31, 50), 3))
    assert len(t30) == 1710 and len(k19) == 969
    return sorted(t30 + k19)


def build_49_pick_3_family_b(comp: Sequence[int] = (10,)) -> List[Bet]:
    """Family B: Kostochka/FdF (29,4,3) on (10,10,9) union K_20^(3) on {30..49} -> 1539+1140 = 2,679."""
    assert sum(comp) == 10 and comp[-1] >= 2
    t29 = kostochka_onion_30_4_3(comp, drop_last=True)
    k20 = list(combinations(range(30, 50), 3))
    assert len(t29) == 1539 and len(k20) == 1140
    return sorted(t29 + k20)


def build_49_pick_3_family_c(sizes: Sequence[int] = (10, 10, 10, 10, 9)) -> List[Bet]:
    """Family C: Sidorenko Z_5 5-ring cyclic shifted Turán construction.

    V = V_0 U ... U V_4 (sum = 49). Triples are:
      - all 3-subsets within each V_i, and
      - 1 vertex from V_i with 2 vertices from V_{i+1 (mod 5)}.
    """
    assert len(sizes) == 5 and sum(sizes) == 49
    parts: List[List[int]] = []
    cur = 1
    for s in sizes:
        parts.append(list(range(cur, cur + s)))
        cur += s
    bets: List[Bet] = []
    for i in range(5):
        vi = parts[i]
        vj = parts[(i + 1) % 5]
        bets.extend(combinations(vi, 3))
        for a in vi:
            for b, c in combinations(vj, 2):
                bets.append(tuple(sorted((a, b, c))))
    bets.sort()
    return bets


def build_49_pick_3_baseline_2clique() -> List[Bet]:
    """Baseline 2-clique (25, 24) -> C(25,3) + C(24,3) = 4,324."""
    bets = clique_partition_bets((25, 24), 3)
    assert len(bets) == 4324
    return bets


# ---------------------------------------------------------------------------
# 39-pick-4 construction: Giraud/Sidorenko parity 4-graph from H20
# ---------------------------------------------------------------------------

def giraud_sidorenko_bets(A: np.ndarray) -> List[Bet]:
    """Build E40 U E04 U E22 on X (1..n) and Y (n+1..n+m) from binary n x m matrix A."""
    n, m = A.shape
    bets: List[Bet] = []
    # E40
    bets.extend(combinations(range(1, n + 1), 4))
    # E04
    bets.extend(combinations(range(n + 1, n + m + 1), 4))
    # E22
    for i in range(n):
        for j in range(i + 1, n):
            diff = A[i] ^ A[j]
            ones = [k for k in range(m) if diff[k] == 1]
            zeros = [k for k in range(m) if diff[k] == 0]
            for k, l in combinations(ones, 2):
                bets.append((i + 1, j + 1, n + k + 1, n + l + 1))
            for k, l in combinations(zeros, 2):
                bets.append((i + 1, j + 1, n + k + 1, n + l + 1))
    bets.sort()
    return bets


def build_39_pick_4(
    hall_class: str = "hall_1_paley",
    drop_row: int = 0,
    hall_classes_cache: Optional[Dict[str, dict]] = None,
) -> List[Bet]:
    """T(39,5,4) <= 24,111 via 19x20 parity submatrix from any of the 3 Hall H20 classes."""
    classes = hall_classes_cache if hall_classes_cache is not None else hadamard.h20_hall_classes()
    if hall_class not in classes:
        raise ValueError(f"Unknown hall_class={hall_class}; choose from {list(classes)}")
    B = classes[hall_class]["binary"]
    keep = [i for i in range(20) if i != drop_row]
    A = B[keep]
    bets = giraud_sidorenko_bets(A)
    assert len(bets) == 24111
    return bets


# ---------------------------------------------------------------------------
# 49-pick-4 construction: Sidorenko (2021) AG(3,2) = F_2^3 14-plane expansion
# ---------------------------------------------------------------------------

def ag32_points_and_planes() -> Tuple[List[Tuple[int, int, int]], List[Tuple[int, int, int, int]]]:
    """Return the 8 points of F_2^3 and all 14 affine planes as sorted 4-tuples of indices."""
    pts = [(x, y, z) for x in (0, 1) for y in (0, 1) for z in (0, 1)]
    planes: List[Tuple[int, int, int, int]] = []
    for a in pts:
        if a == (0, 0, 0):
            continue
        for b in (0, 1):
            pl = tuple(i for i, p in enumerate(pts) if (a[0]*p[0] + a[1]*p[1] + a[2]*p[2]) % 2 == b)
            assert len(pl) == 4
            planes.append(pl)
    assert len(planes) == 14
    return pts, planes


def _triple_parity_counts(n: int) -> Tuple[int, int]:
    """Exact (even_triples, odd_triples) for parity split (floor(n/2), ceil(n/2))."""
    a = n // 2
    b = n - a
    even = comb(a, 2) * b + comb(b, 3)
    odd = a * comb(b, 2) + comb(a, 3)
    assert even + odd == comb(n, 3)
    return even, odd


def ag32_edge_count(
    weights: Sequence[int],
    plane_choices: Optional[Sequence[Tuple[int, int]]] = None,
) -> Tuple[int, Tuple[int, int, int, int], List[Tuple[int, int]]]:
    """Exact edge count (total, (e1111, e22, e31, ew), plane_choices) for AG(3,2) expansion."""
    _, planes = ag32_points_and_planes()
    e1111 = sum(weights[p[0]] * weights[p[1]] * weights[p[2]] * weights[p[3]] for p in planes)
    e22 = sum(comb(weights[i], 2) * comb(weights[j], 2) for i, j in combinations(range(8), 2))
    t_vals = {4: 0, 5: 1, 6: 3, 7: 7, 8: 14, 9: 30, 10: 50}
    ew = sum(t_vals[w] for w in weights)

    chosen: List[Tuple[int, int]] = []
    e31 = 0
    if plane_choices is None:
        for w in range(8):
            non_inc = [(sum(weights[x] for x in pl), idx) for idx, pl in enumerate(planes) if w not in pl]
            non_inc.sort()
            ev, od = _triple_parity_counts(weights[w])
            p_light = non_inc[0]
            p_next = non_inc[1]
            if ev >= od:
                e31 += ev * p_light[0] + od * p_next[0]
                chosen.append((p_light[1], p_next[1]))
            else:
                e31 += od * p_light[0] + ev * p_next[0]
                chosen.append((p_next[1], p_light[1]))
    else:
        chosen = list(plane_choices)
        for w in range(8):
            ev, od = _triple_parity_counts(weights[w])
            i0, i1 = chosen[w]
            assert w not in planes[i0] and w not in planes[i1] and i0 != i1
            e31 += ev * sum(weights[x] for x in planes[i0]) + od * sum(weights[x] for x in planes[i1])

    return e1111 + e22 + e31 + ew, (e1111, e22, e31, ew), chosen


def sidorenko_expansion_bets(
    hyperedges: Sequence[Tuple[int, ...]],
    weights: Sequence[int],
    plane_choices: Sequence[Tuple[frozenset[int], frozenset[int]]],
) -> List[Bet]:
    """Generic Sidorenko (2021) Proposition 3.1 expansion generator (1-indexed sorted tuples)."""
    m = len(weights)
    groups: List[List[int]] = []
    cur = 1
    for w in weights:
        groups.append(list(range(cur, cur + w)))
        cur += w

    bets: List[Bet] = []
    # 1. E1111
    for he in hyperedges:
        g0, g1, g2, g3 = (groups[i] for i in he)
        for a in g0:
            for b in g1:
                for c in g2:
                    for d in g3:
                        bets.append(tuple(sorted((a, b, c, d))))
    # 2. E22
    for i, j in combinations(range(m), 2):
        for a, b in combinations(groups[i], 2):
            for c, d in combinations(groups[j], 2):
                bets.append(tuple(sorted((a, b, c, d))))
    # 3. E31 and Ew
    for w in range(m):
        gw = groups[w]
        nw = len(gw)
        A, _, _ = hadamard.optimal_small_t_n_5_4(nw)
        x_size = A.shape[0]
        x_set = set(gw[:x_size])

        # Ew (shifted to gw)
        local_ew = giraud_sidorenko_bets(A)
        for e in local_ew:
            bets.append(tuple(sorted(gw[t - 1] for t in e)))

        # E31
        I0, I1 = plane_choices[w]
        ext0 = [v for u in sorted(I0) for v in groups[u]]
        ext1 = [v for u in sorted(I1) for v in groups[u]]
        for a, b, c in combinations(gw, 3):
            parity = ((a in x_set) + (b in x_set) + (c in x_set)) % 2
            ext = ext0 if parity == 0 else ext1
            for d in ext:
                bets.append(tuple(sorted((a, b, c, d))))

    bets.sort()
    return bets


def build_49_pick_4(
    weights: Sequence[int] = (6, 5, 6, 6, 6, 6, 7, 7),
    plane_choices: Optional[Sequence[Tuple[int, int]]] = None,
) -> Tuple[List[Bet], dict]:
    """Sidorenko (2021) AG(3,2) 14-plane expansion giving 30,797 bets for (6,5,6,6,6,6,7,7)."""
    assert len(weights) == 8 and sum(weights) == 49
    _, planes = ag32_points_and_planes()
    total, breakdown, chosen = ag32_edge_count(weights, plane_choices)
    choice_sets = [(frozenset(planes[i0]), frozenset(planes[i1])) for i0, i1 in chosen]
    bets = sidorenko_expansion_bets(planes, weights, choice_sets)
    assert len(bets) == total
    meta = {
        "weights": list(weights),
        "total": total,
        "breakdown": {
            "E1111": breakdown[0],
            "E22": breakdown[1],
            "E31": breakdown[2],
            "Ew": breakdown[3],
        },
        "plane_choices": [list(c) for c in chosen],
    }
    return bets, meta


def build_49_pick_4_baseline_sym_30874() -> Tuple[List[Bet], dict]:
    """Sidorenko (2021) non-optimized plane choice on (7, 6^7) -> 30,874 bets.

    Vertex 0 has size 7 and vertices 1..7 have size 6; for w in {1..6}, one chosen
    non-incident plane contains vertex 0 (+10 each = +60 over the weight-optimized
    30,814 choice for (7, 6^7)).
    """
    weights = (7, 6, 6, 6, 6, 6, 6, 6)
    _, planes = ag32_points_and_planes()
    chosen: List[Tuple[int, int]] = []
    for w in range(8):
        if w in (0, 7):
            av = [i for i, pl in enumerate(planes) if (0 not in pl) and (w not in pl)]
            chosen.append((av[0], av[1]))
        else:
            inc = [i for i, pl in enumerate(planes) if (0 in pl) and (w not in pl)]
            av = [i for i, pl in enumerate(planes) if (0 not in pl) and (w not in pl)]
            chosen.append((inc[0], av[0]))
    bets, meta = build_49_pick_4(weights=weights, plane_choices=chosen)
    assert len(bets) == 30874
    return bets, meta


def build_49_pick_4_baseline_ex34_30808() -> Tuple[List[Bet], dict]:
    """Sidorenko (2021) Example 3.4 critical-subset choice on [6,6,7,7,7,6,5,5] -> 30,808."""
    ex33_edges = [
        (0,1,2,3),(4,5,6,7),(0,1,4,5),(2,3,6,7),(0,1,6,7),(2,3,4,5),(0,2,4,6),
        (1,3,5,7),(0,2,5,7),(1,3,4,6),(0,3,4,7),(1,2,5,6),(0,3,5,6),(1,2,4,7),
    ]
    ex34_choices = [
        (frozenset({4,5,6,7}), frozenset({2,3,6,7})),
        (frozenset({4,5,6,7}), frozenset({2,3,6,7})),
        (frozenset({4,5,6,7}), frozenset({0,1,6,7})),
        (frozenset({4,5,6,7}), frozenset({0,1,6,7})),
        (frozenset({2,3,6,7}), frozenset({0,1,6,7})),
        (frozenset({2,3,6,7}), frozenset({0,1,6,7})),
        (frozenset({1,3,5,7}), frozenset({0,2,5,7})),
        (frozenset({1,2,5,6}), frozenset({0,3,5,6})),
    ]
    weights = [6, 6, 7, 7, 7, 6, 5, 5]
    bets = sidorenko_expansion_bets(ex33_edges, weights, ex34_choices)
    assert len(bets) == 30808
    return bets, {"weights": weights, "total": len(bets), "name": "Sidorenko 2021 Ex. 3.4"}


def build_49_pick_4_baseline_fano_31262() -> Tuple[List[Bet], dict]:
    """Fano H_7 expansion on (7^7) -> 31,262 bets (note: 4-graph of complements of Fano lines)."""
    fano_lines = [(0,1,3),(1,2,4),(2,3,5),(3,4,6),(4,5,0),(5,6,1),(6,0,2)]
    fano_4 = [tuple(sorted(set(range(7)) - set(l))) for l in fano_lines]
    weights = [7] * 7
    choices = []
    for w in range(7):
        avoid = [frozenset(l) for l in fano_lines if w not in l]
        choices.append((avoid[0], avoid[1]))
    bets = sidorenko_expansion_bets(fano_4, weights, choices)
    assert len(bets) == 31262
    return bets, {"weights": weights, "total": len(bets), "name": "Fano H_7 (7^7)"}


# ---------------------------------------------------------------------------
# Group structure helper for visualization
# ---------------------------------------------------------------------------

def get_group_structure(game: int, pick: int, class_id: str = "canonical") -> dict:
    """Return exact partition / grid / matrix metadata for visualization."""
    if (game, pick) == (39, 2):
        return {
            "type": "clique_partition",
            "sizes": [10, 10, 10, 9],
            "groups": [
                list(range(1, 11)), list(range(11, 21)),
                list(range(21, 31)), list(range(31, 40)),
            ],
            "formula": "3*C(10,2) + C(9,2) = 135 + 36 = 171",
        }
    if (game, pick) == (49, 2):
        return {
            "type": "clique_partition",
            "sizes": [10, 10, 10, 10, 9],
            "groups": [
                list(range(1, 11)), list(range(11, 21)), list(range(21, 31)),
                list(range(31, 41)), list(range(41, 50)),
            ],
            "formula": "4*C(10,2) + C(9,2) = 180 + 36 = 216",
        }
    if (game, pick) == (39, 3):
        is_comp = "comp" in class_id
        return {
            "type": "grid_3x3_c5_free",
            "ns": CANONICAL_39_PICK_3_NS,
            "ds": CANONICAL_39_PICK_3_DS,
            "complement": is_comp,
            "degree_sequence": "(20, 19^38)" if is_comp else "(18, 19^38)",
            "formula": "Triangles + anti-triangles of almost-19-regular C5-free graph = 2,100",
        }
    if (game, pick) == (49, 3):
        if class_id.startswith("fam_b") or class_id.startswith("B"):
            return {
                "type": "kostochka_union_clique",
                "family": "B",
                "parts": [10, 10, 9, 20],
                "formula": "T(29,4,3) + C(20,3) = 1,539 + 1,140 = 2,679",
            }
        if class_id.startswith("fam_c") or class_id.startswith("C"):
            return {
                "type": "z5_ring",
                "family": "C",
                "parts": [10, 10, 10, 10, 9],
                "formula": "sum C(s_i,3) + sum s_i*C(s_{i+1},2) = 564 + 2,115 = 2,679",
            }
        return {
            "type": "kostochka_union_clique",
            "family": "A",
            "parts": [10, 10, 10, 19],
            "formula": "T(30,4,3) + C(19,3) = 1,710 + 969 = 2,679",
        }
    if (game, pick) == (39, 4):
        return {
            "type": "bipartite_parity_h20",
            "split": [19, 20],
            "hall_class": class_id,
            "formula": "C(19,4) + C(20,4) + 171*90 = 3,876 + 4,845 + 15,390 = 24,111",
        }
    if (game, pick) == (49, 4):
        pts, planes = ag32_points_and_planes()
        ws = [6, 5, 6, 6, 6, 6, 7, 7]
        total, br, ch = ag32_edge_count(ws)
        return {
            "type": "ag32_expansion",
            "points": [list(p) for p in pts],
            "planes": [list(pl) for pl in planes],
            "weights": ws,
            "plane_choices": [list(c) for c in ch],
            "breakdown": {"E1111": br[0], "E22": br[1], "E31": br[2], "Ew": br[3]},
            "total": total,
        }
    raise ValueError(f"Unsupported game={game}, pick={pick}")
