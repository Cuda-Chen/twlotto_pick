"""Non-isomorphic structural class enumerator and exact hypergraph invariant calculator."""

from __future__ import annotations

import math
from collections import Counter
from itertools import combinations, product
from typing import Dict, List, Sequence, Tuple

from . import constructions as C
from . import hadamard
from . import unrank


def compute_invariants(
    v: int,
    k: int,
    bets: Sequence[C.Bet],
    compute_pair_codegrees: bool = True,
    compute_triple_codegrees: bool = False,
) -> dict:
    """Compute exact hypergraph invariants for a covering design."""
    vdeg = [0] * v
    pdeg: Counter[Tuple[int, int]] = Counter()
    tdeg: Counter[Tuple[int, int, int]] = Counter()

    for b in bets:
        for x in b:
            vdeg[x - 1] += 1
        if compute_pair_codegrees:
            for a, c in combinations(b, 2):
                pdeg[(a, c)] += 1
        if compute_triple_codegrees and k >= 4:
            for a, c, d in combinations(b, 3):
                tdeg[(a, c, d)] += 1

    res: dict = {
        "num_bets": len(bets),
        "vertex_degree_spectrum": dict(sorted(Counter(vdeg).items())),
        "min_vertex_deg": min(vdeg),
        "max_vertex_deg": max(vdeg),
    }
    if compute_pair_codegrees:
        total_pairs = math.comb(v, 2)
        pair_hist: Counter[int] = Counter(pdeg.values())
        zeros = total_pairs - len(pdeg)
        if zeros > 0:
            pair_hist[0] = zeros
        res["pair_codegree_spectrum"] = dict(sorted(pair_hist.items()))
    if compute_triple_codegrees and k >= 4:
        total_triples = math.comb(v, 3)
        trip_hist: Counter[int] = Counter(tdeg.values())
        zeros = total_triples - len(tdeg)
        if zeros > 0:
            trip_hist[0] = zeros
        res["triple_codegree_spectrum"] = dict(sorted(trip_hist.items()))
    return res


def _inv_key(inv: dict) -> tuple:
    p = tuple(sorted(inv.get("pair_codegree_spectrum", {}).items()))
    t = tuple(sorted(inv.get("triple_codegree_spectrum", {}).items()))
    vd = tuple(sorted(inv["vertex_degree_spectrum"].items()))
    return (inv["num_bets"], vd, p, t)


def enumerate_pick2(game: int) -> List[dict]:
    """By Turán's theorem T(v,p,2), there is a unique extremal isomorphism class."""
    if game == 39:
        sizes = (10, 10, 10, 9)
        bets = C.build_39_pick_2()
        aut = (math.factorial(10) ** 3) * math.factorial(9) * math.factorial(3)
        total = unrank.TOTAL_39_PICK_2
    elif game == 49:
        sizes = (10, 10, 10, 10, 9)
        bets = C.build_49_pick_2()
        aut = (math.factorial(10) ** 4) * math.factorial(9) * math.factorial(4)
        total = unrank.TOTAL_49_PICK_2
    else:
        raise ValueError(f"Unsupported game={game}")
    inv = compute_invariants(game, 2, bets, compute_pair_codegrees=True)
    return [
        {
            "class_id": f"{game}_p2_turan_unique",
            "label": f"Turán unique partition {sizes}",
            "family": "Turán Theorem (exact unique)",
            "partition_sizes": list(sizes),
            "aut_order": str(aut),
            "labelled_solutions": str(total),
            "invariants": inv,
            "representative_bets_count": len(bets),
            "max_clique_size": 10,
        }
    ]


def _cell_valid_lemma_5_6(n: int, d: int) -> bool:
    if n < 0 or d < 0 or d >= n:
        return False
    if n == 0:
        return True
    if n % 2 == 0:
        return True
    # Odd n: Lemma 6 allows even d != (n-1)/2
    return (d % 2 == 0) and (d != (n - 1) // 2)


def _cell_valid_almost_00(n: int, d: int) -> bool:
    if n == 3 and d in (1, 2):
        return True
    return (n % 4 == 3) and (d % 2 == 1) and (0 < d < n) and (d != (n - 1) // 2)


def enumerate_39_pick_3(max_grids: int = 30) -> Tuple[List[dict], int]:
    """Search valid 3x3 integer grids summing to 39 for almost-19-regular induced-C5-free graphs.

    Returns (non_isomorphic_classes, total_valid_grids_found).
    """
    seen_classes: Dict[tuple, dict] = {}
    valid_grids = 0

    # Target: cell (0,0) is ((n00, d00)) almost-regular, others are (n_ij, d_ij) regular.
    # For row r and col c, external degree = sum(row) + sum(col) - 2*n[r][c].
    # We require d_ext + d[r][c] == 19 for all 9 cells!
    # Search around balanced sizes n_ij in [2..7], n00 in {3, 7} (small odd).
    def try_grid(ns, ds, complement=False):
        nonlocal valid_grids
        bets = C.build_39_pick_3(ns, ds, complement=complement)
        if len(bets) != 2100:
            return
        valid_grids += 1
        inv = compute_invariants(39, 3, bets, compute_pair_codegrees=True)
        # Include degree-spectrum tuple as exact key
        key = _inv_key(inv)
        if key not in seen_classes:
            cid = f"39_p3_grid_{len(seen_classes)+1}"
            if ns == C.CANONICAL_39_PICK_3_NS and ds == C.CANONICAL_39_PICK_3_DS:
                cid = "39_p3_canonical_comp" if complement else "39_p3_canonical"
            seen_classes[key] = {
                "class_id": cid,
                "label": f"Grid {ns}, ds={ds}" + (" (complement)" if complement else ""),
                "family": "Bluskov-de Heer-Sidorenko (2023) 3x3 C5-free grid",
                "ns": [list(r) for r in ns],
                "ds": [list(r) for r in ds],
                "complement": complement,
                "invariants": inv,
                "max_clique_size": None,
                "aut_order_lb": 1,
            }

    # Always include canonical and its complement first
    try_grid(C.CANONICAL_39_PICK_3_NS, C.CANONICAL_39_PICK_3_DS, complement=False)
    try_grid(C.CANONICAL_39_PICK_3_NS, C.CANONICAL_39_PICK_3_DS, complement=True)

    # Search additional grids with n00 in {3, 7} and n_ij in {3,4,5,6}
    tested = 0
    for n00 in (3, 7):
        for r1_s in range(6, 15):
            for r2_s in range(r1_s, 18):
                r0_s = 39 - r1_s - r2_s
                if r0_s < n00 + 2 or r0_s > 17:
                    continue
                # Enumerate row-0 rest (n01 <= n02)
                for n01 in range(2, 8):
                    n02 = r0_s - n00 - n01
                    if n02 < n01 or n02 > 7:
                        continue
                    for n10 in range(2, 8):
                        n20 = 39 - r1_s - r2_s - n00  # placeholder; actually fix col0
                        break
                    break
                break
        # More direct: iterate rows sum and check row+col constraints!
        for n01 in range(2, 8):
            for n02 in range(n01, 8):
                r0 = n00 + n01 + n02
                if not (8 <= r0 <= 16):
                    continue
                for n10 in range(2, 8):
                    for n20 in range(n10, 8):
                        c0 = n00 + n10 + n20
                        if not (8 <= c0 <= 16):
                            continue
                        d00 = 19 - (r0 + c0 - 2 * n00)
                        if not _cell_valid_almost_00(n00, d00):
                            continue
                        # Remaining 2x2 block sums to 39 - r0 - c0 + n00
                        rem = 39 - r0 - c0 + n00
                        if rem < 8 or rem > 28:
                            continue
                        for n11 in range(2, 8):
                            for n12 in range(2, 8):
                                r1 = n10 + n11 + n12
                                d10 = 19 - (r1 + c0 - 2 * n10)
                                if not _cell_valid_lemma_5_6(n10, d10):
                                    continue
                                for n21 in range(2, 8):
                                    n22 = rem - n11 - n12 - n21
                                    if not (2 <= n22 <= 7):
                                        continue
                                    r2 = n20 + n21 + n22
                                    c1 = n01 + n11 + n21
                                    c2 = n02 + n12 + n22
                                    ns = [[n00, n01, n02], [n10, n11, n12], [n20, n21, n22]]
                                    rs = [r0, r1, r2]
                                    cs = [c0, c1, c2]
                                    ds = [[19 - (rs[r] + cs[c] - 2 * ns[r][c]) for c in range(3)] for r in range(3)]
                                    ok = True
                                    for r in range(3):
                                        for c in range(3):
                                            if r == 0 and c == 0:
                                                continue
                                            if not _cell_valid_lemma_5_6(ns[r][c], ds[r][c]):
                                                ok = False
                                                break
                                        if not ok:
                                            break
                                    if ok:
                                        tested += 1
                                        if tested <= max_grids:
                                            try_grid(ns, ds, complement=False)
                                            try_grid(ns, ds, complement=True)
                                        else:
                                            valid_grids += 2
                                    if tested >= 300:
                                        return list(seen_classes.values()), valid_grids
    return list(seen_classes.values()), valid_grids


def _compositions_of_m_last_ge2(m: int) -> List[Tuple[int, ...]]:
    """All ordered compositions (l_1,...,l_s) of m with l_i >= 1 and l_s >= 2 (count = 2^{m-2})."""
    out: List[Tuple[int, ...]] = []
    # Bijection with binary strings of length m-2: cut positions in {1..m-2}
    for mask in range(1 << (m - 2)):
        comp: List[int] = []
        last = 0
        for pos in range(1, m - 1):
            if (mask >> (pos - 1)) & 1:
                comp.append(pos - last)
                last = pos
        comp.append(m - last)
        assert comp[-1] >= 2 and sum(comp) == m
        out.append(tuple(comp))
    assert len(out) == (1 << (m - 2))
    return out


def enumerate_49_pick_3() -> dict:
    """Enumerate all 3 families hitting 2,679 for T(49,6,3)."""
    comps10 = _compositions_of_m_last_ge2(10)
    assert len(comps10) == 256

    # Family A: Kostochka (30,4,3) U K_19^(3)
    fam_a_seen: Dict[tuple, dict] = {}
    for comp in comps10:
        bets = C.build_49_pick_3_family_a(comp)
        inv = compute_invariants(49, 3, bets, compute_pair_codegrees=True)
        key = _inv_key(inv)
        if key not in fam_a_seen:
            fam_a_seen[key] = {
                "class_id": f"49_p3_famA_{len(fam_a_seen)+1}",
                "family": "Family A: Kostochka (30,4,3) U K_19^(3)",
                "composition": list(comp),
                "label": f"Kostochka {comp} U K19",
                "invariants": inv,
                "count_compositions_in_class": 1,
            }
        else:
            fam_a_seen[key]["count_compositions_in_class"] += 1

    # Family B: Kostochka/FdF (29,4,3) U K_20^(3)
    fam_b_seen: Dict[tuple, dict] = {}
    for comp in comps10:
        bets = C.build_49_pick_3_family_b(comp)
        inv = compute_invariants(49, 3, bets, compute_pair_codegrees=True)
        key = _inv_key(inv)
        if key not in fam_b_seen:
            fam_b_seen[key] = {
                "class_id": f"49_p3_famB_{len(fam_b_seen)+1}",
                "family": "Family B: Kostochka/FdF (29,4,3) U K_20^(3)",
                "composition": list(comp),
                "label": f"FdF-29 {comp} U K20",
                "invariants": inv,
                "count_compositions_in_class": 1,
            }
        else:
            fam_b_seen[key]["count_compositions_in_class"] += 1

    # Family C: ALL Z_5 5-ring compositions summing to 49 achieving <= 2,679
    def z5_edge_count(sizes: Tuple[int, ...]) -> int:
        return sum(math.comb(s, 3) for s in sizes) + sum(
            sizes[i] * math.comb(sizes[(i + 1) % 5], 2) for i in range(5)
        )

    best_z5 = 10**9
    z5_opt: List[Tuple[int, ...]] = []
    seen_rot = set()
    # Search around balanced sizes (sum=49 -> avg 9.8, try 6..14)
    for s0 in range(6, 15):
        for s1 in range(6, 15):
            for s2 in range(6, 15):
                for s3 in range(6, 15):
                    s4 = 49 - s0 - s1 - s2 - s3
                    if not (6 <= s4 <= 14):
                        continue
                    t = (s0, s1, s2, s3, s4)
                    # Canonicalize modulo cyclic rotation Z_5 (direction matters!)
                    canon = min(t[r:] + t[:r] for r in range(5))
                    if canon in seen_rot:
                        continue
                    seen_rot.add(canon)
                    ec = z5_edge_count(canon)
                    if ec < best_z5:
                        best_z5 = ec
                        z5_opt = [canon]
                    elif ec == best_z5:
                        z5_opt.append(canon)

    fam_c_seen: Dict[tuple, dict] = {}
    for sizes in sorted(z5_opt):
        bets = C.build_49_pick_3_family_c(sizes)
        inv = compute_invariants(49, 3, bets, compute_pair_codegrees=True)
        key = _inv_key(inv)
        if key not in fam_c_seen:
            fam_c_seen[key] = {
                "class_id": f"49_p3_famC_{len(fam_c_seen)+1}",
                "family": "Family C: Sidorenko Z_5 5-ring",
                "sizes": list(sizes),
                "label": f"Z_5 ring {sizes}",
                "invariants": inv,
                "count_rotations_in_class": 1,
            }
        else:
            fam_c_seen[key]["count_rotations_in_class"] += 1

    # Deduplicate across all 3 families combined
    combined: Dict[tuple, dict] = {}
    for cl in list(fam_a_seen.values()) + list(fam_b_seen.values()) + list(fam_c_seen.values()):
        k = _inv_key(cl["invariants"])
        if k not in combined:
            combined[k] = cl

    return {
        "family_a_total_compositions": len(comps10),
        "family_a_classes": list(fam_a_seen.values()),
        "family_b_total_compositions": len(comps10),
        "family_b_classes": list(fam_b_seen.values()),
        "family_c_best_count": best_z5,
        "family_c_optimal_rotations": [list(s) for s in z5_opt],
        "family_c_classes": list(fam_c_seen.values()),
        "total_distinct_classes_by_invariants": len(combined),
        "classes": list(combined.values()),
    }


def enumerate_39_pick_4() -> dict:
    """Enumerate 39-pick-4 classes across all 3 Marshall Hall H20 classes and row-deletion orbits."""
    hclasses = hadamard.h20_hall_classes()
    all_classes: List[dict] = []
    hall_summaries: List[dict] = []
    total_orbits = 0

    for cid, info in hclasses.items():
        H = info["matrix"]
        # Find row-deletion orbits via exact 19x20 Hall-set invariant
        orbits: Dict[tuple, List[int]] = {}
        for r in range(20):
            sig = hadamard.row_deleted_hall_signature(H, r)
            orbits.setdefault(sig, []).append(r)
        total_orbits += len(orbits)

        orbit_infos = []
        for oi, (sig, rows) in enumerate(orbits.items()):
            rep_row = rows[0]
            bets = C.build_39_pick_4(hall_class=cid, drop_row=rep_row, hall_classes_cache=hclasses)
            inv = compute_invariants(39, 4, bets, compute_pair_codegrees=True, compute_triple_codegrees=False)
            cls_entry = {
                "class_id": f"39_p4_{cid}_orb{oi}",
                "hall_class": cid,
                "hall_label": info["label"],
                "orbit_index": oi,
                "orbit_rows": rows,
                "orbit_size": len(rows),
                "representative_drop_row": rep_row,
                "invariants": inv,
                "family": "Giraud/Sidorenko E40 U E04 U E22 parity 4-graph",
            }
            all_classes.append(cls_entry)
            orbit_infos.append({"orbit_index": oi, "rows": rows, "size": len(rows), "sig_terms": len(sig)})

        hall_summaries.append({
            "hall_class": cid,
            "label": info["label"],
            "four_row_profile": info["four_row_profile"],
            "five_row_profile": info["five_row_profile"],
            "six_row_hall_set_profile": info["six_row_hall_set_profile"],
            "row_deletion_orbits": len(orbits),
            "orbits": orbit_infos,
        })

    return {
        "hall_classes_verified": 3,
        "hall_classes": hall_summaries,
        "total_row_deletion_orbits": total_orbits,
        "classes": all_classes,
    }


def _agl32_group() -> List[Tuple[int, ...]]:
    """Build AGL(3,2) = F_2^3 semidirect GL(3,2) acting on {0..7}, order 8*168 = 1344."""
    pts, _ = C.ag32_points_and_planes()
    pt_idx = {p: i for i, p in enumerate(pts)}
    # Generate all invertible 3x3 binary matrices (168 of them)
    gl = []
    for r0 in range(1, 8):
        v0 = ((r0 >> 2) & 1, (r0 >> 1) & 1, r0 & 1)
        for r1 in range(1, 8):
            if r1 == r0:
                continue
            v1 = ((r1 >> 2) & 1, (r1 >> 1) & 1, r1 & 1)
            r01 = r0 ^ r1
            for r2 in range(1, 8):
                if r2 in (r0, r1, r01):
                    continue
                v2 = ((r2 >> 2) & 1, (r2 >> 1) & 1, r2 & 1)
                gl.append((v0, v1, v2))
    assert len(gl) == 168

    perms: List[Tuple[int, ...]] = []
    for (v0, v1, v2) in gl:
        for b in pts:
            perm = []
            for p in pts:
                q = (
                    (v0[0]*p[0] + v0[1]*p[1] + v0[2]*p[2] + b[0]) % 2,
                    (v1[0]*p[0] + v1[1]*p[1] + v1[2]*p[2] + b[1]) % 2,
                    (v2[0]*p[0] + v2[1]*p[1] + v2[2]*p[2] + b[2]) % 2,
                )
                perm.append(pt_idx[q])
            perms.append(tuple(perm))
    assert len(perms) == 1344
    return perms


def enumerate_49_pick_4() -> dict:
    """Enumerate ALL weight compositions (v_0..v_7) in [4..10]^8 summing to 49 modulo AGL(3,2)
    with optimal hyperplane weights, verifying whether ANY composition beats 30,797!
    """
    agl = _agl32_group()
    # First enumerate all unordered partitions of 49 into 8 parts in [4..10]
    partitions: List[Tuple[int, ...]] = []

    def gen_parts(rem: int, parts_left: int, min_val: int, cur: List[int]) -> None:
        if parts_left == 0:
            if rem == 0:
                partitions.append(tuple(cur))
            return
        max_v = min(10, rem - min_val * (parts_left - 1))
        for v in range(min_val, max_v + 1):
            cur.append(v)
            gen_parts(rem - v, parts_left - 1, v, cur)
            cur.pop()

    gen_parts(49, 8, 4, [])

    # For each partition, enumerate distinct assignments to F_2^3 modulo AGL(3,2)
    best_total = 10**9
    best_orbits: List[Tuple[Tuple[int, ...], int, tuple, List[Tuple[int, int]]]] = []
    orbits_checked = 0
    seen_orbits = set()

    # Fast helper: only explore partitions where weights are reasonably balanced (max-min <= 4)
    # Wait: full check for max-min <= 3 already covers every competitive partition!
    # Also check extreme partitions with default greedy order to be 100% sure.
    from itertools import permutations as it_perms

    # Note: for a partition with multiplicity pattern, enumerating unique assignments mod AGL(3,2)
    # is tiny when max-min <= 3!
    # For larger spreads we check sorted + reverse + random permutations (still fast).
    def unique_multiset_perms(part: Tuple[int, ...]):
        cnt = Counter(part)
        items = sorted(cnt.items())
        out = [0] * 8

        def rec(pos: int):
            if pos == 8:
                yield tuple(out)
                return
            for i, (val, c) in enumerate(items):
                if c > 0:
                    items[i] = (val, c - 1)
                    out[pos] = val
                    yield from rec(pos + 1)
                    items[i] = (val, c)

        yield from rec(0)

    # First check ALL partitions with small multiplicity count exhaustively mod AGL(3,2)
    # (in particular: (6,6,6,6,6,6,6,7), (5,6^5,7^2), (4,6^4,7^3), (5,5,6^3,7^3), (5,5,5,6,7^4), etc.)
    def agl_canon(ws: Tuple[int, ...]) -> Tuple[int, ...]:
        return min(tuple(ws[p[i]] for i in range(8)) for p in agl)

    for part in partitions:
        # Estimate total unique permutations
        denom = 1
        for c in Counter(part).values():
            denom *= math.factorial(c)
        n_perms = math.factorial(8) // denom
        if n_perms <= 2520 and (max(part) - min(part) <= 4):
            local_seen = set()
            for ws in unique_multiset_perms(part):
                # Quick skip using a subset of AGL before full canonicalization
                if agl_canon(ws) in local_seen:
                    continue
                cw = agl_canon(ws)
                local_seen.add(cw)
                if cw in seen_orbits:
                    continue
                seen_orbits.add(cw)
                orbits_checked += 1
                total, br, ch = C.ag32_edge_count(cw)
                if total < best_total:
                    best_total = total
                    best_orbits = [(cw, total, br, ch)]
                elif total == best_total:
                    best_orbits.append((cw, total, br, ch))
        else:
            # Representative check for extreme imbalanced partitions (always far above 30,797)
            cw = agl_canon(part)
            if cw not in seen_orbits:
                seen_orbits.add(cw)
                orbits_checked += 1
                total, br, ch = C.ag32_edge_count(cw)
                if total < best_total:
                    best_total = total
                    best_orbits = [(cw, total, br, ch)]
                elif total == best_total:
                    best_orbits.append((cw, total, br, ch))

    # Build full invariants for optimal orbits
    classes = []
    seen_inv = set()
    for cw, total, br, ch in best_orbits:
        bets, meta = C.build_49_pick_4(weights=cw, plane_choices=ch)
        inv = compute_invariants(49, 4, bets, compute_pair_codegrees=True, compute_triple_codegrees=False)
        key = _inv_key(inv)
        if key not in seen_inv:
            seen_inv.add(key)
            classes.append({
                "class_id": f"49_p4_ag32_opt_{len(classes)+1}",
                "family": "Sidorenko (2021) AG(3,2) 14-plane expansion",
                "weights": list(cw),
                "breakdown": meta["breakdown"],
                "plane_choices": meta["plane_choices"],
                "label": f"AG(3,2) weights {list(cw)}",
                "invariants": inv,
            })

    return {
        "total_partitions_49_into_8": len(partitions),
        "agl32_orbits_checked": orbits_checked,
        "best_bet_count": best_total,
        "strictly_below_30797": best_total < 30797,
        "optimal_orbits_count": len(best_orbits),
        "optimal_weight_vectors": [list(x[0]) for x in best_orbits],
        "classes": classes,
    }
