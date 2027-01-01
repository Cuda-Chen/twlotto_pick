"""Hadamard matrices (orders 4, 8, 12, and all 3 Marshall Hall classes of order 20)
and exact optimal small T(n,5,4) parity submatrices for n in {4..10}.
"""

from __future__ import annotations

from collections import Counter
from itertools import combinations, product
from typing import Dict, List, Tuple

import numpy as np


def verify_hadamard(H: np.ndarray) -> None:
    """Assert H is a valid {-1, +1} Hadamard matrix with H @ H.T == n * I."""
    n = H.shape[0]
    if H.shape != (n, n):
        raise ValueError(f"Expected square matrix, got {H.shape}")
    if not np.all((H == 1) | (H == -1)):
        raise ValueError("Matrix entries must be in {-1, +1}")
    if not np.array_equal(H @ H.T, n * np.eye(n, dtype=int)):
        raise ValueError(f"Orthogonality check H @ H.T == {n}*I failed")


def normalize_hadamard(H: np.ndarray) -> np.ndarray:
    """Normalize a Hadamard matrix so row 0 and col 0 are all +1."""
    M = H.copy().astype(int)
    n = M.shape[0]
    for i in range(n):
        if M[i, 0] == -1:
            M[i] *= -1
    for j in range(n):
        if M[0, j] == -1:
            M[:, j] *= -1
    return M


def to_binary(H: np.ndarray) -> np.ndarray:
    """Map {-1, +1} Hadamard matrix to {0, 1} parity matrix (+1 -> 0, -1 -> 1)."""
    return ((1 - H) // 2).astype(int)


def h4() -> np.ndarray:
    """Sylvester Hadamard matrix H_4."""
    H2 = np.array([[1, 1], [1, -1]], dtype=int)
    H = np.kron(H2, H2)
    verify_hadamard(H)
    return normalize_hadamard(H)


def h8() -> np.ndarray:
    """Sylvester Hadamard matrix H_8."""
    H2 = np.array([[1, 1], [1, -1]], dtype=int)
    H = np.kron(H2, h4())
    verify_hadamard(H)
    return normalize_hadamard(H)


def paley_type1(p: int) -> np.ndarray:
    """Paley Type I Hadamard matrix of order p+1 for prime p ≡ 3 (mod 4)."""
    if p % 4 != 3:
        raise ValueError(f"Paley Type I requires p ≡ 3 (mod 4), got p={p}")
    qr = {(x * x) % p for x in range(1, p)}
    H = np.ones((p + 1, p + 1), dtype=int)
    for i in range(p):
        for j in range(p):
            d = (i - j) % p
            H[i + 1, j + 1] = 1 if (d != 0 and d in qr) else -1
    verify_hadamard(H)
    return normalize_hadamard(H)


def h12() -> np.ndarray:
    """Unique (up to equivalence) Hadamard matrix H_12 via Paley p=11."""
    return paley_type1(11)


def _circulant(row: np.ndarray) -> np.ndarray:
    m = len(row)
    return np.array([[row[(j - i) % m] for j in range(m)] for i in range(m)], dtype=int)


def williamson_h20() -> np.ndarray:
    """Williamson Hadamard matrix of order 20 from 4 symmetric circulant 5x5 blocks."""
    sym_vecs = [
        np.array([a0, a1, a2, a2, a1], dtype=int)
        for a0, a1, a2 in product([-1, 1], repeat=3)
    ]
    circs = [_circulant(v) for v in sym_vecs]
    c2 = [C @ C for C in circs]
    target = 20 * np.eye(5, dtype=int)
    for i in range(len(c2)):
        for j in range(i, len(c2)):
            for k in range(j, len(c2)):
                for l in range(k, len(c2)):
                    if np.array_equal(c2[i] + c2[j] + c2[k] + c2[l], target):
                        A, B, C, D = circs[i], circs[j], circs[k], circs[l]
                        H = np.block([
                            [A, B, C, D],
                            [-B, A, -D, C],
                            [-C, D, A, -B],
                            [-D, -C, B, A],
                        ])
                        verify_hadamard(H)
                        return normalize_hadamard(H)
    raise RuntimeError("Failed to construct Williamson H20")


def find_hall_sets(H: np.ndarray) -> List[Tuple[int, int, int, int]]:
    """Return all 4-row Hall sets (4-row tuples whose Hadamard product sum has |s| == n-8)."""
    n = H.shape[0]
    target = n - 8
    out: List[Tuple[int, int, int, int]] = []
    for r in combinations(range(n), 4):
        s = int(np.sum(H[r[0]] * H[r[1]] * H[r[2]] * H[r[3]]))
        if abs(s) == target:
            out.append(r)
    return out


def hall_set_switch(
    H: np.ndarray,
    rows4: Tuple[int, int, int, int],
    field_idx: int = 0,
) -> np.ndarray:
    """Apply Orrick Hall-set switching on an n ≡ 4 (mod 8) Hadamard matrix."""
    M = H.copy().astype(int)
    n = M.shape[0]
    if n % 8 != 4:
        raise ValueError(f"Hall-set switching requires n ≡ 4 (mod 8), got n={n}")
    p = M[rows4[0]] * M[rows4[1]] * M[rows4[2]] * M[rows4[3]]
    s = int(np.sum(p))
    if abs(s) != n - 8:
        raise ValueError(f"rows4={rows4} is not a Hall set (|sum|={abs(s)} != {n-8})")
    if s < 0:
        M[rows4[0]] *= -1
        p = -p
    hall_cols = [c for c in range(n) if p[c] == -1]
    assert len(hall_cols) == 4

    # Standardize H[rows4, hall_cols] to 2*I_4 - J_4
    if M[rows4[0], hall_cols[0]] == -1:
        M[:, hall_cols[0]] *= -1
    for t in range(1, 4):
        if M[rows4[0], hall_cols[t]] == 1:
            M[:, hall_cols[t]] *= -1
    for r in rows4[1:]:
        if int(np.sum(M[r, hall_cols])) > 0:
            M[r] *= -1
    ordered_cols: List[int] = []
    for r in rows4:
        for c in hall_cols:
            if M[r, c] == 1 and c not in ordered_cols:
                ordered_cols.append(c)
                break
    assert len(ordered_cols) == 4
    expected = 2 * np.eye(4, dtype=int) - np.ones((4, 4), dtype=int)
    assert np.array_equal(M[np.ix_(rows4, ordered_cols)], expected)

    col_sigs = [(1, 1, 1, 1), (1, -1, -1, 1), (1, -1, 1, -1), (-1, -1, 1, 1)]
    other_cols = [c for c in range(n) if c not in ordered_cols]
    F_cols: List[List[int]] = [[] for _ in range(4)]
    for c in other_cols:
        sig = tuple(M[rows4, c].tolist())
        if sig in col_sigs:
            F_cols[col_sigs.index(sig)].append(c)
        else:
            nsig = tuple(-x for x in sig)
            M[:, c] *= -1
            F_cols[col_sigs.index(nsig)].append(c)

    other_rows = [r for r in range(n) if r not in rows4]
    G_rows: List[List[int]] = [[] for _ in range(4)]
    for r in other_rows:
        sig = tuple(M[r, ordered_cols].tolist())
        if sig in col_sigs:
            G_rows[col_sigs.index(sig)].append(r)
        else:
            nsig = tuple(-x for x in sig)
            M[r] *= -1
            G_rows[col_sigs.index(nsig)].append(r)

    # Negate F_i and G_i
    for r in rows4:
        M[r, F_cols[field_idx]] *= -1
    for r in G_rows[field_idx]:
        M[r, ordered_cols] *= -1

    verify_hadamard(M)
    return normalize_hadamard(M)


def four_row_profile(H: np.ndarray) -> Dict[int, int]:
    """Distribution of |sum_c H[r1,c]*H[r2,c]*H[r3,c]*H[r4,c]| over all 4-row tuples."""
    n = H.shape[0]
    cnt: Counter[int] = Counter()
    for r1, r2, r3, r4 in combinations(range(n), 4):
        s = abs(int(np.sum(H[r1] * H[r2] * H[r3] * H[r4])))
        cnt[s] += 1
    return dict(sorted(cnt.items()))


def five_row_profile(H: np.ndarray) -> Dict[int, int]:
    """Distribution of |sum_c prod_{i=1..5} H[r_i,c]| over all 5-row tuples."""
    n = H.shape[0]
    rows_arr = np.array(list(combinations(range(n), 5)), dtype=int)
    P = (
        H[rows_arr[:, 0]]
        * H[rows_arr[:, 1]]
        * H[rows_arr[:, 2]]
        * H[rows_arr[:, 3]]
        * H[rows_arr[:, 4]]
    )
    sums = np.abs(P.sum(axis=1))
    return dict(sorted(Counter(int(x) for x in sums).items()))


def six_row_hall_set_profile(H: np.ndarray) -> Dict[int, int]:
    """Distribution of how many 4-row Hall sets are contained inside each 6-row subset.

    For order 20, all 3 Marshall Hall classes share the same 4-row inner product profile
    {4: 4560, 12: 285} and the same 5-row profile, whereas this exact Hadamard-equivalence
    invariant strictly separates all 3 classes:
      - Hall-I  (Paley p=19):     {0: 10830, 1: 22230, 2: 5130, 3: 570}
      - Hall-II (Williamson 4x5): {0: 10080, 1: 24480, 2: 2880, 3: 1320}
      - Hall-III (Hall-switched): {0: 10560, 1: 23040, 2: 4320, 3: 840}
    """
    n = H.shape[0]
    target = n - 8
    hall_mask = np.zeros((n, n, n, n), dtype=np.uint8)
    for r in combinations(range(n), 4):
        if abs(int(np.sum(H[r[0]] * H[r[1]] * H[r[2]] * H[r[3]]))) == target:
            hall_mask[r[0], r[1], r[2], r[3]] = 1
    cnt: Counter[int] = Counter()
    for a, b, c, d, e, f in combinations(range(n), 6):
        k = (
            hall_mask[a, b, c, d] + hall_mask[a, b, c, e] + hall_mask[a, b, c, f]
            + hall_mask[a, b, d, e] + hall_mask[a, b, d, f] + hall_mask[a, b, e, f]
            + hall_mask[a, c, d, e] + hall_mask[a, c, d, f] + hall_mask[a, c, e, f]
            + hall_mask[a, d, e, f]
            + hall_mask[b, c, d, e] + hall_mask[b, c, d, f] + hall_mask[b, c, e, f]
            + hall_mask[b, d, e, f]
            + hall_mask[c, d, e, f]
        )
        cnt[int(k)] += 1
    return dict(sorted(cnt.items()))


def row_deleted_hall_signature(H: np.ndarray, drop_row: int) -> Tuple[Tuple[int, int], ...]:
    """Equivalence invariant of the 19x20 submatrix obtained by deleting one row of H20."""
    n = H.shape[0]
    keep = [i for i in range(n) if i != drop_row]
    M = H[keep]
    m = M.shape[0]
    # Use 4-row generalized inner product count on all 20 cols AND on binary E22 degree spectrum
    B = to_binary(M)
    # Count exact per-row E22 degree (number of even 2x2 submatrices using that row)
    # Note: for two rows i, j, let w = popcount(B[i] ^ B[j]); even 2x2 = C(w,2) + C(20-w,2).
    # In a Hadamard matrix, w=10 for all pairs, so every row has same degree.
    # Instead use 6-row Hall-set containment on the remaining 19 rows!
    hall_mask = np.zeros((m, m, m, m), dtype=np.uint8)
    for r in combinations(range(m), 4):
        if abs(int(np.sum(M[r[0]] * M[r[1]] * M[r[2]] * M[r[3]]))) == n - 8:
            hall_mask[r[0], r[1], r[2], r[3]] = 1
    # Count Hall sets per remaining row (first-order) + 6-row Hall-set distribution
    cnt6: Counter[int] = Counter()
    for a, b, c, d, e, f in combinations(range(m), 6):
        k = (
            hall_mask[a, b, c, d] + hall_mask[a, b, c, e] + hall_mask[a, b, c, f]
            + hall_mask[a, b, d, e] + hall_mask[a, b, d, f] + hall_mask[a, b, e, f]
            + hall_mask[a, c, d, e] + hall_mask[a, c, d, f] + hall_mask[a, c, e, f]
            + hall_mask[a, d, e, f]
            + hall_mask[b, c, d, e] + hall_mask[b, c, d, f] + hall_mask[b, c, e, f]
            + hall_mask[b, d, e, f]
            + hall_mask[c, d, e, f]
        )
        cnt6[int(k)] += 1
    _ = B
    return tuple(sorted(cnt6.items()))


def h20_hall_classes() -> Dict[str, dict]:
    """Construct and certify all 3 Marshall Hall equivalence classes of order-20 Hadamard matrices."""
    H_pal = paley_type1(19)
    H_will = williamson_h20()
    hsets_pal = find_hall_sets(H_pal)
    H_sw = hall_set_switch(H_pal, hsets_pal[0], field_idx=0)

    entries = [
        ("hall_1_paley", "Hall-I (Paley p=19)", H_pal),
        ("hall_2_williamson", "Hall-II (Williamson 4x5)", H_will),
        ("hall_3_switched", "Hall-III (Hall-set switched Paley)", H_sw),
    ]
    result: Dict[str, dict] = {}
    seen_sig = set()
    for cid, label, M in entries:
        verify_hadamard(M)
        p4 = four_row_profile(M)
        p5 = five_row_profile(M)
        p6h = six_row_hall_set_profile(M)
        sig = tuple(sorted(p6h.items()))
        if sig in seen_sig:
            raise AssertionError(f"Duplicate H20 equivalence class invariant for {cid}")
        seen_sig.add(sig)
        result[cid] = {
            "id": cid,
            "label": label,
            "matrix": M,
            "binary": to_binary(M),
            "four_row_profile": p4,
            "five_row_profile": p5,
            "six_row_hall_set_profile": p6h,
        }
    assert len(result) == 3
    return result


def count_parity_edges(A: np.ndarray) -> Tuple[int, Tuple[int, int, int]]:
    """Return (total_edges, (e40, e04, e22)) for the Giraud/Sidorenko parity 4-graph of A."""
    n, m = A.shape
    e40 = (n * (n - 1) * (n - 2) * (n - 3)) // 24
    e04 = (m * (m - 1) * (m - 2) * (m - 3)) // 24
    e22 = 0
    for i in range(n):
        for j in range(i + 1, n):
            row_sum = (A[i] ^ A[j])
            ones = int(np.sum(row_sum))
            zeros = m - ones
            e22 += (ones * (ones - 1)) // 2 + (zeros * (zeros - 1)) // 2
    return e40 + e04 + e22, (e40, e04, e22)


def optimal_small_t_n_5_4(n: int) -> Tuple[np.ndarray, int, Tuple[int, int, int]]:
    """Return (binary_matrix_A, edge_count, (e40, e04, e22)) attaining exact T(n,5,4).

    Exact values for n in {4,5,6,7,8,9,10}: {0, 1, 3, 7, 14, 30, 50}.
    """
    specs = {
        4: np.array([[0, 1], [0, 0]], dtype=int),
        5: np.array([[1, 0, 0], [0, 1, 0]], dtype=int),
        6: np.eye(3, dtype=int),
        7: np.eye(3, 4, dtype=int),
        8: to_binary(h4()),
        9: np.eye(4, 5, dtype=int),
        10: np.eye(5, dtype=int),
    }
    expected = {4: 0, 5: 1, 6: 3, 7: 7, 8: 14, 9: 30, 10: 50}
    if n not in specs:
        raise ValueError(f"Unsupported n={n}; expected one of 4..10")
    A = specs[n]
    total, parts = count_parity_edges(A)
    assert total == expected[n], f"n={n}: got {total}, expected {expected[n]}"
    return A, total, parts
