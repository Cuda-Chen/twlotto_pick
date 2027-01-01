"""Exact BigInt bijective unranking for pick-2 covering designs and permutation unranking."""

from __future__ import annotations

import hashlib
import math
import random
from typing import Dict, List, Optional, Sequence, Tuple


def count_unordered_partitions(sizes: Sequence[int]) -> int:
    """Exact count of unordered set partitions of {1..n} with given block sizes."""
    n = sum(sizes)
    denom = 1
    freq: Dict[int, int] = {}
    for s in sizes:
        denom *= math.factorial(s)
        freq[s] = freq.get(s, 0) + 1
    for c in freq.values():
        denom *= math.factorial(c)
    return math.factorial(n) // denom


TOTAL_39_PICK_2 = count_unordered_partitions((10, 10, 10, 9))
TOTAL_49_PICK_2 = count_unordered_partitions((10, 10, 10, 10, 9))

assert TOTAL_39_PICK_2 == 196_056_702_961_398_759_480
assert TOTAL_49_PICK_2 == 402_789_797_982_510_165_934_296_910_320


def _unrank_combination(n: int, r: int, rank: int) -> Tuple[List[int], List[int]]:
    """Return (chosen_r_indices, remaining_indices) from range(n) for 0 <= rank < C(n,r)."""
    chosen: List[int] = []
    remaining: List[int] = []
    rem = rank
    need = r
    for i in range(n):
        if need == 0:
            remaining.append(i)
            continue
        left = n - i - 1
        c = math.comb(left, need - 1) if left >= need - 1 else 0
        if rem < c:
            chosen.append(i)
            need -= 1
        else:
            rem -= c
            remaining.append(i)
    assert need == 0
    return chosen, remaining


def _rank_combination(n: int, chosen_indices: Sequence[int]) -> int:
    """Inverse of _unrank_combination."""
    r = len(chosen_indices)
    rank = 0
    prev = -1
    for idx_pos, x in enumerate(chosen_indices):
        need = r - idx_pos
        for y in range(prev + 1, x):
            left = n - y - 1
            rank += math.comb(left, need - 1)
        prev = x
    return rank


def unrank_partition(sizes: Sequence[int], index: int) -> List[List[int]]:
    """Canonical BigInt bijection from [0, count_unordered_partitions(sizes))
    to unordered partitions of [1..sum(sizes)] into blocks of given sizes.

    Rule for canonical ordering:
      - Among equal-sized remaining blocks, the next block MUST contain the smallest
        remaining element (so all equal-sized blocks are uniquely ordered by their min element).
      - If the unique-size block (size 9) is present, we choose the first block size
        whose canonical representative contains min(remaining): specifically, fix the
        smallest remaining element to belong to the first group-type (size 10 vs size 9)
        by counting how many completions put min(rem) in a size-10 block vs size-9 block!
    """
    counts: Dict[int, int] = {}
    for s in sizes:
        counts[s] = counts.get(s, 0) + 1
    total = count_unordered_partitions(sizes)
    if not (0 <= index < total):
        raise ValueError(f"index {index} out of range [0, {total})")

    # Sorted distinct sizes descending (e.g. [10, 9])
    rem_items = list(range(1, sum(sizes) + 1))
    rem_counts = dict(counts)
    blocks: List[List[int]] = []
    idx = index

    while rem_items:
        anchor = rem_items[0]
        rest = rem_items[1:]
        available_sizes = sorted(k for k, v in rem_counts.items() if v > 0)
        # Partition choices by which block size contains `anchor`
        chosen_size = None
        for s in available_sizes:
            # Remaining multiset after removing one block of size s
            next_counts = dict(rem_counts)
            next_counts[s] -= 1
            if next_counts[s] == 0:
                del next_counts[s]
            next_sizes = []
            for k, v in next_counts.items():
                next_sizes.extend([k] * v)
            ways_choose = math.comb(len(rest), s - 1)
            ways_rest = count_unordered_partitions(next_sizes) if next_sizes else 1
            branch = ways_choose * ways_rest
            if idx < branch:
                chosen_size = s
                comb_rank, sub_idx = divmod(idx, ways_rest)
                chosen_pos, left_pos = _unrank_combination(len(rest), s - 1, comb_rank)
                block = [anchor] + [rest[p] for p in chosen_pos]
                blocks.append(block)
                rem_items = [rest[p] for p in left_pos]
                rem_counts = next_counts
                idx = sub_idx
                break
            idx -= branch
        assert chosen_size is not None

    return blocks


def rank_partition(blocks: Sequence[Sequence[int]]) -> int:
    """Exact inverse of unrank_partition."""
    rem_blocks = [sorted(b) for b in blocks]
    rem_items = sorted(x for b in rem_blocks for x in b)
    rem_counts: Dict[int, int] = {}
    for b in rem_blocks:
        rem_counts[len(b)] = rem_counts.get(len(b), 0) + 1

    index = 0
    while rem_blocks:
        anchor = rem_items[0]
        rest = rem_items[1:]
        # Locate block containing anchor
        target_bi = next(i for i, b in enumerate(rem_blocks) if b[0] == anchor)
        target_block = rem_blocks[target_bi]
        s_target = len(target_block)

        available_sizes = sorted(k for k, v in rem_counts.items() if v > 0)
        for s in available_sizes:
            next_counts = dict(rem_counts)
            next_counts[s] -= 1
            if next_counts[s] == 0:
                del next_counts[s]
            next_sizes = []
            for k, v in next_counts.items():
                next_sizes.extend([k] * v)
            ways_choose = math.comb(len(rest), s - 1)
            ways_rest = count_unordered_partitions(next_sizes) if next_sizes else 1
            if s < s_target:
                index += ways_choose * ways_rest
            else:
                pos_map = {val: i for i, val in enumerate(rest)}
                chosen_pos = [pos_map[x] for x in target_block[1:]]
                comb_rank = _rank_combination(len(rest), chosen_pos)
                index += comb_rank * ways_rest
                # Recurse conceptually
                rem_blocks = [b for i, b in enumerate(rem_blocks) if i != target_bi]
                chosen_set = set(target_block)
                rem_items = [x for x in rem_items if x not in chosen_set]
                rem_counts = next_counts
                break
    return index


def partition_to_bets(blocks: Sequence[Sequence[int]]) -> List[Tuple[int, int]]:
    """Expand partition blocks into sorted list of all intra-block pairs (1-indexed)."""
    bets: List[Tuple[int, int]] = []
    for b in blocks:
        sb = sorted(b)
        for i in range(len(sb)):
            for j in range(i + 1, len(sb)):
                bets.append((sb[i], sb[j]))
    bets.sort()
    return bets


def unrank_pick2(game: int, index: int) -> Tuple[List[List[int]], List[Tuple[int, int]]]:
    """Bijectively unrank a pick-2 optimal solution for game in {39, 49}."""
    if game == 39:
        blocks = unrank_partition((10, 10, 10, 9), index)
    elif game == 49:
        blocks = unrank_partition((10, 10, 10, 10, 9), index)
    else:
        raise ValueError(f"Unsupported game={game}")
    return blocks, partition_to_bets(blocks)


def unrank_permutation(n: int, index: int) -> List[int]:
    """Exact Lehmer / factorial-number-system permutation unranking of [1..n]."""
    total = math.factorial(n)
    if not (0 <= index < total):
        raise ValueError(f"Permutation index {index} out of range [0, {n}!)")
    pool = list(range(1, n + 1))
    perm: List[int] = []
    rem = index
    for k in range(n, 0, -1):
        fact = math.factorial(k - 1)
        q, rem = divmod(rem, fact)
        perm.append(pool.pop(q))
    return perm


def apply_vertex_permutation(
    bets: Sequence[Sequence[int]],
    perm: Sequence[int],
) -> List[Tuple[int, ...]]:
    """Apply 1-indexed permutation (ball i -> perm[i-1]) to a list of bets."""
    return sorted(tuple(sorted(perm[x - 1] for x in b)) for b in bets)


def random_shuffle_solution(
    bets: Sequence[Sequence[int]],
    v: int,
    seed: Optional[int | str] = None,
) -> Tuple[List[Tuple[int, ...]], List[int]]:
    """Deterministically (if seed provided) or cryptographically relabel balls 1..v."""
    if seed is None:
        rng = random.SystemRandom()
    else:
        if isinstance(seed, str):
            seed_int = int.from_bytes(hashlib.sha256(seed.encode("utf-8")).digest(), "big")
        else:
            seed_int = int(seed)
        rng = random.Random(seed_int)
    perm = list(range(1, v + 1))
    rng.shuffle(perm)
    return apply_vertex_permutation(bets, perm), perm


def pick2_total_solutions(game: int) -> int:
    if game == 39:
        return TOTAL_39_PICK_2
    if game == 49:
        return TOTAL_49_PICK_2
    raise ValueError(f"Unsupported game={game}")
