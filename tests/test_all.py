"""End-to-end automated test suite for twlottopick."""

from __future__ import annotations

import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

from core import constructions as C
from core import economics as E
from core import hadamard as H
from core import unrank as U

CATALOG_PATH = ROOT / "data" / "catalog.json"
VERIFIER_BIN = ROOT / "cpp" / "verifier"
CLI_PATH = ROOT / "cli.py"

EXPECTED_COUNTS = {
    (39, 2): 171,
    (49, 2): 216,
    (39, 3): 2100,
    (49, 3): 2679,
    (39, 4): 24111,
    (49, 4): 30797,
}


def assert_valid_bets(tc: unittest.TestCase, bets, v: int, k: int, expected_count: int) -> None:
    tc.assertEqual(len(bets), expected_count)
    seen = set()
    for b in bets:
        t = tuple(b)
        tc.assertEqual(len(t), k)
        tc.assertEqual(list(t), sorted(set(t)))
        tc.assertTrue(all(1 <= x <= v for x in t))
        tc.assertNotIn(t, seen)
        seen.add(t)


def run_cpp_verifier(game: int, pick: int, bets) -> dict:
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False, encoding="utf-8") as tmp:
        json.dump({"game": game, "pick": pick, "bets": [list(b) for b in bets]}, tmp)
        tmp_path = Path(tmp.name)
    try:
        proc = subprocess.run(
            [str(VERIFIER_BIN), "--game", str(game), "--pick", str(pick), "--input", str(tmp_path), "--json-out"],
            capture_output=True,
            text=True,
            check=True,
        )
        return json.loads(proc.stdout)
    finally:
        tmp_path.unlink(missing_ok=True)


class TestCoreAndHadamard(unittest.TestCase):
    def test_hadamard_h20_classes_inequivalent(self) -> None:
        classes = H.h20_hall_classes()
        self.assertEqual(len(classes), 3)
        profiles = set()
        for name, info in classes.items():
            mat = info["matrix"]
            self.assertEqual(mat.shape, (20, 20))
            H.verify_hadamard(mat)
            prof = tuple(sorted(H.six_row_hall_set_profile(mat).items()))
            profiles.add(prof)
        self.assertEqual(len(profiles), 3, "All 3 Marshall Hall H20 classes must have distinct 6-row profiles")

    def test_small_t_n_5_4_exact(self) -> None:
        expected = {4: 0, 5: 1, 6: 3, 7: 7, 8: 14, 9: 30, 10: 50}
        for n, exp_e in expected.items():
            _, edges, _ = H.optimal_small_t_n_5_4(n)
            self.assertEqual(edges, exp_e)

    def test_canonical_counts_and_validity(self) -> None:
        assert_valid_bets(self, C.build_39_pick_2(), 39, 2, 171)
        assert_valid_bets(self, C.build_49_pick_2(), 49, 2, 216)
        assert_valid_bets(self, C.build_39_pick_3(), 39, 3, 2100)
        assert_valid_bets(self, C.build_49_pick_3_family_a((10,)), 49, 3, 2679)
        assert_valid_bets(self, C.build_49_pick_3_family_b((10,)), 49, 3, 2679)
        assert_valid_bets(self, C.build_49_pick_3_family_c((10, 10, 10, 10, 9)), 49, 3, 2679)
        assert_valid_bets(self, C.build_49_pick_3_family_c((9, 10, 10, 9, 11)), 49, 3, 2679)
        assert_valid_bets(self, C.build_39_pick_4("hall_1_paley", 0), 39, 4, 24111)
        assert_valid_bets(self, C.build_39_pick_4("hall_2_williamson", 0), 39, 4, 24111)
        assert_valid_bets(self, C.build_39_pick_4("hall_3_switched", 0), 39, 4, 24111)
        bets49_4, info = C.build_49_pick_4()
        assert_valid_bets(self, bets49_4, 49, 4, 30797)
        self.assertEqual(info["total"], 30797)


class TestUnranking(unittest.TestCase):
    def test_pick2_exact_counts(self) -> None:
        self.assertEqual(U.pick2_total_solutions(39), 196056702961398759480)
        self.assertEqual(U.pick2_total_solutions(49), 402789797982510165934296910320)

    def test_pick2_bijection_and_endpoints(self) -> None:
        for game in (39, 49):
            total = U.pick2_total_solutions(game)
            seen = set()
            for idx in range(25):
                blocks, bets = U.unrank_pick2(game, idx)
                self.assertEqual(U.rank_partition(blocks), idx)
                sig = frozenset(bets)
                self.assertNotIn(sig, seen)
                seen.add(sig)
                assert_valid_bets(self, bets, game, 2, EXPECTED_COUNTS[(game, 2)])
            # Test last valid index
            last_blocks, last_bets = U.unrank_pick2(game, total - 1)
            self.assertEqual(U.rank_partition(last_blocks), total - 1)
            assert_valid_bets(self, last_bets, game, 2, EXPECTED_COUNTS[(game, 2)])

    def test_random_shuffle_distinct_and_valid(self) -> None:
        b0 = C.build_39_pick_2()
        b1, _ = U.random_shuffle_solution(b0, 39, seed="alpha")
        b2, _ = U.random_shuffle_solution(b0, 39, seed="beta")
        assert_valid_bets(self, b1, 39, 2, 171)
        assert_valid_bets(self, b2, 39, 2, 171)
        self.assertNotEqual(frozenset(b1), frozenset(b2))


class TestExhaustiveCppVerifier(unittest.TestCase):
    def test_shuffled_and_unranked_39_all_modes(self) -> None:
        _, b39_2 = U.unrank_pick2(39, 123456789012345)
        b39_3, _ = U.random_shuffle_solution(C.build_39_pick_3(complement=True), 39, seed=42)
        b39_4, _ = U.random_shuffle_solution(C.build_39_pick_4("hall_2_williamson", 0), 39, seed=99)
        for pick, bets in [(2, b39_2), (3, b39_3), (4, b39_4)]:
            res = run_cpp_verifier(39, pick, bets)
            self.assertEqual(res["total_draws"], 575757)
            self.assertEqual(res["uncovered_draws"], 0)
            self.assertGreaterEqual(res["min_hits"], 1)

    def test_shuffled_and_unranked_49_all_modes(self) -> None:
        _, b49_2 = U.unrank_pick2(49, 98765432109876543210)
        b49_3_ring, _ = U.random_shuffle_solution(C.build_49_pick_3_family_c((9, 10, 10, 9, 11)), 49, seed=7)
        b49_4, _ = U.random_shuffle_solution(C.build_49_pick_4()[0], 49, seed=13)
        for pick, bets in [(2, b49_2), (3, b49_3_ring), (4, b49_4)]:
            res = run_cpp_verifier(49, pick, bets)
            self.assertEqual(res["total_draws"], 13983816)
            self.assertEqual(res["uncovered_draws"], 0)
            self.assertGreaterEqual(res["min_hits"], 1)


class TestCatalogAndCLI(unittest.TestCase):
    def test_catalog_integrity(self) -> None:
        with CATALOG_PATH.open("r", encoding="utf-8") as f:
            cat = json.load(f)
        for gk, exp in [
            ("39_2", 171), ("49_2", 216), ("39_3", 2100),
            ("49_3", 2679), ("39_4", 24111), ("49_4", 30797),
        ]:
            g = cat["games"][gk]
            val = g["exact_value"] if g["exact_value"] is not None else g["best_known_ub"]
            self.assertEqual(val, exp)
            self.assertEqual(g["verification"]["uncovered_draws"], 0)

    def test_cli_commands(self) -> None:
        p1 = subprocess.run([sys.executable, str(CLI_PATH), "summary"], capture_output=True, text=True, check=True)
        self.assertIn("171", p1.stdout)
        self.assertIn("30,797", p1.stdout)
        p2 = subprocess.run(
            [sys.executable, str(CLI_PATH), "check-draw", "--game", "39", "--pick", "2", "--draw", "4,5,11,21,31"],
            capture_output=True, text=True, check=True,
        )
        data = json.loads(p2.stdout)
        self.assertGreaterEqual(data["winning_bets_count"], 1)
        p3 = subprocess.run(
            [sys.executable, str(CLI_PATH), "generate", "--game", "49", "--pick", "2", "--index", "5", "--format", "slips"],
            capture_output=True, text=True, check=True,
        )
        self.assertIn("Slip 5", p3.stdout)


if __name__ == "__main__":
    unittest.main()
