#!/usr/bin/env python3
"""Unified CLI for twlottopick (39 樂合彩 & 49 樂合彩, pick-2 / pick-3 / pick-4)."""

from __future__ import annotations

import argparse
import csv
import io
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

from core import constructions as C
from core import economics as E
from core import unrank as U

CATALOG_PATH = ROOT / "data" / "catalog.json"
VERIFIER_BIN = ROOT / "cpp" / "verifier"


def load_catalog() -> dict:
    with CATALOG_PATH.open("r", encoding="utf-8") as f:
        return json.load(f)


def game_key(game: int, pick: int) -> str:
    return f"{game}_{pick}"


def get_class_entry(cat: dict, game: int, pick: int, class_id: Optional[str]) -> dict:
    g = cat["games"][game_key(game, pick)]
    classes = g["structural_classes"]
    if not class_id or class_id == "canonical":
        return classes[0]
    for c in classes:
        if c["class_id"] == class_id:
            return c
    raise ValueError(f"Unknown class_id '{class_id}' for {game}-pick-{pick}. Use 'list-classes' to see valid IDs.")


def build_bets_for_class(game: int, pick: int, class_entry: dict) -> Tuple[List[Tuple[int, ...]], dict]:
    cid = class_entry["class_id"]
    if (game, pick) == (39, 2):
        bets = C.build_39_pick_2()
        return bets, {"class_id": cid, "label": class_entry.get("label", ""), "partition_sizes": [10, 10, 10, 9]}
    if (game, pick) == (49, 2):
        bets = C.build_49_pick_2()
        return bets, {"class_id": cid, "label": class_entry.get("label", ""), "partition_sizes": [10, 10, 10, 10, 9]}
    if (game, pick) == (39, 3):
        bets = C.build_39_pick_3(
            ns=class_entry.get("ns"),
            ds=class_entry.get("ds"),
            complement=bool(class_entry.get("complement", False)),
        )
        return bets, {"class_id": cid, "label": class_entry.get("label", ""), "ns": class_entry.get("ns"), "ds": class_entry.get("ds")}
    if (game, pick) == (49, 3):
        fam = class_entry.get("family", "")
        if "Family A" in fam:
            bets = C.build_49_pick_3_family_a(tuple(class_entry["composition"]))
        elif "Family B" in fam:
            bets = C.build_49_pick_3_family_b(tuple(class_entry["composition"]))
        elif "Family C" in fam:
            bets = C.build_49_pick_3_family_c(tuple(class_entry["sizes"]))
        else:
            raise ValueError(f"Unrecognized 49-pick-3 family: {fam}")
        return bets, {"class_id": cid, "label": class_entry.get("label", ""), "family": fam}
    if (game, pick) == (39, 4):
        bets = C.build_39_pick_4(
            hall_class=class_entry["hall_class"],
            drop_row=int(class_entry.get("representative_drop_row", 0)),
        )
        return bets, {
            "class_id": cid,
            "label": class_entry.get("hall_label", cid),
            "hall_class": class_entry["hall_class"],
            "drop_row": int(class_entry.get("representative_drop_row", 0)),
        }
    if (game, pick) == (49, 4):
        plane_choices = None
        if class_entry.get("plane_choices"):
            plane_choices = [tuple(p) for p in class_entry["plane_choices"]]
        bets, info = C.build_49_pick_4(
            weights=tuple(class_entry["weights"]),
            plane_choices=plane_choices,
        )
        return bets, {"class_id": cid, "label": class_entry.get("label", ""), "weights": class_entry["weights"], "info": info}
    raise ValueError(f"Unsupported game/pick: {game}-pick-{pick}")


def format_bets(bets: Sequence[Sequence[int]], fmt: str, game: int, pick: int, meta: dict) -> str:
    if fmt == "json":
        payload = {
            "game": game,
            "pick": pick,
            "draw_size": 5 if game == 39 else 6,
            "num_bets": len(bets),
            "meta": meta,
            "bets": [list(b) for b in bets],
        }
        return json.dumps(payload, ensure_ascii=False, indent=2)
    if fmt == "csv":
        buf = io.StringIO()
        w = csv.writer(buf)
        w.writerow([f"b{i+1}" for i in range(pick)])
        for b in bets:
            w.writerow(b)
        return buf.getvalue()
    if fmt == "txt":
        lines = [f"# twlottopick {game}樂合彩 pick-{pick} | {len(bets)} bets | class={meta.get('class_id', 'canonical')}"]
        for i, b in enumerate(bets, 1):
            lines.append(f"{i:5d}: " + " ".join(f"{x:02d}" for x in b))
        return "\n".join(lines) + "\n"
    if fmt == "slips":
        if pick == 2:
            # Show practical system-bet slips (包牌)
            blocks = meta.get("blocks")
            if not blocks:
                # Recover clique partition from bets
                adj: Dict[int, set] = {i: set() for i in range(1, game + 1)}
                for u, v in bets:
                    adj[u].add(v)
                    adj[v].add(u)
                seen = set()
                blocks = []
                for i in range(1, game + 1):
                    if i not in seen:
                        comp = sorted([i] + list(adj[i]))
                        blocks.append(comp)
                        seen.update(comp)
            lines = [f"# Taiwan Lottery System-Bet Slips (系統包牌) — {game}樂合彩 二合 ({len(bets)} bets, NT${len(bets)*25:,})"]
            for idx, blk in enumerate(blocks, 1):
                c = len(blk) * (len(blk) - 1) // 2
                lines.append(f"Slip {idx} ({len(blk)} numbers -> {c} bets, NT${c*25:,}): " + " ".join(f"{x:02d}" for x in blk))
            return "\n".join(lines) + "\n"
        return format_bets(bets, "txt", game, pick, meta)
    raise ValueError(f"Unknown format: {fmt}")


def cmd_summary(args: argparse.Namespace) -> None:
    cat = load_catalog()
    header = f"{'Game':<18} {'T(v,p,k)':<12} {'Bets':>8} {'Cost (NT$)':>12} {'LB':>8} {'Classes':>8} {'Status':<36} {'BE Prob':>9}"
    print(header)
    print("-" * len(header))
    for gk in ["39_2", "49_2", "39_3", "49_3", "39_4", "49_4"]:
        g = cat["games"][gk]
        v, p, k = g["game"], g["draw_size"], g["pick"]
        bets = g["exact_value"] if g["exact_value"] is not None else g["best_known_ub"]
        lb = g.get("lower_bound") or g.get("kns_lb")
        be_prob = g["economics"]["break_even_prob_cash"] * 100.0
        n_cls = len(g["structural_classes"])
        print(f"{g['name']:<18} T({v},{p},{k}){'':<2} {bets:>8,} {bets*25:>12,} {lb:>8,} {n_cls:>8} {g['status']:<36} {be_prob:>8.3f}%")
    print("\nExternal benchmarks:")
    bm = cat.get("external_benchmarks", {})
    if isinstance(bm, dict):
        print(f"  - 今彩539 (twlotto.vercel.app): {bm.get('jincai_539_bets')} bets")
        print(f"  - 大樂透 (twlotto.vercel.app, with bonus): {bm.get('big_lotto_649_bets')} bets")
        print(f"  - 威力彩 (twlotto.vercel.app): {bm.get('power_lotto_bets')} bets")
        print(f"  - UK National Lottery 6/59 (Cushing & Stewart 2023): {bm.get('uk_6_59_bets')} bets")


def cmd_list_classes(args: argparse.Namespace) -> None:
    cat = load_catalog()
    keys = [game_key(args.game, args.pick)] if (args.game and args.pick) else [
        gk for gk in ["39_2", "49_2", "39_3", "49_3", "39_4", "49_4"]
        if (args.game is None or cat["games"][gk]["game"] == args.game)
        and (args.pick is None or cat["games"][gk]["pick"] == args.pick)
    ]
    for gk in keys:
        g = cat["games"][gk]
        classes = g["structural_classes"]
        print(f"\n=== {g['name']} ({gk}): {len(classes)} non-isomorphic class(es) ===")
        limit = args.limit if args.limit > 0 else len(classes)
        for c in classes[:limit]:
            inv = c.get("invariants", {})
            bets = inv.get("num_bets") or c.get("representative_bets_count")
            deg = inv.get("vertex_degree_spectrum") or inv.get("degree_spectrum")
            lbl = c.get("label") or c.get("hall_label") or ""
            print(f"  - {c['class_id']:<28} bets={bets}  label={lbl}")
            if deg:
                print(f"      deg_spectrum={deg}")
        if len(classes) > limit:
            print(f"  ... ({len(classes) - limit} more; pass --limit 0 to show all)")


def cmd_generate(args: argparse.Namespace) -> None:
    cat = load_catalog()
    entry = get_class_entry(cat, args.game, args.pick, args.class_id)
    v = args.game

    if args.first and args.first > 0:
        if args.pick != 2:
            outputs = []
            base_bets, meta = build_bets_for_class(args.game, args.pick, entry)
            for idx in range(args.first):
                perm = U.unrank_permutation(v, idx)
                bets = U.apply_vertex_permutation(base_bets, perm)
                outputs.append({"index": str(idx), "perm": perm, "num_bets": len(bets), "bets": [list(b) for b in bets]})
            text = json.dumps({"game": args.game, "pick": args.pick, "class_id": entry["class_id"], "count": len(outputs), "solutions": outputs}, indent=2)
        else:
            outputs = []
            for idx in range(args.first):
                blocks, bets = U.unrank_pick2(args.game, idx)
                outputs.append({"index": str(idx), "blocks": blocks, "num_bets": len(bets), "bets": [list(b) for b in bets]})
            text = json.dumps({"game": args.game, "pick": args.pick, "class_id": entry["class_id"], "count": len(outputs), "solutions": outputs}, indent=2)
    else:
        meta: dict = {}
        if args.index is not None:
            idx = int(args.index)
            if idx < 0:
                raise ValueError("--index must be non-negative")
            if args.pick == 2:
                total = U.pick2_total_solutions(args.game)
                if idx >= total:
                    raise ValueError(f"--index must be < {total}")
                blocks, bets = U.unrank_pick2(args.game, idx)
                meta = {"class_id": entry["class_id"], "index": str(idx), "total_solutions": str(total), "blocks": blocks}
            else:
                base_bets, meta = build_bets_for_class(args.game, args.pick, entry)
                perm = U.unrank_permutation(v, idx)
                bets = U.apply_vertex_permutation(base_bets, perm)
                meta["index"] = str(idx)
                meta["permutation"] = perm
        else:
            bets, meta = build_bets_for_class(args.game, args.pick, entry)
            if args.shuffle:
                bets, perm = U.random_shuffle_solution(bets, v, seed=args.seed)
                meta["shuffled"] = True
                meta["seed"] = args.seed
                meta["permutation"] = perm
                if args.pick == 2:
                    # Recompute blocks under permutation
                    adj: Dict[int, set] = {i: set() for i in range(1, v + 1)}
                    for a, b in bets:
                        adj[a].add(b)
                        adj[b].add(a)
                    seen = set()
                    blocks = []
                    for i in range(1, v + 1):
                        if i not in seen:
                            comp = sorted([i] + list(adj[i]))
                            blocks.append(comp)
                            seen.update(comp)
                    meta["blocks"] = sorted(blocks, key=lambda blk: (-len(blk), blk[0]))
        text = format_bets(bets, args.format, args.game, args.pick, meta)

    if args.output:
        out_path = Path(args.output)
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(text, encoding="utf-8")
        print(f"Wrote {out_path} ({len(text):,} bytes)")
    else:
        sys.stdout.write(text)


def cmd_verify(args: argparse.Namespace) -> None:
    if not VERIFIER_BIN.exists():
        raise FileNotFoundError(f"C++ verifier not found at {VERIFIER_BIN}. Run `make` in cpp/.")
    proc = subprocess.run(
        [str(VERIFIER_BIN), "--game", str(args.game), "--pick", str(args.pick), "--input", str(args.input), "--json-out"],
        capture_output=True,
        text=True,
        check=True,
    )
    print(proc.stdout.strip())


def cmd_check_draw(args: argparse.Namespace) -> None:
    draw = sorted(int(x.strip()) for x in args.draw.split(",") if x.strip())
    expected_p = 5 if args.game == 39 else 6
    if len(draw) != expected_p or len(set(draw)) != expected_p or any(x < 1 or x > args.game for x in draw):
        raise ValueError(f"Draw must be {expected_p} distinct integers in 1..{args.game}, got {draw}")
    cat = load_catalog()
    entry = get_class_entry(cat, args.game, args.pick, args.class_id)
    if args.index is not None and args.pick == 2:
        blocks, bets = U.unrank_pick2(args.game, int(args.index))
    else:
        bets, _ = build_bets_for_class(args.game, args.pick, entry)
        if args.index is not None:
            perm = U.unrank_permutation(args.game, int(args.index))
            bets = U.apply_vertex_permutation(bets, perm)
    draw_set = set(draw)
    winners = [list(b) for b in bets if set(b).issubset(draw_set)]
    econ = E.evaluate_economics(args.game, args.pick, len(bets))
    gross_per = econ["cash_payout"]["gross_prize"]
    cash_net_per = econ["cash_payout"]["net_prize"]
    check_net_per = econ["check_payout"]["net_prize"]
    result = {
        "game": args.game,
        "pick": args.pick,
        "class_id": entry["class_id"],
        "index": args.index,
        "draw": draw,
        "total_bets": len(bets),
        "cost_ntd": len(bets) * 25,
        "winning_bets_count": len(winners),
        "gross_payout_ntd": len(winners) * gross_per,
        "cash_net_payout_ntd": len(winners) * cash_net_per,
        "check_net_payout_ntd": len(winners) * check_net_per,
        "cash_net_profit_ntd": len(winners) * cash_net_per - len(bets) * 25,
        "sample_winning_bets": winners[:30],
    }
    print(json.dumps(result, ensure_ascii=False, indent=2))


def main() -> None:
    parser = argparse.ArgumentParser(description="twlottopick — Taiwan Lottery 39/49 樂合彩 minimum-bet solver CLI")
    sub = parser.add_subparsers(dest="cmd", required=True)

    p_sum = sub.add_parser("summary", help="Print summary table of all 6 games")
    p_sum.set_defaults(func=cmd_summary)

    p_cls = sub.add_parser("list-classes", help="List non-isomorphic structural classes")
    p_cls.add_argument("--game", type=int, choices=[39, 49])
    p_cls.add_argument("--pick", type=int, choices=[2, 3, 4])
    p_cls.add_argument("--limit", type=int, default=12)
    p_cls.set_defaults(func=cmd_list_classes)

    p_gen = sub.add_parser("generate", help="Generate canonical, unranked, or shuffled bet sets")
    p_gen.add_argument("--game", type=int, choices=[39, 49], required=True)
    p_gen.add_argument("--pick", type=int, choices=[2, 3, 4], required=True)
    p_gen.add_argument("--class-id", default="canonical")
    p_gen.add_argument("--index", type=str, default=None, help="Exact BigInt solution index")
    p_gen.add_argument("--first", type=int, default=0, help="Batch-generate first K distinct solutions as JSON")
    p_gen.add_argument("--shuffle", action="store_true", help="Randomly permute ball numbers")
    p_gen.add_argument("--seed", type=str, default=None, help="Seed for --shuffle")
    p_gen.add_argument("--format", choices=["json", "csv", "txt", "slips"], default="json")
    p_gen.add_argument("--output", default=None)
    p_gen.set_defaults(func=cmd_generate)

    p_ver = sub.add_parser("verify", help="Exhaustively verify a bet set via C++ OpenMP verifier")
    p_ver.add_argument("--game", type=int, choices=[39, 49], required=True)
    p_ver.add_argument("--pick", type=int, choices=[2, 3, 4], required=True)
    p_ver.add_argument("--input", required=True)
    p_ver.set_defaults(func=cmd_verify)

    p_chk = sub.add_parser("check-draw", help="Check a specific draw against a generated solution")
    p_chk.add_argument("--game", type=int, choices=[39, 49], required=True)
    p_chk.add_argument("--pick", type=int, choices=[2, 3, 4], required=True)
    p_chk.add_argument("--class-id", default="canonical")
    p_chk.add_argument("--index", type=str, default=None)
    p_chk.add_argument("--draw", required=True, help="Comma-separated drawn numbers, e.g. 03,11,19,27,38")
    p_chk.set_defaults(func=cmd_check_draw)

    args = parser.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
