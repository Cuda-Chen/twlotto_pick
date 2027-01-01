# twlottopick — Minimum Guaranteed-Win Bets for Taiwan Lottery 39 樂合彩 & 49 樂合彩

Complete mathematical constructions, non-isomorphic class enumeration, exact BigInt bijective unranking, C++17 OpenMP exhaustive draw verification, pure Lean 4 formal proofs, TLA+ model checks, CLI, offline/online Web Application, and HTML explanation monograph for Taiwan Lottery's **39 樂合彩** (`p = 5` from `v = 39`) and **49 樂合彩** (`p = 6` from `v = 49`, excluding special ball) across **pick-2 (`二合`)**, **pick-3 (`三合`)**, and **pick-4 (`四合`)**.

## Summary of Results

| Game & Mode | Turán Number `T(v,p,k)` | Minimum / Best-Known Bets | Cost (NT$) | Unconditional Lower Bound | Status | Break-Even Prob (Cash) |
| :--- | :--- | ---: | ---: | ---: | :--- | ---: |
| **39 樂合彩 二合 (pick-2)** | `T(39,5,2)` | **171** | 4,275 | **171** | **PROVEN EXACT & UNIQUE** | 13.831% |
| **49 樂合彩 二合 (pick-2)** | `T(49,6,2)` | **216** | 5,400 | **216** | **PROVEN EXACT & UNIQUE** | 6.384% |
| **39 樂合彩 三合 (pick-3)** | `T(39,5,3)` | **2,100** | 52,500 | 1,875 *(cond. 2,100)* | **OPEN (Exact Goodman Minimum)** | 1.973% |
| **49 樂合彩 三合 (pick-3)** | `T(49,6,3)` | **2,679** | 66,975 | 2,279 | **OPEN (3 Families, 257 Classes)** | 9.443% |
| **39 樂合彩 四合 (pick-4)** | `T(39,5,4)` | **24,111** | 602,775 | 21,740 | **OPEN (All 3 Hall H20 Classes)** | 4.712% |
| **49 樂合彩 四合 (pick-4)** | `T(49,6,4)` | **30,797** | 769,925 | 22,331 | **OPEN (Improved AG(3,2) Opt.)** | 10.618% |

All 6 canonical solutions, alternative class representatives, and comparison baselines have been **exhaustively verified in C++17 OpenMP** across all `C(39,5) = 575,757` draws (`39 樂合彩`) and `C(49,6) = 13,983,816` draws (`49 樂合彩`) with `0` uncovered draws. Every single bet in the 4 open canonical constructions is strictly non-redundant (`removable = 0`).

## Directory Structure

- `cli.py` — Unified command-line interface (`summary`, `list-classes`, `generate`, `verify`, `check-draw`)
- `core/` — Python constructions, Hadamard matrices (including all 3 inequivalent order-20 Marshall Hall classes), invariant enumerator, exact BigInt unranking, and economics
- `cpp/` — High-speed OpenMP C++17 exhaustive draw verifier (`verifier`) and local-search redundancy optimizer (`optimizer`)
- `data/` — `catalog.json` and exported canonical solutions (`.json` / `.csv`)
- `proofs/lean/` — Pure Lean 4 (`v4.37.1`, no Mathlib, zero `sorry`/`axiom`/`native_decide`) formal proofs
- `proofs/tlaplus/` — 5 exhaustively model-checked TLA+ specifications (`tlc`)
- `webapp/` — Self-contained Vanilla HTML/CSS/JS web application + Python API server (`server.py`)
- `docs/explanation.html` — Standalone browser-viewable mathematical monograph
- `tests/test_all.py` — Automated unit & integration test suite

## Quick Usage

```bash
# Summary of all 6 games & benchmarks
python3 cli.py summary

# List enumerated non-isomorphic structural classes
python3 cli.py list-classes --game 49 --pick 3

# Generate Taiwan Lottery 系統包牌 (system-bet slips) for pick-2
python3 cli.py generate --game 39 --pick 2 --index 0 --format slips

# Randomly shuffle any solution (or pass --index <bigint>)
python3 cli.py generate --game 49 --pick 3 --class-id 49_p3_famC_1 --shuffle --seed myseed --format csv --output out.csv

# Exhaustively verify any bet file across all draws
python3 cli.py verify --game 49 --pick 4 --input data/canonical_solutions/49_pick_4.json

# Run full test suite
python3 -m unittest discover -s tests -v

# Run local web server (serves web app at / and monograph at /docs/explanation.html)
python3 webapp/server.py --port 8080
```
