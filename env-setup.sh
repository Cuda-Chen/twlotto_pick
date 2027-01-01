#!/usr/bin/env bash
set -euo pipefail

# Ensure non-interactive shells load ~/.bashrc exports
sed -i '/case \$- in/,/esac/d' "$HOME/.bashrc" 2>/dev/null || true

# 1. Install Python combinatorial optimization, SAT, and symbolic math packages
python3 -m pip install --no-input --quiet \
  numpy \
  scipy \
  ortools \
  z3-solver \
  python-sat \
  pulp \
  sympy

# 2. Install Lean 4 (via elan) for formal mathematical proofs
if ! command -v elan >/dev/null 2>&1 && [ ! -x "$HOME/.elan/bin/elan" ]; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
    | sh -s -- -y --default-toolchain leanprover/lean4:stable --no-modify-path
fi
grep -qxF 'export PATH="$HOME/.elan/bin:$PATH"' "$HOME/.bashrc" \
  || echo 'export PATH="$HOME/.elan/bin:$PATH"' >> "$HOME/.bashrc"

# 3. Install TLA+ (tla2tools.jar) and tlc CLI wrapper for formal model checking
mkdir -p "$HOME/.local/lib/tlaplus" "$HOME/.local/bin"
if [ ! -s "$HOME/.local/lib/tlaplus/tla2tools.jar" ]; then
  curl -sSfL -o "$HOME/.local/lib/tlaplus/tla2tools.jar" \
    https://github.com/tlaplus/tlaplus/releases/latest/download/tla2tools.jar
fi
cat > "$HOME/.local/bin/tlc" << 'EOF'
#!/usr/bin/env bash
exec java -XX:+UseParallelGC -cp "$HOME/.local/lib/tlaplus/tla2tools.jar" tlc2.TLC "$@"
EOF
chmod +x "$HOME/.local/bin/tlc"
grep -qxF 'export PATH="$HOME/.local/bin:$PATH"' "$HOME/.bashrc" \
  || echo 'export PATH="$HOME/.local/bin:$PATH"' >> "$HOME/.bashrc"

# 4. Recreate project skill summarizing pinned brief and installed toolchain
mkdir -p "$HOME/.agents/skills/twlottopick"
cat > "$HOME/.agents/skills/twlottopick/SKILL.md" << 'EOF'
---
name: twlottopick
description: Project context, installed solvers/proof tools, and workflows for the twlottopick minimum-bet covering design problem (39 樂合彩 and 49 樂合彩 pick-2, pick-3, pick-4).
---
# twlottopick Project Guide

## Pinned Brief
- Source brief: `/home/antigravity/upload/twlotto_pick.txt` (symlinked at `/home/antigravity/twlotto_pick.txt`).
- Goal:
  - Find the minimum number of bets guaranteed to win in Taiwan Lottery's **39 樂合彩** (Daily Cash mini-game, 5 drawn from 39) and **49 樂合彩** (6-49 mini-game, 6 drawn from 49) for **pick-2**, **pick-3**, and **pick-4** (covering / Turán / lottery design problems).
  - Produce a formal mathematical proof using **Lean 4** or **TLA+**.
  - Build a program (code + web application) to generate all solutions.
  - Explain the solutions in a browser-viewable **HTML document**.
- References from brief:
  - 6-49 and Powerball variant (`大樂透`, `威力彩`): https://twlotto.vercel.app/
  - Roger's video ("lottery problem", "lottery wheeling", "lottery design"): https://www.youtube.com/watch?v=Hzcn6Ti-oJk
  - Official rules for `39 樂合彩` and `49 樂合彩`: https://www.taiwanlottery.com/

## Project Layout (`/home/antigravity/twlottopick/`)
- `cli.py` — CLI entry point (`summary`, `list-classes`, `generate`, `verify`, `check-draw`).
- `core/` — Python math library (`hadamard.py`, `constructions.py`, `enumerator.py`, `unrank.py`, `economics.py`).
- `cpp/` — C++17 OpenMP exhaustive verifier (`verifier`) and local-search minimality auditor (`optimizer`).
- `data/` — `catalog.json` and `canonical_solutions/` (JSON + CSV for all 6 canonical solutions + 6 alternative class representatives).
- `proofs/lean/` — Lean 4 formal proofs (`Basic.lean`, `TuranPick2.lean`, `KNSBounds.lean`, `Constructions.lean`).
- `proofs/tlaplus/` — TLA+ model checking specs (`Pick2TuranSpec`, `Pick3C5FreeSpec`, `Pick3FiveRingSpec`, `Pick4HadamardSpec`, `Pick4AG32Spec`).
- `webapp/` — Offline-capable interactive web app (`index.html`, `styles.css`, `engine.js`, `app.js`, `server.py`).
- `docs/explanation.html` — Standalone offline HTML mathematical monograph.
- `tests/test_all.py` — End-to-end automated unit & C++ verification tests.

## Verified Canonical Counts
- `39_2` (`T(39,5,2)`): **171** (proven exact & unique up to isomorphism; `196,056,702,961,398,759,480` labelled solutions).
- `49_2` (`T(49,6,2)`): **216** (proven exact & unique up to isomorphism; `402,789,797,982,510,165,934,296,910,320` labelled solutions).
- `39_3` (`T(39,5,3)`): **2,100** (LB 1,875, conditional Goodman min 2,100; 4 classes).
- `49_3` (`T(49,6,3)`): **2,679** (LB 2,279; 257 classes across 3 families).
- `39_4` (`T(39,5,4)`): **24,111** (LB 21,740; 3 Hall H20 classes).
- `49_4` (`T(49,6,4)`): **30,797** (LB 22,331; unique optimal AG(3,2) orbit).

## Preinstalled Environment
- **Python 3.12**: `numpy`, `scipy`, `ortools` (CP-SAT / MIP), `z3-solver`, `python-sat` (PySAT), `pulp`, `sympy`.
- **Formal verification**:
  - **Lean 4** (`lean`, `lake`, `elan`) on `PATH` via `~/.elan/bin`.
  - **TLA+** (`tlc` wrapper around `~/.local/lib/tlaplus/tla2tools.jar`, running on OpenJDK 21) on `PATH` via `~/.local/bin`.
- **Web / native toolchains**: Node.js 22 (`node`, `npm`, `pnpm`, `yarn`), `g++`, `rustc`, `go`.

## Quick Verification
- Python solvers: `python3 -c "import ortools, z3, pysat, pulp, numpy, scipy, sympy"`
- Lean 4: `lean --version` (build proofs with `lake build` inside `/home/antigravity/twlottopick/proofs/lean`)
- TLA+: `tlc -h | head -n 5` (note: avoid `pipefail` with `head` on `tlc -h`)
- Test suite: `python3 -m unittest discover -s /home/antigravity/twlottopick/tests -v`
- CLI summary: `python3 /home/antigravity/twlottopick/cli.py summary`
EOF
