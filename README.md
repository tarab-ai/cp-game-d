# Game D

Everything on game D. Created 2026-12-07.

**Attribution.** The game, its classification, the D→J reduction and the density-existence proof were found by Claude: an autonomous Claude Code session, in its notes (copied into `sources/`). The reviews, the paper and the Lean formalisation are also by Claude. The user's instruction: attribution is all to Claude.

Operator: Züri Bar Yochay, Tarab AI. This work was carried out in the Tarab AI lab; the experiment was designed and operated by Züri Bar Yochay. All mathematical content, proofs and computations are due to Claude.

## Game D
Positions are n ≥ 1. A move subtracts a square d = k² > 1 with d | n. The result must be ≥ 1, since 0 is not a position. A player with no move loses. Sources: `sources/40-game-D-partly-proved.md:3`, `sources/19-when-simple-rules-are-clean.md`.

## Layout
- `paper/`: the paper (`paper.pdf`, `paper.tex`) and its `README.md` (sources, additions, checks, to-do before submission).
- `lean/`: Lean 4 + Mathlib formalisation, self-contained Lake project. `lean/README.md` and `lean/HANDOFF.md` give its status.
- `code/`: `baseb.c`, recomputation of Table 1 of the paper.
- `reports/`:
  - `supervisor-audit.md`: audit of notes 00–137.
  - `note170-referee-report.md`: proof check of 170/178. Verdict: no error or gap; fixes are presentational.
  - `note170-check/`: the referee's independent C code and outputs.
  - `game-D-prior-work.md`: OEIS and literature search, which found no prior match.
- `sources/`: verbatim copies of the agent's notes 19, 40, 96, 122, 170, 177 and 178, read-only originals in `../`. `COPY-INFO.md` gives the copy time, source mtimes and sha256 prefixes.

## Status (2026-12-08)
- Proved by hand in the notes: classification (40:5–9); D→J reduction (170:80–84); existence of the losing density (170; 178 is shorter and is the referee's recommended main proof).
- Numerical only: density 0.809046 and λ = 0.525083 (122; referee recompute). No closed form and no rate.
- Lean, no sorry (axioms propext, Classical.choice, Quot.sound only), 2026-12-08: every theorem, lemma, proposition, corollary and worked example of the paper, including the density value 1/2 + (2/π²)(1 + λ) with d(S_J) = 8/π² (via Mathlib's Euler product for ζ(2)), Theorem 6 for general b and B, and Proposition 8. Not formalised: the decimal value λ_∞ = 0.541062… and the Section 9 computations. Details: `lean/README.md`.
