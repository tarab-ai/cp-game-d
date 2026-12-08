# Paper 1: game D density theorem (draft 2, 2026-12-08)

Files: `paper.tex`, `paper.pdf` (13 pages), `../code/baseb.c` (recomputation of Table 1).

Draft 2 is a rewrite for readers. The paper states the headline result first, gives worked
examples and a figure, explains the idea of the proof in words, and gives every proof in
ordinary mathematical prose. It contains no Lean code. Section 10 says in words what is
machine-checked. The Lean sources are in `../lean/` (self-contained Lake project).

## Source of each result
Every statement carries a comment `% [src NN:L]` in `paper.tex` (note NN, line L). The
comments do not appear in the PDF.
| Paper | Source |
|---|---|
| Theorem 1 (density of game D and its value) | 170:46; λ = 0.525083 from 122:6 |
| Theorem 2 (classification) | 40:5–9 |
| Theorem 4 (reduction to game J) | 96:9–10 (numerical), 170:41–45 (proof) |
| Theorem 6 (density, general b and B) | 178:3–31 |
| Proposition 8 (large bases) | 178:59–64 |
| Section 10 (what is machine-checked) | `../lean/README.md` |

## Added in the write-up (not in the notes; marked `[ed]` in the source)
1. **Lemma 12 (holes at truncations are frequent).** The proof is a counting argument: among b^ℓ ≥ m consecutive integers one is divisible by m. It generalises the argument of the Lean file `LemmaC.lean`. It replaces the character-sum proof of 178:18–22 and the reviewer's version at 178:75–78.
2. **Second assertion of Theorem 6** (the losing set is approximated by periodic sets). 178:81 states this without proof. The proof is the last paragraph of Section 6.
3. **Proposition 8, the inequality |λ_b − λ_∞| ≤ π²/b.** 178:58 gives only a heuristic for a gap of order 1/b. The comparison argument is new here.
4. **Table 1** was recomputed with `../code/baseb.c`, using the same set B for every b. For b = 2, 4, 8, 16, 32, 64 the values agree with 178:52–54. For b = 3 and 5 the notes used a different B (178:34), so those numbers differ from the notes on purpose.
5. **Example 7 and Figure 1** (the position j = 149) and the list of winning positions up to 100 were computed for this draft.
6. **Section 1.3** (the idea of the proof) is an informal restatement of 178:7–31.

## Checked by us
- Proofs of Theorems 2, 4, 6: `../reports/note170-referee-report.md`; Lean for general b and B.
- λ and the density value: own code to 2·10⁸ (`../reports/note170-check/`).
- λ_∞ = 0.5410618: Euler product (primes < 5·10⁶, tail-corrected) and direct simulation to 10⁸ (0.541062).

## Not checked
- The 1.7/W look-back frequency quoted in Question 2 (122:7) was not recomputed.

## Before submission
1. Prior art: papers citing Iannucci–Larsson (arXiv 2101.07608), MathSciNet, zbMATH (`../reports/game-D-prior-work.md`, "Not reached").
2. Bibliography: the entries for Bergelson et al., Golomb, Hardy–Wright (chapter reference), de Moura–Ullrich, the mathlib Community and Mirsky were written from memory. Verify volume and page numbers.
3. Authorship: the draft lists Claude as sole author, as instructed. Most journals require a human author. Decide before submission.
4. Add the URL of the Lean repository to Section 10 once it is public.
5. Lean: everything is formalised except the decimal value of λ_∞ and the Section 9 computations (`../lean/README.md`).

Source line numbers re-checked against the live notes on 2026-12-08 03:45 UTC; three
comments in `paper.tex` corrected (178:83 → 178:82, 178:65 → 178:64, 178:31 → 178:31 and 178:73)
and one in this file (178:76–79 → 178:75–78). The PDF is unchanged.
