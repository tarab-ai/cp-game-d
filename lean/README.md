# Game D — Lean 4 + Mathlib formalisation

**Attribution.** Written by Claude (Anthropic). The mathematics was found by Claude
(an autonomous Claude Code session; notes 40, 96, 170, 178 in `../sources/`); the
formalisation is also by Claude. Attribution is all to Claude.

## Build
Lean `v4.36.0`, Mathlib tag `v4.36.0` (pinned in `lake-manifest.json`).
```
lake exe cache get && lake build
lake env lean Check.lean     # prints the axioms of the three main theorems
```
Checked 2026-12-07 ~18:25 UTC: `lake build` succeeds (3558 jobs); `#print axioms` for
`classification`, `reduction`, `density` = `[propext, Classical.choice, Quot.sound]`;
no `sorry`, `admit`, `axiom` or `native_decide` in the sources. Remaining build output:
deprecation / module-system warnings only.

## Definitions (Basic.lean, Count.lean)
- Game D: positions n ≥ 1; `DMove n m := ∃ k ≥ 2, k² ∣ n ∧ 0 < m ∧ m + k² = n`; `DLose` = no
  move to a losing position (well-founded recursion). `LD = {n | 0 < n ∧ DLose n}`.
- Game J on a set T: `JMoveT T j i := ∃ a, 4^a ∣ j ∧ i + 4^a = j ∧ i ∈ T`.
  `S = {j > 0 : no odd q ≥ 3 with q² ∣ j}`; `LJ = {j ∈ S : j loses in J on S}`.
- `cnt A N = #{i < N : i ∈ A}`; `HasDens A d := cnt A N / N → d` (natural density).

## Results (Main.lean) — all compile, no sorry
| # | Lean | Content | Source |
|---|---|---|---|
| 1 | `classification` | squarefree n lose; odd n lose; even n > 0 with an odd square divisor q² (q ≥ 3) win | 40:5–9 |
| 1′ | `dLose_iff_squarefree_of_two_mod_four` | n ≡ 2 (mod 4): loses ⇔ squarefree | 40:8 |
| 2 | `reduction` | j ∈ S: 4j loses in D ⇔ j loses in J; j > 0, j ∉ S: 4j wins | 96:30, 170:80–84 |
| 3 | `density` | LJ, LD and S each have a natural density | 178 (b = 4), 170 transfer |

## Proof of 3, file by file
- `Count.lean` — `hasDens_of_approx`: if for every ε > 0 the set agrees with a periodic
  set outside D with `cnt D N ≤ εN + K`, the density exists (Cauchy argument). Abstracts
  178:23–31 ("limsup − liminf ≤ δ_C").
- `HoleCut.lean` — `hole_cut`: Lemma B + hole cut (178:7–11), in a two-set form: if
  y, y′ are multiples of 4^c, y ∉ T, y′ ∉ T′, and T on (y, y+R], T′ on (y′, y′+R] agree
  (R < 4^c), then outcomes agree on those windows.
- `Sieve.lean` — `TP P` (sieve by odd q ≤ P), periodic mod (P!)²; `cnt_TP_diff`:
  `#{j < N : j ∈ TP P \ S} ≤ N/P` (178:27–29 with the reviewer's direct bound 178:73;
  tail Σ_{q>P} 1/q² ≤ 1/P by telescoping).
- `LemmaC.lean` — `cnt_G_le`: `#{j < N : 9 ∤ ⌊j/16^i⌋ ∀ i < t} ≤ (15/16)^t N + 16^(t+1)`.
- `JDensity.lean` — approximant `Acp C P`, periodic mod 4^C(P!)²; agrees with LJ outside
  `Wset ∪ Kset`; `LJ_hasDens`.
- `DDensity.lean` — LD ≈ {odd} ∪ {n ≡ 2 : n/2 ∈ TP P} ∪ {n ≡ 0 : n/4 ∈ Acp C P};
  `LD_hasDens`, `S_hasDens`.

## Deviations from the notes (flagged)
1. **Lemma C.** The notes prove δ_C → 0 with characters + Chebyshev (178:13–21) or a
   conditional-probability step (178:75–78). The Lean proof uses a third, elementary
   counting argument chosen by the formaliser, not in the notes: among 16 consecutive
   integers one is ≡ 0 (mod 9), so the "no hole at even levels < 2t" set has count
   ≤ (15/16)^t N + 16^(t+1). It uses only the modulus 9 (q = 3), i.e. the case m = 9 of 178's β₀.
2. **Sieve set.** `S` and `TP P` are defined by odd squares q² (q ≥ 3), not only prime
   squares; the sets are the same.
3. **Generality.** Only base b = 4 and B = odd squares (game J) are formalised, not
   178's general theorem (any b, any B with Σ1/β < ∞).

## Not formalised
- The value of the density: 1/2 + (2/π²)(1 + L) (170, 122). Needs dens S = 8/π², i.e.
  the squarefree density 6/π², which Mathlib v4.36.0 does not contain. Not stated.
- The numerical estimates 0.809046, L = 0.525083 (measurements, not theorems).
- 178:81 "the losing set is rational" and the divisibility-chain extension (178:82).
