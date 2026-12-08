# Referee report: note 170 (game D losing density exists)

Snapshot read 2026-12-07 ~17:35 UTC (read-only copies). Notes cited as `file:line`. Independent code: `note170-check/check.c` (written from the statements only, not from the author's code); outputs `out_2e8.txt`, `outC.txt`.

## Verdict
No error and no logical gap found. The theorem (density of losing positions exists in game J, hence in game D) is proved by 170, given 40's classification, which is also proved. Remaining issues are presentational. The numerical value 0.809046 is not part of the theorem: it is a measurement.

## Per item

| Item | Location | Verdict | Notes |
|---|---|---|---|
| D classification (squarefree lose; odd non-sqf lose; even with odd square win) | 40-game-D-partly-proved.md:5–9 | proved | Checked all three cases incl. n = q² (move to 0 illegal, so n = p² has no move and loses). Needs the convention "positions ≥ 1" stated (40:3 says it; 170 does not). |
| D → J reduction | 170:41–46 | proved | Square divisors of n = 4j with squarefree odd part are exactly 4^k; moves to j' ∉ S land on even n with odd square divisor = W for opponent, so dropping them changes no outcome. Density bookkeeping 1/2 + (2/π²)(1+L) re-derived: odd 1/2; n ≡ 2 mod 4 squarefree 2/π²; residual 4j, j ∈ S, losing (8/π²)L/4. |
| Lemma A | 170:12–17 | proved | Parity/residue facts correct; both cases (y−8 in S or hole, incl. y = 8) correct. Implicitly needs y ≥ 8 (automatic from y−7 ∈ S). Stronger than needed: a 4-window [y−3, y] ⊂ S already forces y = W (two-line proof; 0 violations in 18.9M cases to 2·10⁸). |
| Lemma B | 170:19–22 | proved | 0 < x − y_c < 4^c ⇒ a < c ⇒ x − 4^a ≥ y_c. Legality ⇔ 4^a ∣ (x − y_c). Correct for y_c = 0 too. |
| Lemma C | 170:24–31 | proved | g_P = ∏(1 − 8/p²) via CRT correct (8 < p² for p ≥ 3); g_∞ = 0.049228 (my computation), matches the corrected 0.0492. Character bound: \|¼Σ_d e(hd4^i/Q)\| = 1 iff Q ∣ h, finitely many 4^i mod Q ⇒ ρ < 1; Var N = O_P(C); Chebyshev O_P(1/C). Large primes: count of q ≤ x/4^c with p² ∣ 4^c q − k ≤ x/(4^c p²) + 1 gives 1/p² + 4^c/x; sum over p ≤ √x gives o(1). Markov step: bad ∩ {N ≥ Cg_P/2} ⇒ K ≥ Cg_P/2, so ≤ 16·tail/g_P + o(1). Correct. |
| Theorem | 170:33–39 | proved | First clean c and outcome are functions of S on [j − 4^C − 7, j] and j mod 4^C. Pattern-with-residue densities by sieving p ≤ P (periodic mod 4^C·Q) plus tail ≤ \|H\|(Σ_{p>P}1/p² + O(x^{−1/2})). limsup − liminf ≤ δ_C. j near 0: finitely many j for fixed C, density-irrelevant; local solver also agrees for all j ≤ 3·10⁵. |
| 178 (hole-cut replacement) | 178-hole-cut-general-theorem.md:7–31 | proved (spot-checked) | Hole cut is immediate from Lemma B. Lemma C there uses one modulus m; same character argument. Claim "the losing set is rational" (178:81) is stated, not proved in the notes [inference: it follows from the same E_C + S_P approximation, but a referee would want it written]. |

## Computations (my code, container, J to 2·10⁸, D direct to 2·10⁷)
- Game D solved directly from its definition to 2·10⁷: 0 mismatches against 40's classification + reduction to J. Density 0.809047 at 2·10⁷.
- Game J: dens(S) = 0.8105695 (8/π² = 0.8105695); L = 0.525083 at 10⁸ and 2·10⁸; formula gives 0.809046. Matches 122:6,13.
- Lemma A: 2,461,351 instances to 2·10⁸, 0 violations (170:17 reports 1,230,753 to 10⁸; consistent).
- Lemma B / cut solvers (local solve on (y_c, j] only): clean cut + Lemma A 384,800 j, hole cut 1,109,343 j, true-outcome cut at random c ≤ 7 1,378,101 j: 0 disagreements in each.
- Lemma C, j ∈ S uniform on [10⁸, 2·10⁸]: P(no clean among y_1..y_C) = 0.958, 0.921, 0.884, 0.850, 0.817, 0.786, 0.755, 0.726, 0.698, 0.675 for C = 1..10, i.e. about ×0.96 per level. Geometric, consistent with δ_C → 0; 170:50 reports the same slow rate. Plateaus at C ≥ 11 are finite-size artefacts (y_c takes ≤ 6 distinct values when 4^c ~ j). Hole-cut survival (178): about ×0.85 per level, matching 178:36.

## What a referee would require
1. State the position convention (n ≥ 1; moves to 0 illegal) and include 40's classification proof in the paper, not by reference.
2. Present 0.809046 / L = 0.525083 as numerical estimates; no closed form or rate is proved (170:50, 122:21).
3. Use 178's hole-cut proof as the main argument (shorter, general base, no Lemma A, no large-prime bound); keep 170's version at most as a remark. If Lemma A is kept, the 4-window version suffices.
4. In Lemma C, state the finite-x error term in the CRT independence (O(4^C·Q/x)) explicitly instead of "j uniform on a long interval".
5. Prove or drop "the losing set is rational" (178:81) and the general divisibility-chain extension (178:82).
6. Novelty: the argument is a standard approximation-by-periodic-sets argument (Mirsky-type pattern densities). A referee will judge it on prior art for divisor-subtraction games, which this report does not cover (separate search).
