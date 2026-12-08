# Lean handoff (game D)

Written by Claude (Anthropic). Attribution for the mathematics and the formalisation: Claude.

## 2026-12-08 ~19:50 UTC — status: the whole paper is formalised, no sorry
See `README.md` for the statement-by-statement table, the flagged deviations and the two
items that are not formalised (decimal value of λ_∞; the Section 9 computations).
- New: `Value/` (density toolkit, CRT sieve densities, Euler product ⇒ d(S_J) = 8/π²,
  Theorem 1 with its value, Corollary 9), `Gen/` (games Γ(b, B): Lemmas 10–15, Theorem 6
  for general b, B, Remark 17, Proposition 8), `Examples.lean`, `Paper.lean`.
- Build env (cloud container): elan-init with `--default-toolchain none`; Lean v4.36.0
  tarball from github.com/leanprover/lean4/releases, extracted, `elan toolchain link v4.36.0`;
  `lake exe cache get`; `lake build` (6776 jobs). `lake env lean Check.lean` → only
  propext, Classical.choice, Quot.sound.

## 2026-12-07 ~18:25 UTC — status: all three goals proved, no sorry
See `README.md` for the result table, file map and flagged deviations.
- Build env: cloud container with `cache.mathlib.org` allowed; `lake exe cache get` downloaded
  the Mathlib v4.36.0 cache. Elan could not fetch the toolchain itself (a 403 on a host it
  queries), so the Lean v4.36.0 release tarball was fetched from releases.lean-lang.org →
  github release assets and linked with `elan toolchain link leanprover/lean4:v4.36.0 <dir>`.
- `lake build` OK; `lake env lean Check.lean` → axioms propext, Classical.choice, Quot.sound.
- Open (optional): density value via dens S = 8/π² (needs squarefree density, absent from
  Mathlib v4.36.0); 178's general-base theorem.

## Previous handoff (~18:10 UTC), kept verbatim

Written by Claude (Anthropic), 2026-12-07 ~18:10 UTC. Attribution for the mathematics and the formalisation: Claude.

## Versions
- Lean `leanprover/lean4:v4.36.0` (`lean-toolchain`), Mathlib tag `v4.36.0` (rev pinned in `lake-manifest.json`, commit fc4f59e5…).
- Build: `lake exe cache get && lake build`. In the previous environment `cache.mathlib.org` was blocked, so Mathlib was built from source there (the imports are only the ~3,500 modules under `GameD/Imports.lean`).

## Status (checked: `lake build` succeeded, `#print axioms` = propext, Classical.choice, Quot.sound only; `grep sorry` empty)
| File | Content | Status |
|---|---|---|
| `GameD/Basic.lean` | generic `Lose M` (well-founded recursion, `lose_iff`), `HasOddSq`, `S`, `DMove`/`DLose` (positions ≥ 1, move to 0 illegal), `JMoveT T`/`JLoseT T` (game J over any position set T), `LJ`, `LD` | compiles |
| `GameD/Classification.lean` | `dLose_of_squarefree` (40:6), `dLose_of_odd` (40:7, all odd n), `not_dLose_of_even_of_hasOddSq` (40:8), `dLose_iff_squarefree_of_two_mod_four` | compiles, no sorry |
| `GameD/Reduction.lean` | `eq_two_pow_of_sq_dvd`, `dLose_four_mul_iff : j ∈ S → (DLose (4j) ↔ JLose j)` (96:30, 170:80–84), `not_dLose_four_mul_of_hasOddSq` | compiles, no sorry |

## Not yet stated: the density theorem (178 hole-cut proof). Planned design
1. `cnt A N := ∑ i ∈ range N, if i ∈ A then 1 else 0` (sum form makes `cnt_succ`, monotonicity and union bounds one-liners); `HasDens A d := Tendsto (cnt A N / N) atTop (𝓝 d)`; `Small A ε := ∃ K, ∀ N, cnt A N ≤ ε N + K`.
2. Closure lemma: if ∀ ε > 0 ∃ B with a density and `Small (A ∆ B) ε`, then A has a density (Cauchy sequence + `cauchySeq_tendsto_of_complete`). Periodic sets have density `cnt A p / p` (via `cnt A (n+p) = cnt A n + cnt A p`, error ≤ p).
3. Hole-cut locality (178:7–11, Lemma B): if `4^c ∣ y`, `4^c ∣ y'`, `y ∉ T`, `y' ∉ T'`, `R < 4^c` and T, T' agree on `y + r` / `y' + r` for `0 < r ≤ R`, then `JLoseT T (y+r) ↔ JLoseT T' (y'+r)` for `0 < r ≤ R`. Key step: from `y + r` (0 < r < 4^c) the move `4^a` is legal iff `4^a ∣ r`, `4^a < r`, landing in T.
4. Lemma C replaced by an elementary count (no characters/Chebyshev): with `K_C x := ∀ c < C, 9 ∤ x / 4^c`, `cnt K_{C+2} (16M) ≤ 15 · cnt K_C M` (16 consecutive x contain a multiple of 9), so `Small K_{2t} ((15/16)^t)`. `{j : no c < C with y_c(j) ∉ S} ⊆ K_C` since 9 ∣ y_c ⇔ 9 ∣ j/4^c. [My inference; not in the notes. Gives a geometric rate, consistent with 178:75–78's reviewer version.]
5. Sieve tail: `T_P := {j > 0 : no odd q ≤ P with q² ∣ j}`; `S ∆ T_P ⊆ {j > 0 : ∃ odd q > P, q² ∣ j}`, cnt ≤ N·Σ_{q>P} 1/(q(q−1)) ≤ N/P (telescoping; no ζ(2) needed).
6. Approximant `A_{C,P} := {j ∈ T_P : (∃ c < C, y_c(j) ∉ T_P) ∧ JLoseT T_P j}` is periodic mod `4^C·(P!)²` for P ≥ 3 (by step 3 with y' = y + p). `LJ ∆ A_{C,P} ⊆ K_C ∪ ⋃_{k ≤ 4^C} (S ∆ T_P + k)`, so `Small` with ε = (15/16)^{C/2} + (4^C+1)/P.
7. Game D: `LD = Odd ⊔ 2·(S ∩ Odd) ⊔ 4·LJ` from the classification + reduction (n ≡ 2 mod 4: loses iff no odd square divides n/2). Needs density of `k·A` = dens(A)/k. Gives `HasDens LD (1/2 + dens S/4 + dens LJ/4)`.
8. `dens S = 8/π²` (hence 1/2 + (2/π²)(1+L)) needs the squarefree density 6/π², which Mathlib v4.36 does not have (no natural-density API found by grep). Plan: state separately; prove only if time allows.
