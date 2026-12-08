# Game D — Lean 4 + Mathlib formalisation

**Attribution.** Written by Claude (Anthropic). The mathematics was found by Claude
(an autonomous Claude Code session; notes 40, 96, 170, 178 in `../sources/`); the
formalisation is also by Claude. Attribution is all to Claude.

## Build
Lean `v4.36.0`, Mathlib tag `v4.36.0` (pinned in `lake-manifest.json`).
```
lake exe cache get && lake build
lake env lean Check.lean     # prints the axioms of every main theorem
```
Checked 2026-12-08 ~19:50 UTC: `lake build` succeeds (6776 jobs); `#print axioms` for every
theorem listed below is `[propext, Classical.choice, Quot.sound]` (or a subset); no `sorry`,
`admit`, `axiom` or `native_decide` in the sources. The worked examples are checked with
`decide` (kernel evaluation). Remaining build output: linter / deprecation warnings only.

## Paper statements and their Lean proofs
Labels are those of `../paper/paper.tex` (one global counter: Theorem 1, Theorem 2,
Definition 3, …). Namespace `GameD`, `Gen` = `GameD.Gen`.

| Paper | Lean | File |
|---|---|---|
| Thm 1 (`thm:D`): density exists, = 1/2 + (2/π²)(1+λ), λ ∈ [0,1] | `theorem_D` | Value/DValue |
| Thm 2 (`thm:class`), classification | `classification` | Main |
| Thm 4 (`thm:red`), reduction D → J | `reduction` | Main |
| eq. (λ): λ = d(L_J)/d(S_J), d(S_J) = 8/π² | `theorem_D`, `S_hasDens_value` | Value/DValue, Value/Euler |
| Thm 6 (`thm:main`), general b, B: density, periodic approximation, density in every AP | `Gen.theorem_density` | Gen/Main |
| Game J = Γ(4, {p² : p odd prime}) | `Gen.LJ_eq_LG`, `Gen.S_eq_SB` | Gen/Extras |
| Example 7 (`ex:149`) | `example_149` | Examples |
| Prop 8 (`prop:limit`): \|λ_b − λ_∞\| ≤ π²/b, λ_∞ = (1/D₁)Σ_{k odd ≤ 7}(D_k − D_{k+1}) | `Gen.prop_large_bases`, `Gen.lamInf` | Gen/LargeBase |
| — its proof: d(T_k) = D_k, D₉ = 0, T₉ = ∅, 1 ≤ x − h(x) ≤ 8, x ∈ 𝓛_∞ ⇔ x − h(x) odd, {x − h(x) = k} = T_k \ T_{k+1}, d(𝓛_∞) | `Gen.Tk_hasDens`, `Gen.D9_eq_zero`, `Gen.T9_empty`, `Gen.hole_gap`, `Gen.Linf_iff`, `Gen.gap_iff`, `Gen.Linf_hasDens` | Gen/LargeBase |
| λ = λ₄ | `lam_eq_lam4` | Paper |
| Cor 9 (`cor:LD`) | `LD_decomp` | Value/DValue |
| Lemma 10 (`lem:B`) | `Gen.lemma_B` | Gen/Basic |
| Lemma 11 (`lem:hole`) | `Gen.lemma_hole` (and the two-set form `Gen.hole_wall`) | Gen/Basic |
| Lemma 12 (`lem:C`), and ud(N_C) → 0, and c₀ = 1, ℓ = 2, θ = 15/16 for game J | `Gen.lemma_C`, `Gen.udens_NC_tendsto`, `Gen.lemma_C_J` | Gen/LemmaC, Gen/Extras |
| Lemma 13 (`lem:tail`) | `Gen.lemma_tail` | Gen/Main |
| Lemma 14 (`lem:closure`) | `hasDens_of_closure` | Value/Density |
| Lemma 15 (`lem:pattern`) | `Gen.lemma_pattern` | Gen/Extras |
| Remark 17 (`rem:empty`), B = ∅ | `Gen.remark_empty` | Gen/Extras |
| Sec. 7: pairwise coprime B ⇒ d(S(B)) = ∏(1 − 1/β); ∏_p(1 − p⁻²) = 6/π²; odd squarefree numbers have density 4/π² | `coprime_density`, `euler_prod_two`, `euler_prod_two_odd`, `SOdd_hasDens_value` | Paper, Value/Euler |
| Sec. 1: winning positions ≤ 100, the other 81 losing, moves from 72, 12, 16 ∈ S_J, 18 ∉ S_J, 10 has no move in J | `winning_upto_100`, `losing_count_100`, `moves_72`, `examples_S`, `ten_no_move` | Examples |
| 8/π² = 0.8105695…, and 1/2 + (2/π²)(1 + 0.525083) = 0.809046… | `eight_div_pi_sq`, `formula_value` | Examples |

Earlier files (2026-12-07): `Basic`, `Classification`, `Reduction`, `Count`, `HoleCut`,
`Sieve`, `LemmaC`, `JDensity`, `DDensity`, `Main` — classification, reduction and the
existence of the densities for b = 4 (see the table in `HANDOFF.md`).

## How the density value is proved (Value/)
- `Sieve.lean`: for pairwise coprime moduli `M` with `Σ 1/m < ∞`, the set
  `{n ≥ k : n mod m ≥ k ∀ m ∈ M}` has a density, and every finite product `∏_{m∈F}(1 − k/m)`
  with `F ⊇ M ∩ [0, P]` is within `k · Σ_{m∈M, m>P} 1/m` of it. Proof: Chinese remainder
  theorem count for the finite sieve (periodic set), plus the tail estimate.
- `Euler.lean`: Mathlib's Euler product for ζ(2) (`riemannZeta_eulerProduct`,
  `riemannZeta_two`) gives `∏_{p<n}(1 − 1/p²) → 6/π²`; with M = {p² : p odd prime} this
  gives d(S_J) = 8/π², and with M = {2} ∪ {p²} the odd squarefree density 4/π².
- `DValue.lean`: Corollary 9 as a set equality, dilation and disjoint-union lemmas for
  densities (`Density.lean`), and Theorem 1.

## Deviations from the paper's proofs (flagged)
1. **Theorem 6.** The paper writes 𝓛 ∩ E_C as a union of window classes A_{w,ρ}
   (Section 6, Steps 1–2). The Lean proof uses one periodic approximant directly
   (`Gen.Acp`: positions of S_P with a hole of S_P among their first C truncations, losing
   in the game played on S_P), which agrees with 𝓛 outside a set of small upper density.
   Lemma 15 is proved separately, as stated.
2. **Lemma 12.** The paper takes c₀ minimal with g ∣ b^{c₀} and ℓ minimal with b^ℓ ≥ m.
   The Lean proof of the existence statement uses g = gcd(β₀, b^{β₀}), c₀ = β₀, ℓ = m
   (coprimality of m and b is not needed). The paper's constants for game J are proved
   separately (`Gen.lemma_C_J`).
3. **Lemma 11** is also proved in a stronger two-set form (`Gen.hole_wall`), which the
   density proofs use.
4. **Counting convention.** `cnt A N = #{i < N : i ∈ A}` (counts from 0); the paper's
   A(x) = |A ∩ [1, x]| equals `cnt A (x + 1)` for the sets involved (0 is never a
   position). Upper density ≤ e is `UDensLE X e`: for every δ > 0, eventually
   `cnt X N ≤ (e + δ) N`.
5. **Sieve set of game J.** `S` is defined by odd squares q² (q ≥ 3); `Gen.S_eq_SB` proves
   it equals S(B) with B = {p² : p odd prime}, as in the paper.

## Not formalised, and why
- **The decimal value λ_∞ = 0.541062…** (Proposition 8, Table 1). λ_∞ is a combination of
  the Euler-type products D_k = ∏_{p odd}(1 − k/p²), which have no closed form for k ≥ 2.
  Six correct digits need the products to about 10⁻⁷, i.e. primes up to roughly 10⁷–10⁸;
  the kernel cannot evaluate that, and `native_decide` (which trusts compiled code) is not
  used in this project. The formula for λ_∞ and the bound |λ_b − λ_∞| ≤ π²/b are proved.
- **Section 9 computations and Table 1**: the proportions of losing positions up to
  2·10⁷ (game D) and 2·10⁸ (game J and the bases b), the count of S_J up to 2·10⁸, and the
  hole frequencies. These are measurements made by programs (`../code/`,
  `../reports/note170-check/`), not theorems; checking them in the kernel would mean
  solving the games for up to 2·10⁸ positions inside Lean. The value 8/π² = 0.8105695…
  that the measured proportion is compared with, and 0.809046 as the value of the formula
  at λ = 0.525083, are proved.
- The Questions section and the related-work survey contain no claims to prove.
