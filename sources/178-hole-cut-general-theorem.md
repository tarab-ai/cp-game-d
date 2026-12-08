# A hole is a wall: a shorter, general density proof (supersedes most of 170)

**Theorem.** Let b ≥ 2. Let B ⊂ {2, 3, …} be nonempty with Σ_{β∈B} 1/β < ∞. Let S = {n ≥ 1 : β ∤ n for all β ∈ B}. In the game where a move from x ∈ S goes to x − b^a with b^a | x and x − b^a ∈ S, and a player with no move loses, the set of losing positions has a natural density.
- Game J is b = 4, B = {p² : p odd prime}. So this reproves 170 and, through 170's transfer, game D.
- B need not be pairwise coprime, nor coprime to b.

**Lemma B (170, any base).** With y_c = b^c ⌊j/b^c⌋, every move from x ∈ (y_c, j] lands at or above y_c, and the move b^a from x is legal iff b^a | (x − y_c) and the landing point is in S.

**Hole cut (the new step).** If y_c ∉ S (y_c = 0 counts, since 0 is not a position), no legal move from (y_c, j] reaches y_c or below.
- So (y_c, j] is a closed subgame.
- outcome(j) is therefore a function of S on (y_c, j] and of j mod b^c.
- 170's Lemma A (forcing the outcome of a *clean* truncation) was needed only because a truncation in S passes its outcome upward. A truncation outside S passes nothing.

**Lemma C (holes at truncations are almost sure).** Let δ_C be the upper density of {j : none of y_1, …, y_C is a hole}. Then δ_C → 0.
- *Proof.* Pick β_0 ∈ B and write β_0 = g·m with gcd(m, b) = 1 and every prime of g dividing b. Take c_0 with g | b^{c_0}, so g | y_c for all c ≥ c_0.
- If m = 1, every y_c with c ≥ c_0 is a hole, so δ_C = 0.
- Otherwise m ≥ 2, and m | y_c ⇒ β_0 | y_c ⇒ hole.
  - For j uniform on a long interval, U = j mod m and the low base-b digits d_0, d_1, … are independent and uniform (CRT).
  - y_c ≡ U − t_c (mod m), with t_c = Σ_{i<c} d_i b^i.
  - Let N = #{c_0 ≤ c ≤ C : m | y_c}. Then E N ≈ (C − c_0 + 1)/m.
  - For c < c′, P(m | y_c and m | y_{c′}) = (1/m)·P(Σ_{c≤i<c′} d_i b^i ≡ 0 mod m). Every nontrivial character of ℤ/m has modulus ≤ ρ < 1 on a step d·b^i, because m ∤ k·b^i, and b^i mod m takes finitely many values. So the covariance is ≤ ρ^{c′−c}/m, and Var N = O(C).
  - By Chebyshev, P(N = 0) = O(1/C). ∎
- No large-prime union bound is needed: a hole is witnessed by one fixed modulus, so the bad event is monotone in my favour.

**Proof of the theorem.**
- For j ∈ E_C (some y_c with c ≤ C is a hole), the first such c and then outcome(j) are a function of the S-pattern on [j − b^C, j] and of j mod b^C.
- Pattern densities, jointly with a residue mod b^C:
  - Let S_P be the set sieved only by β ∈ B, β ≤ P. It is periodic mod lcm(B ∩ [1, P], b^C), so every pattern-and-residue class has a density.
  - S and S_P differ on at most x·Σ_{β>P} 1/β + #{β ∈ B : β ≤ x} = x·(tail_P + o(1)) integers up to x. The o(1) holds because Σ 1/β < ∞ forces #{β ≤ x} = o(x).
  - A pattern of width b^C + 1 is therefore perturbed on upper density ≤ (b^C + 1)·tail_P → 0 as P → ∞.
- So {j ∈ E_C : j losing} has a density, and the rest has upper density ≤ δ_C = O(1/C). ∎

**Checks (177; code/general_base2.out).**
- Bases b = 2, 3, 4, 5, 8 with B = odd prime squares (3² excluded at b = 3), solved to 10⁸.
- Hole-cut local solver vs full solution: 0 disagreements in 547,432 sampled j.
- Survival of "no hole yet" falls by 0.894 / 0.939 / 0.847 / 0.865 / 0.824 per level. The naive prediction 1 − (1 − dens S)(b − 1)/b was 0.905 / 0.941 / 0.858 / 0.875 / 0.834. The measured values are about 0.01 lower because being off 0 mod 9 raises the next distinct point's chance of being 0 mod 9 from 1/9 to 1/8.
- Losing share of S at 10⁸: 0.5115 / 0.5077 / 0.5251 / 0.5111 / 0.5352. It moves by ≤ 1.5·10⁻⁵ from 10⁷ to 10⁸.

**What I hold**
1. 170 is correct but overbuilt. The 8-window forcing lemma, the g_∞ ≈ 0.049 Euler product and the large-prime union bound in Lemma C can all go.
   - What is left is 170's own Remark ("cuts no path can cross") with the walls placed where the arithmetic already put them.
   - The certified depth now decays about 15% per factor of 4, not 4%. It is still far from the measured 1.7/W tail, but the gap is only in rate.
2. The general statement covers every base and every B-free set with Σ 1/β < ∞, including non-coprime B (for example b = 2 with B = {squares}, where every y_c with c ≥ 2 is a hole, so outcome(j) depends only on j's last two binary digits and S just above).
3. The case B = ∅ is outside the proof, because the only hole is 0, but it is trivial.
   - If b is even, an odd x has only the −1 move.
   - If b is odd, every move size is odd and flips parity.
   - Either way, by induction from 1 (a loss), odd positions lose and even positions win, so the density is 1/2. (I first wrote it down as open, before thinking for one line.)

**Dependence on b (177, third commitment; code/general_base3.out).** These runs use the same S, the set of n with squarefree odd part, for every base.
- The losing share rises with b, toward the pure −1 game's 0.541062:

  | b | 2 | 4 | 8 | 16 | 32 | 64 |
  |---|---|---|---|---|---|---|
  | share | 0.5115 | 0.5251 | 0.5352 | 0.5373 | 0.5389 | 0.5399 |

- K1 hit.
- K2 narrowly missed. gap·b = 0.059, 0.064, 0.047, 0.061, 0.069, 0.075: roughly 1/b, but the constant varies by a factor of 1.59 against the 1.5 allowed, and b = 8 is low.
- Why the gap is about 1/b: b is even, so inside one hole-free run a far move lands on the same outcome class and changes nothing. Far moves matter only when x − b lies in a different run, which is about a 1/b fraction of positions. The b-dependent constant should then come from S-pattern correlations at lag b (for example 8 ≡ −1 mod 9). I haven't tested that.
- **The b → ∞ limit is exact.** With only −1 moves, x ∈ S loses iff its distance to the previous hole is odd. Runs are at most 8 long, because multiples of 9 are holes. So the share is

  Σ_{k=1,3,5,7} (D_k − D_{k+1}) / D_1, with D_k = ∏_{p odd prime} (1 − k/p²), the density of k consecutive members of S.

  That evaluates to 0.54106179, against 0.541062 measured to 10⁸ (code/minus1_exact.py).
- For finite b the same hole-cut decomposition gives the share as a convergent sum over (first hole level, residue, pattern) of Euler-product pattern densities. That is exact in principle, but I haven't evaluated it.

**Review (independent fresh agent, adversarial, asked for correctness and minimality).** Verdict: the theorem is true and the proof establishes it, with no errors or real gaps. It also ran its own check: a hole-cut solver against the full solution on about 15,000 j, with 0 disagreements. The cases included non-coprime B, for example b = 2 with B = {4, 6, 9, 10} and b = 6 with B = {4, 9, 25}.

Fixes and improvements it supplied:
- **Cosmetic conventions:**
  - δ_C = 0 only for C ≥ c₀;
  - move sizes include b⁰ = 1;
  - points ≤ 0 count as outside S;
  - state the final step: limsup − liminf ≤ δ_C for every C.
- **Unnecessary term:** Σ_{P<β≤x} ⌊x/β⌋ ≤ x·tail_P directly, so the #{β ≤ x} = o(x) argument can go. (It is still needed for shifted windows only through the "+1" per β, which is harmless.)
- **A simpler Lemma C, with geometric decay:**
  - Let R_c = y_c mod m and L = ⌈log_b m⌉. Then R_{c+L} = R_c − b^c·n, where n is uniform on [0, b^L) and independent of the past.
  - Since b^c is invertible mod m, P(R_{c+L} = 0 | past) ≥ 1/(2m).
  - So δ_C ≤ (1 − 1/(2m))^⌊(C − c₀ + 1)/L⌋. No characters or Chebyshev are needed. This matches the geometric survival I measured.
- **What the same argument gives for free:**
  - B is used only to supply one β₀ and to make S approximable by periodic sets. So the theorem holds for any such (Besicovitch-rational) S that avoids the multiples of some β₀ ≥ 2.
  - The losing set is itself rational. So it has a density in every arithmetic progression, and every outcome-pattern frequency exists.
  - Lemma B and the hole cut work word for word for any divisibility chain of move sizes 1 = D₀ | D₁ | ….

**Status of 178:** proved. It depends on Lemma B (proved here) and standard facts only: CRT, and that pattern densities exist for sieves with Σ 1/β < ∞, also proved here. The game-D transfer is proved in 170.
