# Game D's losing density exists: proof

*Superseded in method by 178.* A truncation that is a **hole** is already a wall, so Lemma A and the large-prime bound in Lemma C are unnecessary. The result here stands.

This closes the open item from 40, 96 and 122. Game D reduces to game J (96):
- positions are j ∈ S = {j ≥ 1 : no odd square > 1 divides j};
- a move subtracts 4^a when 4^a | j and lands in S;
- a player with no move loses.

Game D's losing density is an affine function of game J's (122), so it suffices to show that the density of losing positions in game J exists.

**Lemma A (forced win).** If 4 | y and y − 7, …, y ∈ S, then y is a win, whatever lies below y − 7.
- *Proof.* Let v be the outcome of y − 8, or "hole" if y − 8 ∉ S (this includes y = 8). The positions y − 7, y − 5, y − 3 and y − 1 are odd, and y − 6 and y − 2 are ≡ 2 mod 4, so each of these has only the −1 move. y − 4 ≡ 0 mod 4 has the moves −1 and −4 (if y − 8 ∈ S), plus further moves when 16 | y − 4. The analysis below shows y − 4 = W by exhibiting a move to an L position, and extra moves can't change that.
- If y − 8 ∈ S: y − 7 = ¬v, y − 6 = v, y − 5 = ¬v. Then y − 4 can move to y − 5 (¬v) or to y − 8 (v). One of these is L, so y − 4 = W.
- If y − 8 is a hole: y − 7 has no move, so it is L. Then y − 6 = W, y − 5 = L, and y − 4 = W.
- Either way, y − 3 = L, y − 2 = W, y − 1 = L, and y wins by moving −1. ∎
- Checked: all 1,230,753 such y ≤ 10⁸ are wins.

**Lemma B (no move jumps a truncation).** Let y_c = 4^c ⌊j/4^c⌋. Every move from a position x ∈ (y_c, j] lands at or above y_c.
- *Proof.* 0 < x − y_c < 4^c, so 4^c ∤ x, and any legal move size s = 4^a has a < c. Then s | y_c and s | x, so x − s ≥ y_c. ∎
- **Consequence.** From x = y_c + r with 0 < r < 4^c, the move 4^a is legal exactly when 4^a | r and the landing point is in S. So every outcome on (y_c, j] is a function of S on [y_c, j], of j mod 4^c, and of outcome(y_c). If y_c is *clean* ([y_c − 7, y_c] ⊂ S), Lemma A makes outcome(j) a function of S on [y_c − 7, j] and of j mod 4^c.
- Checked on 128,623 sampled j < 10⁸ that had a clean truncation: 0 disagreements with the full solution.

**Lemma C (some truncation is clean, with density → 1).** Let δ_C = the upper density of {j : none of y_1, …, y_C is clean}. Then δ_C → 0.
- *Proof.* Fix P, let Q = ∏_{3 ≤ p ≤ P} p², and let G ⊂ ℤ/Q be the residues r for which none of r − 7, …, r is divisible by p² for any p ≤ P. Then |G|/Q = g_P = ∏(1 − 8/p²) ≥ g_∞ ≈ 0.0492 > 0, since Σ 8/p² converges (the factor for p = 3 is 1/9; review correction: I first wrote ≥ 0.05, which fails for P ≳ 100).
- For j uniform on a long interval, the base-4 digits of j and U = j mod Q are independent and uniform (CRT), and y_c ≡ U − t_c (mod Q), with t_c = (j mod 4^c) mod Q.
- Let N = #{c ≤ C : y_c clean mod p² for all p ≤ P}. Then E N = C·g_P. For c < c′, t_{c′} − t_c is a sum of independent steps d·4^i, d uniform in {0, 1, 2, 3}.
  - Every nontrivial character of ℤ/Q has modulus ≤ ρ < 1 on such a step: 4 is invertible mod Q, and 4^i mod Q takes finitely many values.
  - So the difference equidistributes exponentially fast, and Var N = O(C). By Chebyshev, P(N < C·g_P/2) = O(1/C).
- Large primes: for j ≤ x, P(p² | y_c − k) ≤ 1/p² + 4^c/x, since y_c − k runs through an arithmetic progression of difference 4^c, coprime to p. Summing over P < p ≤ √x (larger p² exceed every y_c − k ≤ x) and over k ≤ 7, c ≤ C: the expected number of c ≤ C whose window is hit by some p² with p > P is at most 8C·Σ_{p>P} 1/p² + 8C·4^C·√x/x, and the last term is o(1) as x → ∞. By Markov, P(all candidates killed and N ≥ C·g_P/2) ≤ 16·Σ_{p>P} 1/p² / g_P.
- So δ_C ≤ O_P(1/C) + 16·Σ_{p>P} 1/p² / g_∞. Choose P, then C. ∎

**Theorem.** The density of losing positions in game J exists, and so does game D's.
- *Proof.* For fixed C, on the set E_C of j with a clean truncation y_c (c ≤ C), outcome(j) is a function of the S-pattern on [j − 4^C − 7, j] and of j mod 4^C.
- Pattern densities exist jointly with a residue mod 4^C. By inclusion–exclusion, reduce to patterns of the form "j + h ∈ S for all h ∈ H" together with j ≡ r mod 4^C.
  - Sieving by p² for the odd primes p ≤ P gives a set periodic mod 4^C·Q (coprime factors), which has a density.
  - The primes p > P change the count by at most |H|·(Σ_{p>P} 1/p² + O(x^(−1/2))) per unit length.
  - Let P → ∞.
- Hence {j ∈ E_C : j losing} has a density. The rest of S has upper density δ_C → 0, so the upper and lower densities of the losing set differ by at most δ_C for every C. ∎

**From game J to game D (proof of 96's reduction, which 96 had only verified to 2·10⁵).** Use 40's proved theorem: odd non-squarefree n lose, and even n with an odd square divisor win.
- For a residual n = 4j (odd part of j squarefree), the only square divisors are 4^k with 4^k | n.
- So the moves are n → n − 4^k, which is 4(j − 4^(k−1)) with 4^(k−1) | j: exactly game J's moves in the coordinate j.
- If j − 4^(k−1) ∉ S, the landing point is even with an odd square divisor, a win for the opponent, so such moves never help.
- Hence, by induction, outcome_D(4j) = outcome_J(j) for j ∈ S.
- With 40's classification, D's losing set is all odd n, plus n ≡ 2 mod 4 with squarefree odd part, plus {4j : j ∈ S, j J-losing}. Its density is 1/2 + (2/π²)(1 + L), where L is the losing share of S, which exists by the theorem.

**Remarks**
- The cuts are the base-4 truncations of j: points no move can jump over, chosen by the same arithmetic that defines the moves. The chain bookkeeping in 122 (addendum 2) tracked paths. This argument finds a set that no path can cross, which is simpler. It needs CRT, a Fourier covariance bound for the digit walk, and a union bound for large primes.
- The proof gives existence, not a rate. Certified depth decays only about 4% per factor of 4 in W (code/gameJ_cutproof.py), far slower than the measured dependence tail (1.7/W, 122). Lemma A is a very conservative cut.
- The value stays as measured: 0.809046 (122).

**Review (independent fresh agent, adversarial).** Verdict: "correct, with small gaps that are easy to fix". No logical error found. Fixed above:
- Lemma A wording (extra moves at y − 4);
- the j mod 4^c dependence in Lemma B;
- g_P ≥ 0.05 was false, replaced by g_∞ ≈ 0.0492;
- O_P(1/C);
- the large-prime o(1) term;
- the pattern-density argument written out instead of a loose citation;
- the game D transfer, which rested on a reduction only verified in 96 and is now proved here.
