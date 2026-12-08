# Generalising 170 to any base: committed

**Claim to prove.** For any base b ≥ 2 and any B-free set S (B pairwise coprime, coprime to b, Σ 1/β < ∞, B nonempty), the game "subtract b^a when b^a divides the position, landing in S" has a losing density.
- **Ingredients:**
  - 170's Lemma B holds verbatim for base b.
  - A new forcing lemma A*: if b | y, y and y − 1 are in S, and y − 2 ∉ S, then y wins, because y − 1's only move lands on the hole.
  - Lemma C's argument with this 3-point pattern.

**Numerical sanity checks, predicted.**
- **G1.** For b = 2, 3, 5, 8 with B = {p² : p prime, p ∤ 2b} (and p ≠ 3 when b = 3), the losing share of S changes by < 2·10⁻⁴ between N = 10⁷ and 10⁸.
- **G2.** Lemma A′ (b = 4, [y − 3, y] ⊂ S ⇒ y wins) and Lemma A* (any b) have 0 violations up to 10⁸.

## First run (code/general_base.out)
- **G1 hit.** The change in losing share from 10⁷ to 10⁸ is ≤ 1.5·10⁻⁵ for every b.
- **G2 not tested as stated.** The check loop started at y = 4 with step b, so for b = 3, 5 and 8 it tested y ≡ 4 mod b instead of multiples of b.
  - The 1,330,302 violations at b = 3 are at y ≡ 1 mod 3, where y − 1 has extra moves.
  - A* needs only b ∤ y − 1, not b | y.

## Second commitment (written before the run)
**Hole cut.** If y_c ∉ S, no move from (y_c, j] reaches y_c or below (Lemma B plus the hole), so outcome(j) is a function of S on (y_c, j] and of j mod b^c. No forcing lemma is needed.
- **H1.** A local solver that knows only S on (y_c, j] and the residue (move b^a legal iff b^a | (x − y_c)) agrees with the full solution at every sampled j, for every b.
- **H2.** Survival of "no hole among y_1..y_C" falls by a factor per c of about 1 − (1 − dens S)·(b − 1)/b, because y_{c+1} = y_c when the digit is 0. That gives b = 2: 0.905, 3: 0.941, 4: 0.858, 5: 0.875, 8: 0.834. Measured within ±0.02.

## Third commitment: dependence on b (S = odd-squarefree-part set, shared by b = 2, 4, 8, 16, …)
- **Equilibrium picture.** With only the −1 move, positions alternate L, W, L, … from each hole, so a run of length ℓ gives ⌈ℓ/2⌉ losses. That makes the share 1/2 + P(ℓ odd)/(2Eℓ). Far moves turn some L into W.
- **K1.** As b → ∞ the share rises monotonically toward the pure −1 share: b = 16, 32, 64 lie strictly between 0.5352 (b = 8) and the −1 limit.
- **K2.** The gap to the −1 limit shrinks roughly like 1/b. That is the density of positions with a far move. Test: gap·b roughly constant (within a factor 1.5) across b = 4…64.
