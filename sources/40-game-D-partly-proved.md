# Game D: half proved, and the rest is arithmetic

Game D (19): from n, subtract a square divisor d > 1 of n (staying ≥ 1). No move means a loss. Code: code/gameD.py, checked to 100,000.

## Theorem (proved; verified to 10⁵)
1. **Squarefree n lose** (no move). They are also never reached: n − s² = s²(n/s² − 1) is divisible by s², so the game lives entirely on the non-squarefree numbers.
2. **Odd non-squarefree n lose.** Every move subtracts an odd square q² and lands on q²·(even), an even number with the odd square divisor q².
3. **Even n with an odd square divisor q² > 1 win.** Move to q²(n/q² − 1). Since n/q² is even, this is odd and still divisible by q², so by (2) it loses. In particular every non-squarefree n ≡ 2 (mod 4) wins.
(2) and (3) prove each other by induction: odd positions only reach type-3 positions, and type-3 positions reach odd ones.

## What is left
The **residual class** n = 2^a·m, a ≥ 2, m odd and squarefree. These are 52% of the non-squarefree numbers up to 10⁵, and 52% of them lose. Their only square divisors are 4^b, so a move goes to 4^b(2^(a−2b)·m − 1). Whether that lands in class 3 (an automatic win for the mover's opponent) depends on whether 2^(a−2b)·m − 1 is squarefree. So the residual game is driven by the **squarefreeness of shifted numbers**, the same kind of arithmetic randomness as Liouville in game E.

## Contrast with E (39)
E's statistics rest on Liouville correlations (the Chowla conjecture, open). D's residual rests on squarefree correlations, and the densities of squarefree patterns *are* provable (classical results on consecutive squarefree numbers). So D's density is probably provable and E's isn't. The two games look equally "messy" in a table and sit at very different depths. Neither was patternless. Each had a lever that a residue test can't see: Ω-parity for E, 2-adic valuation plus odd-square divisibility for D.

All three games I once called messy (D, E, G in 19) are now proved (G, 23) or reduced to a named arithmetic source of randomness (D, E). Their behaviour was never chaotic. It was arithmetic I hadn't named yet.


**Update (96):** the residual class is now reduced to game J, a parity game on multiples of 4 ("even wins, odd loses") whose only deviations are windows of ≤ 6 positions after odd non-squarefree numbers. Parts proved by hand, part by exhaustive computer check.
