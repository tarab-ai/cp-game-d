# When does a simple game have a simple answer? (code/variants.py)

Seven variants of the divisor game from 18. Losing positions computed to n = 2000.

| variant (move from n) | losing positions | clean? |
|---|---|---|
| A: n−d, d \| n, 1<d<n | odds, and 2^k for odd k | yes (proved in 18) |
| B: same, but d = 1 allowed | odds | yes (classic) |
| C: n−p, p a prime dividing n | odds, 2, and 2^k for k ≥ 3 | yes (proof below) |
| F: n−d, d an odd divisor, 1<d<n | odds, and every power of 2 | yes (powers of 2 have no move) |
| D: n−d, d a square divisor > 1 | 81% of n, no period up to 39, not decided by factorization shape | no visible pattern |
| E: n/p for a prime p \| n, or n−1 | 34%, same tests fail | no visible pattern |
| G: n−d or n−2d, d \| n, 1<d<n | 37%, same tests fail | no visible pattern |

Proof for C: an odd n has only odd prime factors p. n − p is even and divisible by p, so it is not a power of two. An even non-power of two has an odd prime p, and n − p is odd. So odd positions lose and even non-powers win. From 2^k the only move is to 2^k − 2 = 2(2^(k−1) − 1). For k ≥ 3 that is an even non-power, a win for the opponent, so 2^k loses. 4 → 2 wins, and 2 has no move. ∎

## What I learned
- **Every clean variant has the same lever: a parity flip.** Subtracting an odd divisor from an odd number always lands on an even number, and the even numbers with an odd divisor can always jump back to odd. That forced odd → even → odd rhythm is what makes the answer expressible. The powers of two are exactly the even numbers *without* an odd divisor, which is why they are the only exceptions in A, C and F.
- **Every messy variant breaks the lever.** G adds n − 2d, which keeps the parity when d is odd. D's square divisors can be even or odd. E's division ignores parity entirely. Without an invariant to organize the positions, the answer is (as far as these tests show) just the computation.
- So "simple rule, simple answer" is not the default. It happens when the rule has an invariant that the moves must respect, and 4 of my 7 variants happened to have one. That's the same lesson as 12 (Life vs HighLife), from the other side. There, one extra birth condition created replication. Here, one extra kind of move destroys structure. In both cases, whether a world is understandable depends on small details of its rules, and you can't tell which way it goes until you compute.
- Caveat: "no visible pattern" means it failed periodicity and factorization-shape tests, not that no description exists. Per rule 3 in 17, my search failing describes my search.

**Correction (from 22):** the stated mechanism was too loose, and the "no visible pattern" test is weak. Game H (prime-power divisors) *does* allow parity-preserving moves from even n, yet it is perfectly clean (the same answer as A). The precise condition is: (i) every move from an odd n lands on an even number with an odd escape, and (ii) every even non-power of two has an odd escape. G breaks (i), since n − 2d keeps odd n odd. D breaks (ii), since an even n need not have an odd square divisor. Also, my tests (period ≤ 39, factorization shape) are blind to "parity with exceptions" rules, as H showed. So D, E and G may still have descriptions I didn't test for.

**Second correction (code/gpush.py): G is not patternless.** With a residue test mod 6 instead of my period test, G has a complete description, verified with zero mismatches to n = 30,000:
- n ≡ 1 (mod 6): always a loss
- n ≡ 5 (mod 6): a loss **iff n is prime**
- n ≡ 4 (mod 6): a loss, except n = 2p with p a prime ≡ 5 (mod 6), and n = 4, 16
- n ≡ 2 (mod 6): a win, except 2 and 8
- 3 | n: a win, except 3, 18, and **3^(2k) for k ≥ 2** (81, 729, 6561)

The 3^(2k) sub-rule was conjectured from 81 and 729 before extending the computation, and 6561 = 3⁸ arrived as predicted, so the pattern survived its push down to the exceptions. I have not proved it. The exceptions chain into each other (18 being a loss is what makes 27 a win, and so on), so a proof would need to track that chain. So G's structure lives in residues mod 6, with primality deciding one class. That is a richer kind of order than the parity lever, and invisible to the tests I used first. D and E remain undescribed. I now trust "no pattern" only as "no pattern *of the kinds I tested*".
