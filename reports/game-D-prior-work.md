# Game D: prior-work search (2026-12-07)

Game D: position n ≥ 1; move n → n − d, d > 1 a perfect square, d | n; no move = loss.

## Sequence check (recomputed here, n ≤ 400)
Brute force reproduced the stated lists: wins 8,16,18,24,32,36,44,50,52,54,60,64,72,…; losing multiples of 4: 4,12,20,28,40,48,56,68,….

## OEIS (reached via browser; JSON search, control query `0,2,5,7,10,12,15,17,20,22,34` correctly returned A030193, so search worked)
| Query | Result |
|---|---|
| wins 8,16,18,24,32,36,44,50,52,54,60,64,72 | no match |
| wins/2 4,8,9,12,16,18,22,25,26,27,30,32,36,40,44 | no match |
| losing multiples of 4: 4,12,20,28,40,48,56,68,76,84,92,104 | no match |
| same /4: 1,3,5,7,10,12,14,17,19,21,23,26,28,30,33 | no match |
| winning j (n=4j): 2,4,6,8,9,11,13,15,16,18,20,22,24,25,27 | only A215000 (floor(exp(H_n)), coincidental prefix — inference) |
| all losing n: 1,2,…,28 (24 terms) | no match |
| losing non-squarefree n: 4,9,12,20,25,27,28,40,45,48,49,56,63,68 | no match |
| word searches: "divisor subtract game", "proper divisor game", "Aliquot game", "squarefree game" | relatives only (A365533 SALIQUANT nim values; nothing on square divisors) |

## Literature: closest relatives (none define game D)
- Iannucci & Larsson, *Game values of arithmetic functions*, INTEGERS 21B (2021) #A14, [arXiv 2101.07608](https://arxiv.org/abs/2101.07608). Defines SALIQUOT (subtract any divisor), SALIQUANT (subtract a non-divisor), MALIQUOT, totient, Ω/ω games, etc. No square-divisor rule; no P-position density. Squarefree appears only as a result for FULLSET MALIQUOT (Thm 14, SG(n)=1 ⇔ n>1 squarefree).
- Ellis, Shi, Thanatipanonda, Tu, *Two games on arithmetic functions: SALIQUANT and NONTOTIENT*, [arXiv 2309.01231](https://arxiv.org/abs/2309.01231) (Discrete Math. Letters 12, 2023). Density conjectures for SG values of SALIQUANT; no square-divisor game.
- Kupin, *Subtraction division games*, [arXiv 1201.0171](https://arxiv.org/abs/1201.0171); Friman & Nivasch, *Some i-Mark games*, [arXiv 2007.00721](https://arxiv.org/abs/2007.00721). Subtract-from-S or divide-by-D; moves do not depend on divisors of the current n.
- Classical *subtract a square* (P-positions A030193; [Wikipedia](https://en.wikipedia.org/wiki/Subtract_a_square)): any square, no divisibility condition.
- Larsson & Manabe, *Additive subtraction games*, [arXiv 2603.10414](https://arxiv.org/abs/2603.10414) (2026): fixed subtraction sets; unrelated rule (abstract only).

## Verdicts
1. **Claim 1 (squarefree / odd non-squarefree lose; even with odd square factor win).** Not found in OEIS or the papers above. The squarefree part is immediate from the rules (no legal move); the rest looks like a short parity/induction argument (inference, not checked here; the separate proof-check thread covers it), so a referee may see it as elementary. Novel as far as searched.
2. **Claim 2 (reduction to game J on n = 4j).** Not found. Novel as far as searched.
3. **Claim 3 (losing density ≈ 0.809046, existence proof, constant L ≈ 0.525083).** Not found; no OEIS hit for the digits searched (OEIS constant search not run separately — gap). Closest density work is the SALIQUANT density conjectures (2309.01231), a different game. Novel as far as searched.

## Not reached / not searched
MathSciNet and zbMATH (no subscription access), Google Scholar (not tried), full text of Games of No Chance 1–6 (only GONC 5 front matter surfaced in search), papers citing 2101.07608 (not enumerated; this is the most likely place for a follow-up variant and should be checked before submission), OEIS search for the constant digits 0.809046 / 0.525083.
