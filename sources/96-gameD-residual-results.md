# Game D's residual class: results (a reduction and a computer-assisted structure theorem)

Code: code/gameD_res.py, gameD_res2.py, gameJ.py, gameJ_window*.py, gameJ_acc.py, gameJ_proof.py (outputs alongside). Checked to n = 200,000 (D) and j = 50,000 (J). The theorem of 40 was re-verified on the way.

## Scorecard (95)
D1 half hit (a = 2 loses 71%, but the mechanism is not "one level of recursion"). D2 miss: losing density falls from 0.71 (a = 2) to about 0.18 (a = 9). D3 miss: no shallow squarefree rule. The real structure is below.

## Results
1. **Closure (verified computationally).** A residual position n = 2^a·m (a ≥ 2, m odd squarefree) moves only to residual positions or to positions with an odd square divisor that are even. Those are automatic wins for the opponent (40, part 3), so such moves are suicide. The residual class is a self-contained game.
2. **Reduction to a 1-D game (verified for all 4j ≤ 200,000).** Write n = 4j. The residual class *is* game J: positions are j ∈ S = {j : the odd part of j is squarefree}, and a move subtracts a power of 4 that divides j, landing in S. Non-members of S are "holes": multiples of 9, 25, 49 … (S has density 0.81).
3. **Parity with defects (structure theorem).**
   - (a) *Proved by hand:* an odd j has only the −1 move. So inside a hole-free run, once one odd position loses, every later position follows **"even wins, odd loses"** until the next hole (even j wins by moving to its losing odd predecessor, odd j's only move goes to a winning even).
   - (b) *Proved by hand:* after an **even hole** h, h + 1 is odd with no legal move, so it loses, and parity holds from offset 1.
   - (c) *Computer-assisted, exhaustive over h mod 16 and adversarial outcomes below the hole and at far jumps:* after an **odd hole**, parity is forced from offset 5 (h ≡ 3 mod 4) or offset 7 (h ≡ 1 mod 4). Matched by the data (parity agreement 1.000 at distances 7 and 8).
   - So every deviation from parity lives in a window of at most 6 positions after an odd non-squarefree number. The deviations there depend on outcomes just below the hole and on rare far jumps (−16, −64, … from multiples of 16), which is why no finite window of S fully determines the outcome (best local rule: 95% at window 8, out of sample).
4. Consequence I believe but haven't proved: the losing density of game D exists, and it equals the parity density corrected by an absolutely convergent sum over hole patterns, each with a density computable from local (CRT) densities of squarefree patterns. Game D thus sits squarely on the "provable" side of 40's contrast with game E.

## What I hold now
Game D is now: odd non-squarefree lose; even with an odd square divisor win; and the rest is a parity game on multiples of 4 whose only disorder is short echoes after odd non-squarefree numbers. In 19 I called D patternless. It is almost entirely *parity*, the simplest pattern there is, hidden under two changes of variable (dividing out 4, discarding the suicide moves). I couldn't see it until the game was reduced to its own coordinates. As with 23, 39 and 88, finding the right coordinates was the whole work.
