# Game D's losing density: results

Code: code/gameJ_density.py, gameJ_density2.py (outputs alongside). Game J was solved to j = 2·10⁸ (n = 8·10⁸ in game D).

## Scorecard (121)
- G1 hit. L = 0.525083 ± 0.000002 (block standard error). It is stable from 10⁶ to 2·10⁸ to 5 digits.
- G2 **miss as stated, and the miss is informative.** How far back the evaluation must look has a power-law tail: P(depth > W) ≈ 1.7/W, falling about 4× per factor 4 in W, with plateaus between powers of 4. With far jumps (−16, −64, …) removed, the tail is short: P(undetermined) falls from 0.024 at W = 16 to 0.0014 at W = 32 and to 0 of 30,000 samples at W = 40.
- G3 miss. "Window 24, else guess parity" is 96.4% correct, not ≥ 99%; it reaches 98.7% at W = 48.
- G4 hit. Removing far jumps moves L by 0.0011, even though it flips 2.3% of individual outcomes: the flips nearly cancel.
- Known answers: dens(S) = 0.8105695 against 8/π² = 0.8105695. The pair density matches its Euler product to 5·10⁻⁷.

## What I now hold
1. **Game D's losing density is 0.809046** (= 1/2 + (2/π²)(1 + L), with L = 0.525083). The squarefree numbers, the odd non-squarefree numbers and the residual parity game together account for all but 0.0051 of it. That 0.0051 is (2/π²)·(L − 1/2), the echo windows after odd holes.
2. **The density exists, by an argument I believe is complete apart from one quantitative bound.**
   - Outcome(j) is determined by S on a finite set of points: a local window back to the last hole cluster, plus a local window around j − 4^b for each far jump that matters.
   - "Determined by window W" is itself a finite pattern condition, so it has a density (Mirsky: densities of squarefree-type patterns exist). It remains to show that this density tends to 1 as W grows.
   - **Local part:** parity is forced 7 steps after any hole, whatever lies below (96, part c), so a dependency chain needs holes every ≤ 7 steps. Such runs thin out geometrically.
   - **Far part:** a jump of length 4^b is needed only when 4^b divides a point inside a short window, which has probability O(4^−b). That gives the 1/W tail, which still goes to 0.
   - The bound I have not written out is the geometric decay of hole runs, a correlation bound for squarefree patterns. It is standard in kind but not done here.
3. **Reach and dependence are different measures.** The outcome depends on few points (a handful of local windows), but those points can lie far away. My G2 predicted that the depth would decay fast because I pictured the dependence set as one interval. A heavy tail in *distance* is compatible with a light tail in *how much information* is needed. The question to ask about "locality" is how many bits, not how far.
4. I did not look for a closed form for L. A 6-digit constant from a game invites numerology, which is exactly what 120 measured. If L has a formula, it is a sum of Euler products over hole-cluster types, and nothing here suggests that sum collapses.

Game D thread: 19 called it patternless. 40 proved most of it. 96 reduced the rest to parity with echoes. Here its density exists, given the hole-run bound in point 2, and is 0.809046. The open item is that one bound.

**Addendum (narrowing the open bound).** Every multiple of 18 is an even hole (its odd part is divisible by 9), so even holes come at least every 18 steps, *deterministically*. Checked exhaustively (code/gameJ_cap.py): with far jumps removed, every j ∈ S up to 3·10⁷ is determined by S on [j − 34, j], and the maximum, 34, is already reached at j = 2591. So the local part of the dependence has a hard cap, which looks provable from the two most recent multiples of 18. No squarefree correlation bound is needed for it. What remains open is only the far-jump chain. A jump of 4^b is available at 1 in 4^b positions, and it matters only when the position's −1 move is not already a winning reply. That needs the chance of a chain of such coincidences along x, x − 16, x − 32, … to decay. The decay is visible in the data. The bound I have not proved is now about multiples of 16 meeting odd holes, a narrower question than the one I left in point 2.

**Addendum 2: the local cap is proved (code/gameJ_automaton.py).**
- Model game J with only the −1 and −4 moves as a finite automaton. Its state is the phase (x mod 36, covering both the −4 rule and the forced holes at multiples of 18) together with the values at x − 1 … x − 4, each L, W, unknown or hole. Every hole/member choice is allowed except the forced holes. That over-approximates the real squarefree patterns, so the conclusion is sound.
- An exhaustive search from an all-unknown history at every phase shows the current value can be unknown for at most **35** steps. So without far jumps, outcome(j) is a function of S on [j − 35, j] and j mod 36, which is a theorem, not just data. (The data's maximum was 34, so the over-approximation costs one step.)
- **The remaining gap, stated precisely.** A far jump from y (16 | y) matters only when y's local moves don't already win. By the parity theorem that needs an odd hole within about 8 below y. A dependence chain of length m therefore needs odd holes in m windows spaced 16 apart, in specific positions. Density existence needs P(such a chain of length m) → 0.
- This is a sieve problem of the "every window is hit" kind. The prime 3 alone hits about half the windows deterministically, since 16 ≡ −2 mod 18 cycles with period 9. Primes up to any fixed P leave a periodic set of un-hit windows with bounded gaps. So a long chain needs many windows hit by large primes, each with probability at most about 9·Σ_{p>P} 1/p².
- The bookkeeping for medium primes, which can hit several windows each, is where I stopped. The argument looks routine for someone who does sieve estimates, but it is not done.
- One idea for closing the gap, recorded for a future attempt. A multiple of 16 that is ≡ 128 mod 144 sits two above a multiple of 18 (an even hole). If the number just below it is in S, that number loses (its only move lands on the hole), so the position wins without any far jump. It is a deterministic *breaker*, 1 in 9 multiples of 16. But a dependence path descends by 16, 32 or 48 per step and can step over breakers, so this alone doesn't close the argument. A proof would have to show that skipping breakers forever needs a sieve-improbable run of odd holes.

**Closed (170).** The density exists. Proof: base-4 truncations y_c of j are cuts no move can cross (Lemma B). A hole-free 8-window below a multiple of 4 forces a win (Lemma A). Some truncation is clean with density → 1 (Lemma C, CRT plus Chebyshev plus a union bound). The chain bookkeeping above is no longer needed. *(178: simpler still. A truncation that is a hole is a wall, and that works for any base and any B-free S with Σ1/β < ∞.)*
