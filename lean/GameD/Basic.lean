/-
Game D formalisation — basic definitions.

Authorship: written by Claude (Anthropic). The mathematics formalised here was
found by Claude (an autonomous Claude Code session, notes 40, 96, 170, 178 in
`../sources/`); the formalisation is also by Claude. Attribution is all to Claude.
-/
import GameD.Imports

namespace GameD

/-- Losing positions of the normal-play impartial game on `ℕ` whose move relation is
`M`. Only moves to strictly smaller positions count (every game in this project only
moves downward). A position with no move is losing. -/
def Lose (M : ℕ → ℕ → Prop) : ℕ → Prop :=
  (wellFounded_lt (α := ℕ)).fix fun n ih => ∀ m (h : m < n), M n m → ¬ ih m h

/-- The defining recursion of `Lose`. -/
theorem lose_iff (M : ℕ → ℕ → Prop) (n : ℕ) :
    Lose M n ↔ ∀ m < n, M n m → ¬ Lose M m := by
  unfold Lose
  rw [WellFounded.fix_eq]

/-- "n has an odd square divisor q² with q ≥ 3". -/
def HasOddSq (n : ℕ) : Prop := ∃ q, Odd q ∧ 3 ≤ q ∧ q ^ 2 ∣ n

/-- The position set of game J: `j ≥ 1` with no odd square `> 1` dividing `j`
(equivalently: the odd part of `j` is squarefree). -/
def S : Set ℕ := {j | 0 < j ∧ ¬ HasOddSq j}

/-- **Game D** (source: 40-game-D-partly-proved.md:3). Positions are `n ≥ 1`;
a move subtracts a square `k² > 1` dividing `n`, and must land on a position `≥ 1`
(0 is not a position). -/
def DMove (n m : ℕ) : Prop := ∃ k, 2 ≤ k ∧ k ^ 2 ∣ n ∧ 0 < m ∧ m + k ^ 2 = n

/-- Losing positions of game D. -/
def DLose : ℕ → Prop := Lose DMove

/-- **Game J over a position set `T`** (source: 170-gameD-density-proof.md:3–6,
generalised to an arbitrary set `T` so that it can be compared with periodic
approximations): a move subtracts a power of 4 dividing `j` and must land in `T`. -/
def JMoveT (T : Set ℕ) (j i : ℕ) : Prop := ∃ a, 4 ^ a ∣ j ∧ i + 4 ^ a = j ∧ i ∈ T

/-- Losing predicate of game J over `T`. Meaningful for `j ∈ T`. -/
def JLoseT (T : Set ℕ) : ℕ → Prop := Lose (JMoveT T)

/-- Game J proper: positions `S`. -/
def JLose : ℕ → Prop := JLoseT S

/-- The set of losing positions of game J (a subset of `S`). -/
def LJ : Set ℕ := {j | j ∈ S ∧ JLose j}

/-- The set of losing positions of game D (positions are `n ≥ 1`). -/
def LD : Set ℕ := {n | 0 < n ∧ DLose n}

end GameD
