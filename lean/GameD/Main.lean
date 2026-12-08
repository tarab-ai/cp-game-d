/-
Game D — summary of the formalised results (all proved, no `sorry`).

Positions n ≥ 1; a move subtracts a square d = k² > 1 with d ∣ n, landing on a
position ≥ 1; a player with no move loses (`DMove`, `DLose` in Basic.lean).
Authorship: Claude (Anthropic). Mathematics: Claude's notes 40, 96, 170, 178
(copies in ../sources/); formalisation: Claude.
-/
import GameD.DDensity

namespace GameD

/-- 1. Classification (40:5–9). -/
theorem classification :
    (∀ n, Squarefree n → DLose n) ∧
    (∀ n, Odd n → DLose n) ∧
    (∀ n, 0 < n → Even n → HasOddSq n → ¬ DLose n) :=
  ⟨fun _ h => dLose_of_squarefree h, fun _ h => dLose_of_odd h,
    fun _ h0 he hq => not_dLose_of_even_of_hasOddSq h0 he hq⟩

/-- 2. Reduction D → J (96:30, 170:80–84): for j ∈ S, 4j loses in D iff j loses in J;
for j ∉ S (j > 0), 4j wins in D. -/
theorem reduction :
    (∀ j, j ∈ S → (DLose (4 * j) ↔ JLose j)) ∧
    (∀ j, 0 < j → j ∉ S → ¬ DLose (4 * j)) :=
  ⟨fun _ h => dLose_four_mul_iff h, fun j hj hS =>
    not_dLose_four_mul_of_hasOddSq hj (by by_contra h; exact hS ⟨hj, h⟩)⟩

/-- 3. Density (178, b = 4, via 170's transfer): the losing sets of games J and D,
and the position set S of game J, have natural densities. -/
theorem density :
    (∃ d, HasDens LJ d) ∧ (∃ d, HasDens LD d) ∧ (∃ d, HasDens S d) :=
  ⟨LJ_hasDens, LD_hasDens, S_hasDens⟩

end GameD
