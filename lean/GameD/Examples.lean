/-
Game D — the worked examples and numerical constants stated in the paper
(Sections 1 and 9), checked by kernel evaluation (`decide`) against the
definitions, via a fuel-bounded evaluator for game J proved correct here.
Authorship: Claude (Anthropic).
-/
import GameD.Gen.LargeBase
import Mathlib.Analysis.Real.Pi.Bounds

namespace GameD

open Finset

/-- Decidability of membership in `S` (a bounded search for `q`). -/
instance decS : DecidablePred (· ∈ S) := fun n =>
  decidable_of_iff (0 < n ∧ ∀ q < n + 1, ¬ (q % 2 = 1 ∧ 3 ≤ q ∧ n % q ^ 2 = 0)) (by
    constructor
    · rintro ⟨hn, h⟩
      refine ⟨hn, ?_⟩
      rintro ⟨q, hq, hq3, hd⟩
      have : q ^ 2 ≤ n := Nat.le_of_dvd hn hd
      exact h q (by nlinarith) ⟨Nat.odd_iff.mp hq, hq3, Nat.mod_eq_zero_of_dvd hd⟩
    · rintro ⟨hn, h⟩
      exact ⟨hn, fun q _ ⟨hq, hq3, hd⟩ =>
        h ⟨q, Nat.odd_iff.mpr hq, hq3, Nat.dvd_of_mod_eq_zero hd⟩⟩)

/-- Fuel-bounded evaluator: `jlB f j = true` iff `j` loses in game J (for `j ≤ f`). -/
def jlB : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, j => (List.range (j + 1)).all fun a =>
      !(decide (4 ^ a ∣ j) && decide (4 ^ a < j) && decide (j - 4 ^ a ∈ S) && jlB f (j - 4 ^ a))

theorem jlB_correct : ∀ f j, j ≤ f → (jlB f j = true ↔ JLose j) := by
  intro f
  induction f with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    subst this
    simp only [jlB, true_iff]
    unfold JLose JLoseT
    rw [lose_iff]
    intro m hm; omega
  | succ f ih =>
    intro j hj
    unfold JLose JLoseT
    rw [lose_iff]
    simp only [jlB, List.all_eq_true, List.mem_range, Bool.not_eq_true', Bool.and_eq_false_iff,
      decide_eq_false_iff_not]
    constructor
    · rintro h m hm ⟨a, hd, hsum, hmS⟩ hL
      have ha : a < j + 1 := by
        have := Nat.lt_pow_self (n := a) (by norm_num : 1 < 4)
        have : 4 ^ a ≤ j := Nat.le_of_dvd (by have := hmS.1; omega) hd
        omega
      have hpos : 0 < 4 ^ a := by positivity
      rcases h a ha with ((h1 | h1) | h1) | h1
      · exact h1 hd
      · exact h1 (by have := hmS.1; omega)
      · exact h1 (by rwa [show j - 4 ^ a = m by omega])
      · rw [show j - 4 ^ a = m by omega] at h1
        have := (ih m (by omega)).mpr hL
        rw [this] at h1
        exact Bool.noConfusion h1
    · intro h a _
      by_contra hc
      simp only [not_or, not_not] at hc
      obtain ⟨⟨⟨hd, hlt⟩, hS⟩, hL⟩ := hc
      have hpos : 0 < 4 ^ a := by positivity
      have hL' := (ih (j - 4 ^ a) (by omega)).mp (by simpa using hL)
      exact h (j - 4 ^ a) (by omega) ⟨a, hd, by omega, hS⟩ hL'

/-- Evaluator for game D on `1 ≤ n ≤ 100`, via Corollary 9 (cor:LD). -/
def ldB (n : ℕ) : Bool :=
  n % 2 == 1 || (n % 2 == 0 && decide (n / 2 ∈ S) && (n / 2) % 2 == 1) ||
    (n % 4 == 0 && decide (n / 4 ∈ S) && jlB 100 (n / 4))

theorem ldB_correct {n : ℕ} (hn : n ≤ 400) : (ldB n = true ↔ n ∈ LD) := by
  rw [LD_decomp']
  simp only [ldB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Set.mem_union, Set.mem_ofPred_eq, SOdd, Set.mem_ofPred_eq, Nat.odd_iff, LJ]
  rw [jlB_correct 100 (n / 4) (by omega)]
  simp only [and_assoc]

/-! ### Section 1: small cases -/

/-- The winning positions of game D up to 100 (Section 1). -/
theorem winning_upto_100 : ∀ n, 1 ≤ n → n ≤ 100 →
    (¬ DLose n ↔ n ∈ [8, 16, 18, 24, 32, 36, 44, 50, 52, 54, 60, 64, 72, 80, 88, 90, 96, 98, 100]) := by
  have key : ∀ n < 101, 1 ≤ n →
      (ldB n = false ↔ n ∈ [8, 16, 18, 24, 32, 36, 44, 50, 52, 54, 60, 64, 72, 80, 88, 90, 96,
        98, 100]) := by decide
  intro n h1 h2
  have := key n (by omega) h1
  rw [← this]
  have hc := ldB_correct (n := n) (by omega)
  simp only [LD, Set.mem_ofPred_eq] at hc
  constructor
  · intro h; by_contra h'; simp only [Bool.not_eq_false] at h'; exact h (hc.mp h').2
  · intro h h'; rw [hc.mpr ⟨by omega, h'⟩] at h; exact Bool.noConfusion h

set_option maxRecDepth 100000 in
open Classical in
/-- "The other 81 positions up to 100 are losing." -/
theorem losing_count_100 : ((Icc 1 100).filter (fun n => n ∈ LD)).card = 81 := by
  classical
  have : (Icc 1 100).filter (fun n => n ∈ LD) = (Icc 1 100).filter (fun n => ldB n = true) := by
    apply filter_congr
    intro n hn
    rw [mem_Icc] at hn
    exact (ldB_correct (by omega)).symm
  rw [this]
  decide

/-- The moves from 72 lead to 68, 63 and 36. -/
theorem moves_72 : ∀ m, DMove 72 m ↔ m = 68 ∨ m = 63 ∨ m = 36 := by
  intro m
  constructor
  · rintro ⟨k, hk2, hd, hm, hsum⟩
    have hk8 : k ≤ 8 := by nlinarith
    interval_cases k <;> simp_all <;> omega
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, le_rfl, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- 12 and 16 are odd-squarefree, 18 is not. -/
theorem examples_S : 12 ∈ S ∧ 16 ∈ S ∧ 18 ∉ S := by decide

/-- In game J, 10 has no move. -/
theorem ten_no_move : ∀ i, ¬ JMoveT S 10 i := by
  rintro i ⟨a, hd, hsum, hiS⟩
  have ha : a ≤ 1 := by
    by_contra h
    have : 4 ^ 2 ∣ 10 := dvd_trans (pow_dvd_pow 4 (by omega)) hd
    norm_num at this
  interval_cases a
  · have : i = 9 := by simp at hsum; omega
    subst this; exact absurd hiS (by decide)
  · norm_num at hd

/-! ### Example 7 (ex:149) (j = 149) -/

theorem example_149 :
    Nat.digits 4 149 = [1, 1, 1, 2] ∧ Gen.yc 4 1 149 = 148 ∧ Gen.yc 4 2 149 = 144 ∧
    144 ∉ S ∧ 147 ∉ S ∧ 145 ∈ S ∧ 146 ∈ S ∧ 148 ∈ S ∧ 149 ∈ S ∧
    JLose 145 ∧ ¬ JLose 146 ∧ JLose 148 ∧ ¬ JLose 149 ∧ ¬ DLose 596 := by
  have h1 : jlB 149 145 = true := by decide
  have h2 : jlB 149 146 = false := by decide
  have h3 : jlB 149 148 = true := by decide
  have h4 : jlB 149 149 = false := by decide
  have hS : 149 ∈ S := by decide
  have hJ : ¬ JLose 149 := by
    rw [← jlB_correct 149 149 le_rfl, h4]; exact Bool.false_ne_true
  refine ⟨by norm_num, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    hS, (jlB_correct 149 145 (by norm_num)).mp h1, ?_, (jlB_correct 149 148 (by norm_num)).mp h3,
    hJ, ?_⟩
  · rw [← jlB_correct 149 146 (by norm_num), h2]; exact Bool.false_ne_true
  · rw [show 596 = 4 * 149 by norm_num, dLose_four_mul_iff hS]; exact hJ

/-! ### Numerical constants -/

/-- `8/π² = 0.8105695` to seven decimals (Section 9). -/
theorem eight_div_pi_sq : |8 / Real.pi ^ 2 - 0.8105695| < 5e-8 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
  rw [abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; nlinarith

/-- The formula of Theorem 1 (thm:D) with `λ = 0.525083` gives `0.809046` (Sections 1, 9). -/
theorem formula_value : |1 / 2 + 2 / Real.pi ^ 2 * (1 + 0.525083) - 0.809046| < 5e-7 := by
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  have hp : (0 : ℝ) < Real.pi ^ 2 := by positivity
  have e : 1 / 2 + 2 / Real.pi ^ 2 * (1 + 0.525083) - 0.809046 =
      3.050166 / Real.pi ^ 2 - 0.309046 := by ring
  rw [e, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; nlinarith

end GameD
