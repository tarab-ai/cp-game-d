/-
Game D — Lemma C (holes at truncations are almost sure), elementary version.

Source: 178-hole-cut-general-theorem.md:13–21 (Lemma C, δ_C → 0) and the reviewer's
geometric-rate variant at 178:75–78. The notes prove it with characters + Chebyshev
(O(1/C)) or with a conditional-probability step (geometric). This file uses a third,
purely combinatorial argument, which is Claude's (formaliser's) choice and is NOT in
the notes [inference flagged]: with
  G t = {j : 9 ∤ ⌊j / 16^i⌋ for all i < t},
among the 16 numbers 16m, …, 16m + 15 at least one is a multiple of 9, so
  #(G (t+1) ∩ [0, 16M)) ≤ 15 · #(G t ∩ [0, M)),
hence #(G t ∩ [0, N)) ≤ (15/16)^t · N + 16^(t+1).
Since 9 ∣ ⌊j/4^c⌋ ⇒ 9 ∣ y_c(j) ⇒ y_c(j) is a hole, the "no hole among the first C
truncations" set is contained in G ⌊C/2⌋ (shown in JDensity.lean).
Authorship: Claude (Anthropic).
-/
import GameD.Sieve

namespace GameD

open Finset

def G (t : ℕ) : Set ℕ := {j | ∀ i < t, ¬ 9 ∣ j / 16 ^ i}

lemma mem_G_succ {t j : ℕ} (h : j ∈ G (t + 1)) : ¬ 9 ∣ j ∧ j / 16 ∈ G t := by
  refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
  have := h (i + 1) (by omega)
  rwa [Nat.div_div_eq_div_mul, ← pow_succ'] 

lemma block_le (t M : ℕ) :
    ∑ s ∈ range 16, (G (t + 1)).indicator (fun _ => (1 : ℕ)) (16 * M + s)
      ≤ 15 * (G t).indicator (fun _ => (1 : ℕ)) M := by
  by_cases hM : M ∈ G t
  · rw [Set.indicator_of_mem hM]
    set s0 := (9 - (16 * M) % 9) % 9 with hs0
    have hs0lt : s0 ∈ range 16 := by rw [mem_range]; omega
    have h9 : 9 ∣ 16 * M + s0 := Nat.dvd_of_mod_eq_zero (by omega)
    rw [← add_sum_erase _ _ hs0lt]
    have hz : (G (t + 1)).indicator (fun _ => (1 : ℕ)) (16 * M + s0) = 0 := by
      apply Set.indicator_of_notMem
      intro hm
      exact (mem_G_succ hm).1 h9
    rw [hz, zero_add]
    calc ∑ x ∈ (range 16).erase s0, (G (t + 1)).indicator (fun _ => (1 : ℕ)) (16 * M + x)
        ≤ ∑ _x ∈ (range 16).erase s0, 1 := sum_le_sum fun x _ => ind_le_one _ _
      _ = 15 := by rw [sum_const, card_erase_of_mem hs0lt]; simp
      _ = 15 * 1 := by ring
  · rw [Set.indicator_of_notMem hM, mul_zero, Nat.le_zero]
    apply sum_eq_zero
    intro s hs
    apply Set.indicator_of_notMem
    intro hm
    apply hM
    have := (mem_G_succ hm).2
    rw [mem_range] at hs
    have e : (16 * M + s) / 16 = M := by omega
    rwa [e] at this

lemma cnt_G_succ (t M : ℕ) : cnt (G (t + 1)) (16 * M) ≤ 15 * cnt (G t) M := by
  induction M with
  | zero => simp [cnt]
  | succ M ih =>
    rw [show 16 * (M + 1) = 16 * M + 16 by ring, cnt_add, cnt_add]
    have := block_le t M
    simp only [range_one, sum_singleton, add_zero]
    omega

/-- **Lemma C, counting form.** -/
theorem cnt_G_le (t N : ℕ) : (cnt (G t) N : ℝ) ≤ (15 / 16 : ℝ) ^ t * N + 16 ^ (t + 1) := by
  induction t generalizing N with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, pow_one]
    have : (cnt (G 0) N : ℝ) ≤ N := by exact_mod_cast cnt_le _ _
    linarith
  | succ t ih =>
    set M := N / 16 + 1
    have hNM : N ≤ 16 * M := by omega
    have h1 : cnt (G (t + 1)) N ≤ 15 * cnt (G t) M :=
      (cnt_mono_right _ hNM).trans (cnt_G_succ t M)
    have hMR : (M : ℝ) ≤ N / 16 + 1 := by
      have : ((N / 16 : ℕ) : ℝ) ≤ N / 16 := Nat.cast_div_le
      simp only [M]; push_cast; linarith
    have hih := ih M
    have hp : (0 : ℝ) ≤ (15 / 16 : ℝ) ^ t := by positivity
    have hp1 : (15 / 16 : ℝ) ^ t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h16 : (1 : ℝ) ≤ 16 ^ t := one_le_pow₀ (by norm_num)
    have h16' : (16 : ℝ) ^ (t + 1) = 16 ^ t * 16 := pow_succ _ _
    have h16'' : (16 : ℝ) ^ (t + 1 + 1) = 16 ^ t * 16 * 16 := by rw [pow_succ, h16']
    calc (cnt (G (t + 1)) N : ℝ) ≤ 15 * (cnt (G t) M : ℝ) := by exact_mod_cast h1
      _ ≤ 15 * ((15 / 16 : ℝ) ^ t * M + 16 ^ (t + 1)) := by linarith
      _ ≤ 15 * ((15 / 16 : ℝ) ^ t * (N / 16 + 1) + 16 ^ (t + 1)) := by
          have := mul_le_mul_of_nonneg_left hMR hp
          linarith
      _ = (15 / 16 : ℝ) ^ (t + 1) * N + 15 * (15 / 16 : ℝ) ^ t + 15 * 16 ^ (t + 1) := by ring
      _ ≤ (15 / 16 : ℝ) ^ (t + 1) * N + 16 ^ (t + 1 + 1) := by
          rw [h16'', h16']; nlinarith

end GameD
