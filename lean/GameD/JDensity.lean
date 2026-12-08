/-
Game J — the losing set has a natural density.

Source: 178-hole-cut-general-theorem.md:1–5 (Theorem, specialised to b = 4,
B = {p² : p odd prime}; game J = 170's game) and 178:23–31 (proof).
Structure of the formal proof:
* `Acp C P` (approximant): j ∈ TP P, some truncation y_c(j), c < C, is a hole of
  TP P, and j loses in game J played on TP P. It is periodic with period
  4^C·(P!)² (hole cut applied to y and y + period).
* Outside `Wset C P ∪ Kset C` the approximant agrees with the true losing set LJ
  (hole cut applied to S and TP P with the same cut point).
  - `Wset C P`: S and TP P differ somewhere in [j − 4^C, j]; count ≤ (4^C+1)·N/P.
  - `Kset C`: no c < C has 9 ∣ ⌊j/4^c⌋; contained in G ⌊C/2⌋, count ≤ (15/16)^t N + 16^(t+1).
* `hasDens_of_approx` (Count.lean) closes.
Authorship: Claude (Anthropic).
-/
import GameD.LemmaC

namespace GameD

open Finset

/-- Truncation `y_c(j) = 4^c ⌊j / 4^c⌋` (178:7). -/
def yc (c j : ℕ) : ℕ := 4 ^ c * (j / 4 ^ c)

/-- Periodic approximant of `LJ`. -/
def Acp (C P : ℕ) : Set ℕ :=
  {j | j ∈ TP P ∧ (∃ c < C, yc c j ∉ TP P) ∧ JLoseT (TP P) j}

/-- `S` and `TP P` differ somewhere in `[j − 4^C, j]`. -/
def Wset (C P : ℕ) : Set ℕ :=
  {j | ∃ k ∈ range (4 ^ C + 1), j ∈ {j | k ≤ j ∧ j - k ∈ TP P \ S}}

/-- No truncation `c < C` with `9 ∣ ⌊j/4^c⌋`. -/
def Kset (C : ℕ) : Set ℕ := {j | ∀ c < C, ¬ 9 ∣ j / 4 ^ c}

lemma yc_add_mod (c j : ℕ) : yc c j + j % 4 ^ c = j := Nat.div_add_mod j (4 ^ c)

lemma jlose_shift {P C m n c : ℕ} (hP : 3 ≤ P) (hm4 : 4 ^ C ∣ m) (hm : Adm P m)
    (hn : n ∈ TP P) (hc : c < C) (hyc : yc c n ∉ TP P) :
    JLoseT (TP P) (n + m) ↔ JLoseT (TP P) n := by
  have hT := TP_periodic hP hm
  have h4 : 4 ^ c ∣ m := dvd_trans (pow_dvd_pow 4 hc.le) hm4
  set y := yc c n with hydef
  set R := n % 4 ^ c with hRdef
  have hn' : y + R = n := yc_add_mod c n
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · exfalso; apply hyc; rw [h, add_zero] at hn'; rw [hn']; exact hn
    · exact h
  have hRlt : R < 4 ^ c := Nat.mod_lt _ (by positivity)
  have hy : 4 ^ c ∣ y := dvd_mul_right _ _
  have key := hole_cut (T := TP P) (T' := TP P) (y := y) (y' := y + m) (R := R) hy
    (dvd_add hy h4) hyc (by rw [hT]; exact hyc) hRlt
    (fun r _ _ => by rw [add_right_comm, hT]) R hR0 le_rfl
  rw [hn'] at key
  rw [show n + m = y + m + R by omega]
  exact key.symm

lemma Acp_periodic {C P m : ℕ} (hP : 3 ≤ P) (hm4 : 4 ^ C ∣ m) (hm : Adm P m) :
    IsPeriod (Acp C P) m := by
  intro n
  have hT := TP_periodic hP hm
  have hy : ∀ c < C, yc c (n + m) = yc c n + m := by
    intro c hc
    have h4 : 4 ^ c ∣ m := dvd_trans (pow_dvd_pow 4 hc.le) hm4
    unfold yc
    rw [Nat.add_div_of_dvd_left h4, mul_add, Nat.mul_div_cancel' h4]
  have hex : (∃ c < C, yc c (n + m) ∉ TP P) ↔ (∃ c < C, yc c n ∉ TP P) := by
    constructor
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      rwa [hy c hc, hT] at h
    · rintro ⟨c, hc, h⟩
      refine ⟨c, hc, ?_⟩
      rwa [hy c hc, hT]
  simp only [Acp, Set.mem_ofPred_eq]
  rw [hT, hex]
  constructor
  · rintro ⟨hn, ⟨c, hc, hyc⟩, hL⟩
    exact ⟨hn, ⟨c, hc, hyc⟩, (jlose_shift hP hm4 hm hn hc hyc).mp hL⟩
  · rintro ⟨hn, ⟨c, hc, hyc⟩, hL⟩
    exact ⟨hn, ⟨c, hc, hyc⟩, (jlose_shift hP hm4 hm hn hc hyc).mpr hL⟩

/-- Outside `Wset ∪ Kset`, `LJ` and the approximant agree. -/
lemma LJ_agree {C P : ℕ} (hP : 3 ≤ P) :
    ∀ j, j ∉ Wset C P ∪ Kset C → (j ∈ LJ ↔ j ∈ Acp C P) := by
  intro j hj
  simp only [Set.mem_union, not_or] at hj
  obtain ⟨hW, hK⟩ := hj
  have hW' : ∀ k ≤ 4 ^ C, k ≤ j → j - k ∈ TP P → j - k ∈ S := by
    intro k hk hkj hT
    by_contra hS
    exact hW ⟨k, mem_range.mpr (by omega), hkj, hT, hS⟩
  simp only [Kset, Set.mem_ofPred_eq, not_forall, not_not] at hK
  obtain ⟨c, hc, h9⟩ := hK
  have h9y : 3 ^ 2 ∣ yc c j := dvd_mul_of_dvd_right (by simpa using h9) _
  have hyT : yc c j ∉ TP P := fun h => h.2 3 (by decide) le_rfl hP h9y
  have hyS : yc c j ∉ S := fun h => hyT (S_subset_TP P h)
  have hcC : 4 ^ c ≤ 4 ^ C := Nat.pow_le_pow_right (by norm_num) hc.le
  simp only [LJ, Acp, JLose, Set.mem_ofPred_eq]
  by_cases hjS : j ∈ S
  · have hjT := S_subset_TP P hjS
    set R := j % 4 ^ c
    have hn' : yc c j + R = j := yc_add_mod c j
    have hR0 : 0 < R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · exfalso; apply hyS; rw [h, add_zero] at hn'; rw [hn']; exact hjS
      · exact h
    have hRlt : R < 4 ^ c := Nat.mod_lt _ (by positivity)
    have key := hole_cut (T := S) (T' := TP P) (y := yc c j) (y' := yc c j) (R := R)
      (dvd_mul_right _ _) (dvd_mul_right _ _) hyS hyT hRlt
      (fun r hr0 hrR => ⟨fun h => S_subset_TP P h, fun h => by
        have := hW' (R - r) (by omega) (by omega) (by rwa [show j - (R - r) = yc c j + r by omega])
        rwa [show j - (R - r) = yc c j + r by omega] at this⟩) R hR0 le_rfl
    rw [hn'] at key
    exact ⟨fun ⟨_, h⟩ => ⟨hjT, ⟨c, hc, hyT⟩, key.mp h⟩, fun ⟨_, _, h⟩ => ⟨hjS, key.mpr h⟩⟩
  · constructor
    · rintro ⟨h, _⟩; exact absurd h hjS
    · rintro ⟨hT, _, _⟩
      exact absurd (by simpa using hW' 0 (by positivity) (by omega) (by simpa using hT)) hjS

lemma Kset_subset_G {C t : ℕ} (h : 2 * t ≤ C) : Kset C ⊆ G t := by
  intro j hj i hi
  have := hj (2 * i) (by omega)
  rwa [pow_mul, show (4 : ℕ) ^ 2 = 16 by norm_num] at this

lemma cnt_Wset (C P : ℕ) (hP : 1 ≤ P) (N : ℕ) :
    (cnt (Wset C P) N : ℝ) ≤ (4 ^ C + 1) * (N / P) := by
  have h1 := cnt_biUnion_le (range (4 ^ C + 1)) (fun k => {j | k ≤ j ∧ j - k ∈ TP P \ S}) N
  have h2 : ∀ k ∈ range (4 ^ C + 1),
      (cnt {j | k ≤ j ∧ j - k ∈ TP P \ S} N : ℝ) ≤ N / P := fun k _ =>
    (by exact_mod_cast cnt_shift_le _ k N : (cnt {j | k ≤ j ∧ j - k ∈ TP P \ S} N : ℝ)
      ≤ cnt (TP P \ S) N).trans (cnt_TP_diff P hP N)
  calc (cnt (Wset C P) N : ℝ)
      ≤ ∑ k ∈ range (4 ^ C + 1), (cnt {j | k ≤ j ∧ j - k ∈ TP P \ S} N : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _k ∈ range (4 ^ C + 1), ((N : ℝ) / P) := sum_le_sum h2
    _ = (4 ^ C + 1) * (N / P) := by simp

/-- Error budget for given ε: parameters `C = 2t`, `P ≥ 3`. -/
lemma LJ_budget (ε : ℝ) (hε : 0 < ε) :
    ∃ C P : ℕ, ∃ K : ℝ, 3 ≤ P ∧ (1 : ℝ) / P ≤ ε ∧ ∀ N, (cnt (Wset C P ∪ Kset C) N : ℝ) ≤ ε * N + K := by
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (half_pos hε) (by norm_num : (15 / 16 : ℝ) < 1)
  obtain ⟨P0, hP0⟩ := exists_nat_gt (2 * (4 ^ (2 * t) + 1) / ε)
  refine ⟨2 * t, max P0 3, 16 ^ (t + 1), le_max_right _ _, ?_, fun N => ?_⟩
  · have hPpos : (0 : ℝ) < max P0 3 := by
      have : (3 : ℝ) ≤ (max P0 3 : ℕ) := by exact_mod_cast le_max_right P0 3
      linarith
    have hPR : (P0 : ℝ) ≤ (max P0 3 : ℕ) := by exact_mod_cast le_max_left P0 3
    have h4 : (1 : ℝ) ≤ 4 ^ (2 * t) := one_le_pow₀ (by norm_num)
    rw [div_le_iff₀ hPpos]
    rw [div_lt_iff₀ hε] at hP0
    nlinarith
  set C := 2 * t
  set P := max P0 3
  have hPR : (P0 : ℝ) ≤ P := by exact_mod_cast le_max_left P0 3
  have hPpos : (0 : ℝ) < P := by
    have : (3 : ℝ) ≤ P := by exact_mod_cast le_max_right P0 3
    linarith
  have hW := cnt_Wset C P (by omega) N
  have hK : (cnt (Kset C) N : ℝ) ≤ (15 / 16 : ℝ) ^ t * N + 16 ^ (t + 1) :=
    (by exact_mod_cast cnt_mono (Kset_subset_G le_rfl) N : (cnt (Kset C) N : ℝ) ≤ cnt (G t) N).trans
      (cnt_G_le t N)
  have hU : (cnt (Wset C P ∪ Kset C) N : ℝ) ≤ cnt (Wset C P) N + cnt (Kset C) N := by
    exact_mod_cast cnt_union_le _ _ N
  have hN : (0 : ℝ) ≤ N := by positivity
  have hcoef : (4 ^ C + 1 : ℝ) / P ≤ ε / 2 := by
    rw [div_le_iff₀ hPpos]
    rw [div_lt_iff₀ hε] at hP0
    nlinarith
  have h1 : (4 ^ C + 1 : ℝ) * (N / P) ≤ ε / 2 * N := by
    calc (4 ^ C + 1 : ℝ) * (N / P) = (4 ^ C + 1 : ℝ) / P * N := by ring
      _ ≤ ε / 2 * N := mul_le_mul_of_nonneg_right hcoef hN
  have h2 : (15 / 16 : ℝ) ^ t * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right ht.le hN
  linarith

/-- **Theorem (178, b = 4; equivalently 170).** The set of losing positions of game J
has a natural density. -/
theorem LJ_hasDens : ∃ d, HasDens LJ d := by
  apply hasDens_of_approx
  intro ε hε
  obtain ⟨C, P, K, hP, -, hK⟩ := LJ_budget ε hε
  refine ⟨Acp C P, Wset C P ∪ Kset C, 4 ^ C * P.factorial ^ 2, K, by positivity,
    Acp_periodic hP (dvd_mul_right _ _) (adm_mul (adm_factorial P) _), LJ_agree hP, hK⟩

end GameD
