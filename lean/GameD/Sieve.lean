/-
Game D — the periodic sieve approximations `TP P` of `S`, their periodicity, and the
tail bound `#{j < N : j ∈ TP P \ S} ≤ N / P`.

Source: 178-hole-cut-general-theorem.md:27–29 ("S_P ... periodic"; "S and S_P differ
on at most x·Σ_{β>P} 1/β ... integers up to x"), with the reviewer simplification at
178:73 (Σ_{β>P} ⌊x/β⌋ ≤ x·tail_P directly). Here B = {q² : q odd, q ≥ 3} (all odd
squares, not only prime squares; the sieved set is the same) and the tail
Σ_{q>P} 1/q² ≤ 1/P is proved by telescoping.
Authorship: Claude (Anthropic).
-/
import GameD.HoleCut

namespace GameD

open Finset

/-- `S` sieved only by odd squares `q²` with `q ≤ P`. -/
def TP (P : ℕ) : Set ℕ := {j | 0 < j ∧ ∀ q, Odd q → 3 ≤ q → q ≤ P → ¬ q ^ 2 ∣ j}

lemma S_subset_TP (P : ℕ) : S ⊆ TP P := by
  rintro j ⟨hj, hS⟩
  exact ⟨hj, fun q hq hq3 _ hd => hS ⟨q, hq, hq3, hd⟩⟩

/-- `m` is "admissible" for `P` if every `q²` (q odd, 3 ≤ q ≤ P) divides `m`. -/
def Adm (P m : ℕ) : Prop := ∀ q, Odd q → 3 ≤ q → q ≤ P → q ^ 2 ∣ m

lemma adm_factorial (P : ℕ) : Adm P (P.factorial ^ 2) := fun q _ hq3 hqP =>
  pow_dvd_pow_of_dvd (Nat.dvd_factorial (by omega) hqP) 2

lemma adm_mul {P m : ℕ} (h : Adm P m) (k : ℕ) : Adm P (k * m) := fun q hq hq3 hqP =>
  dvd_mul_of_dvd_right (h q hq hq3 hqP) k

lemma TP_periodic {P m : ℕ} (hP : 3 ≤ P) (hm : Adm P m) : IsPeriod (TP P) m := by
  intro n
  have h9 : 3 ^ 2 ∣ m := hm 3 (by decide) le_rfl hP
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, TP, Set.mem_ofPred_eq, lt_irrefl, false_and, iff_false, not_and]
    intro _ h
    exact h 3 (by decide) le_rfl hP h9
  · simp only [TP, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h⟩
      refine ⟨hn, fun q hq hq3 hqP hd => h q hq hq3 hqP ?_⟩
      exact dvd_add hd (hm q hq hq3 hqP)
    · rintro ⟨_, h⟩
      refine ⟨by omega, fun q hq hq3 hqP hd => h q hq hq3 hqP ?_⟩
      exact (Nat.dvd_add_left (hm q hq hq3 hqP)).mp hd

/-- Multiples of `k` that are `> 0`, below `N`: at most `N / k`. -/
lemma cnt_multiples (k N : ℕ) : cnt {j | 0 < j ∧ k ∣ j} N ≤ N / k := by
  have h : ∀ N, cnt {j | 0 < j ∧ k ∣ j} (N + 1) ≤ N / k := by
    intro N
    induction N with
    | zero => simp [cnt]
    | succ N ih =>
      rw [cnt_add, Nat.succ_div]
      simp only [range_one, sum_singleton]
      by_cases hd : k ∣ N + 1
      · simp only [hd, ite_true]
        have := ind_le_one {j | 0 < j ∧ k ∣ j} (N + 1 + 0)
        omega
      · simp [hd]
        omega
  cases N with
  | zero => simp [cnt]
  | succ N => exact (h N).trans (Nat.div_le_div_right (by omega))

lemma tail_sum (P : ℕ) (hP : 1 ≤ P) (n : ℕ) :
    ∑ q ∈ Ico (P + 1) (P + 1 + n), (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / P - 1 / (P + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show P + 1 + (n + 1) = (P + 1 + n) + 1 by ring, sum_Ico_succ_top (by omega)]
    have hm : (1 : ℝ) ≤ (P : ℝ) + n := by
      have : (1 : ℝ) ≤ P := by exact_mod_cast hP
      have : (0 : ℝ) ≤ n := by positivity
      linarith
    have key : (1 : ℝ) / ((P + 1 + n : ℕ) : ℝ) ^ 2 ≤ 1 / (P + n) - 1 / (P + n + 1) := by
      push_cast
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    push_cast at ih key ⊢
    have e : (P : ℝ) + ((n : ℝ) + 1) = P + n + 1 := by ring
    rw [e]
    linarith

lemma tail_sum' (P : ℕ) (hP : 1 ≤ P) (N : ℕ) :
    ∑ q ∈ Ico (P + 1) N, (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / P := by
  by_cases hN : N ≤ P + 1
  · rw [Ico_eq_empty (by omega)]
    simp only [sum_empty, one_div]
    positivity
  · obtain ⟨n, rfl⟩ : ∃ n, N = P + 1 + n := ⟨N - (P + 1), by omega⟩
    have := tail_sum P hP n
    have : (0 : ℝ) ≤ 1 / (P + n) := by positivity
    linarith

/-- **Sieve tail** (178:28–29 with 178:73): `#{j < N : j ∈ TP P \ S} ≤ N / P`. -/
theorem cnt_TP_diff (P : ℕ) (hP : 1 ≤ P) (N : ℕ) : (cnt (TP P \ S) N : ℝ) ≤ N / P := by
  have hsub : ∀ j, j < N → j ∈ TP P \ S → ∃ q ∈ Ico (P + 1) N, j ∈ {j | 0 < j ∧ q ^ 2 ∣ j} := by
    rintro j hjN ⟨⟨hj0, hT⟩, hS⟩
    have hodd : HasOddSq j := by
      by_contra h
      exact hS ⟨hj0, h⟩
    obtain ⟨q, hq, hq3, hd⟩ := hodd
    have hqP : P < q := by
      by_contra h
      exact hT q hq hq3 (by omega) hd
    have hqj : q ^ 2 ≤ j := Nat.le_of_dvd hj0 hd
    have hqq : q ≤ q ^ 2 := by nlinarith
    exact ⟨q, mem_Ico.mpr ⟨hqP, by omega⟩, hj0, hd⟩
  -- restrict to j < N
  have h1 : cnt (TP P \ S) N ≤ cnt {j | ∃ q ∈ Ico (P + 1) N, j ∈ {j | 0 < j ∧ q ^ 2 ∣ j}} N := by
    unfold cnt
    apply sum_le_sum
    intro j hj
    rw [mem_range] at hj
    by_cases hm : j ∈ TP P \ S
    · have := hsub j hj hm
      simp only [Set.indicator, hm, ite_true]
      rw [if_pos (show j ∈ {j | ∃ q ∈ Ico (P + 1) N, j ∈ {j | 0 < j ∧ q ^ 2 ∣ j}} from this)]
    · simp [Set.indicator, hm]
  have h2 := cnt_biUnion_le (Ico (P + 1) N) (fun q => {j | 0 < j ∧ q ^ 2 ∣ j}) N
  have h3 : ∀ q ∈ Ico (P + 1) N, (cnt {j | 0 < j ∧ q ^ 2 ∣ j} N : ℝ) ≤ N * (1 / (q : ℝ) ^ 2) := by
    intro q _
    calc (cnt {j | 0 < j ∧ q ^ 2 ∣ j} N : ℝ) ≤ ((N / q ^ 2 : ℕ) : ℝ) := by
          exact_mod_cast cnt_multiples _ _
      _ ≤ (N : ℝ) / ((q ^ 2 : ℕ) : ℝ) := Nat.cast_div_le
      _ = N * (1 / (q : ℝ) ^ 2) := by push_cast; ring
  have hPR : (0 : ℝ) < P := by exact_mod_cast hP
  calc (cnt (TP P \ S) N : ℝ) ≤ ∑ q ∈ Ico (P + 1) N, (cnt {j | 0 < j ∧ q ^ 2 ∣ j} N : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ q ∈ Ico (P + 1) N, N * (1 / (q : ℝ) ^ 2) := sum_le_sum h3
    _ = N * ∑ q ∈ Ico (P + 1) N, (1 / (q : ℝ) ^ 2) := by rw [mul_sum]
    _ ≤ N * (1 / P) := mul_le_mul_of_nonneg_left (tail_sum' P hP N) (by positivity)
    _ = N / P := by ring

end GameD
