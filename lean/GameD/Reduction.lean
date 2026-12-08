/-
Game D → game J reduction for the residual class n = 4j, j ∈ S.

Sources: 96-gameD-residual-results.md:30 (statement, verified to 2·10⁵ there),
170-gameD-density-proof.md:80–84 (proof). Referee: note170-referee-report.md,
row "D → J reduction".
Authorship: Claude (Anthropic).
-/
import GameD.Classification

namespace GameD

/-- If `j ∈ S` and `k² ∣ 4j` with `k ≠ 0`, then `k` is a power of two (170:81). -/
theorem eq_two_pow_of_sq_dvd {j k : ℕ} (hj : j ∈ S) (hk0 : k ≠ 0) (hk : k ^ 2 ∣ 4 * j) :
    ∃ b, k = 2 ^ b := by
  obtain ⟨b, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hk0
  refine ⟨b, ?_⟩
  have hr2 : r ^ 2 ∣ 4 * j :=
    dvd_trans (pow_dvd_pow_of_dvd (dvd_mul_left r (2 ^ b)) 2) hk
  have hcop : Nat.Coprime (r ^ 2) 4 := by
    have : Nat.Coprime r 2 := Nat.coprime_two_right.mpr hr
    simpa using Nat.Coprime.pow 2 2 this
  have hrj : r ^ 2 ∣ j := hcop.dvd_of_dvd_mul_left hr2
  have hr3 : ¬ 3 ≤ r := fun h3 => hj.2 ⟨r, hr, h3, hrj⟩
  obtain ⟨c, hc⟩ := hr
  have : r = 1 := by omega
  simp [this]

/-- Moving from `4j` to `4i` in game D with `k = 2^(a+1)`. -/
theorem four_pow_eq (a : ℕ) : (2 ^ (a + 1)) ^ 2 = 4 * 4 ^ a := by
  have h : (4 : ℕ) ^ a = 2 ^ (2 * a) := by rw [pow_mul]; norm_num
  rw [h]
  ring

/-- If `i ∉ S`, `i ≥ 1`, then `i` has an odd square divisor. -/
theorem hasOddSq_of_not_mem_S {i : ℕ} (hi : 0 < i) (h : i ∉ S) : HasOddSq i := by
  by_contra h'
  exact h ⟨hi, h'⟩

/-- **D → J reduction** (96:30, proved at 170:80–84): for `j ∈ S`,
`4j` loses in game D iff `j` loses in game J. -/
theorem dLose_four_mul_iff {j : ℕ} (hj : j ∈ S) : DLose (4 * j) ↔ JLose j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
  unfold DLose JLose JLoseT
  rw [lose_iff DMove, lose_iff (JMoveT S)]
  constructor
  · -- a J-move j → i gives the D-move 4j → 4i
    intro hD i hij ⟨a, hdvd, hsum, hiS⟩ hJi
    refine hD (4 * i) (by omega) ⟨2 ^ (a + 1), ?_, ?_, ?_, ?_⟩ ((ih i hij hiS).mpr hJi)
    · have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
      rw [pow_succ]; omega
    · rw [four_pow_eq]; exact mul_dvd_mul_left 4 hdvd
    · have := hiS.1; omega
    · rw [four_pow_eq]; omega
  · -- every D-move from 4j subtracts 4^b; it lands on 4i, and if i ∉ S the landing
    -- point is an even number with an odd square divisor, which wins for the opponent
    intro hJ m hm ⟨k, hk, hdvd, hm0, hsum⟩ hDm
    obtain ⟨b, rfl⟩ := eq_two_pow_of_sq_dvd hj (by omega) hdvd
    have hb : 1 ≤ b := by
      rcases Nat.eq_zero_or_pos b with rfl | h
      · simp at hk
      · exact h
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    rw [four_pow_eq] at hdvd hsum
    have hdvd' : 4 ^ a ∣ j := (mul_dvd_mul_iff_left (by norm_num : (4 : ℕ) ≠ 0)).mp hdvd
    set e := 4 ^ a with he
    have hm4 : m = 4 * (j - e) := by omega
    have hilt : j - e < j := by
      have : 0 < e := by positivity
      omega
    by_cases hiS : j - e ∈ S
    · refine hJ (j - e) hilt ⟨a, hdvd', by omega, hiS⟩ ?_
      exact (ih (j - e) hilt hiS).mp (hm4 ▸ hDm)
    · have hipos : 0 < j - e := by omega
      obtain ⟨q, hq, hq3, hqd⟩ := hasOddSq_of_not_mem_S hipos hiS
      refine not_dLose_of_even_of_hasOddSq hm0 ⟨2 * (j - e), by omega⟩
        ⟨q, hq, hq3, hm4 ▸ dvd_mul_of_dvd_right hqd 4⟩ ?_
      exact hDm

/-- Residual class: a multiple of 4, `4j ≥ 4`, whose `j` has an odd square divisor,
wins in game D (40:8 applied to `n = 4j`). -/
theorem not_dLose_four_mul_of_hasOddSq {j : ℕ} (hj : 0 < j) (h : HasOddSq j) :
    ¬ DLose (4 * j) := by
  obtain ⟨q, hq, hq3, hqd⟩ := h
  exact not_dLose_of_even_of_hasOddSq (by omega) ⟨2 * j, by omega⟩
    ⟨q, hq, hq3, dvd_mul_of_dvd_right hqd 4⟩

end GameD
