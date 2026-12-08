/-
Game D — classification of positions not divisible by 4, and of multiples of 4 with
an odd square factor.

Source: 40-game-D-partly-proved.md:5–9 (Theorem, parts 1–3).
Referee check: note170-referee-report.md, row "D classification".
Authorship: Claude (Anthropic).
-/
import GameD.Basic

namespace GameD

/-- Part 1 (40:6): squarefree `n` has no move, hence loses. -/
theorem dLose_of_squarefree {n : ℕ} (h : Squarefree n) : DLose n := by
  unfold DLose
  rw [lose_iff]
  rintro m - ⟨k, hk, hdvd, -, -⟩
  exfalso
  have := h k (by simpa [sq] using hdvd)
  rw [Nat.isUnit_iff] at this
  omega

/-- Parts 2 and 3 (40:7–9), proved jointly by strong induction:
every odd `n` loses, and every even `n ≥ 1` with an odd square divisor `q² > 1` wins. -/
theorem odd_even_aux (n : ℕ) :
    (Odd n → DLose n) ∧ (0 < n → Even n → HasOddSq n → ¬ DLose n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  constructor
  · -- an odd position: every move subtracts an odd square and lands on an even
    -- multiple of that square, which wins for the opponent
    intro hodd
    unfold DLose
    rw [lose_iff]
    rintro m hmn ⟨k, hk, hdvd, hm0, rfl⟩
    have hksq : Odd (k ^ 2) := Odd.of_dvd_nat hodd hdvd
    have hkodd : Odd k := by
      rcases Nat.even_or_odd k with h | h
      · exact absurd (Nat.even_pow.mpr ⟨h, two_ne_zero⟩) (Nat.not_even_iff_odd.mpr hksq)
      · exact h
    refine (ih m hmn).2 hm0 ?_ ⟨k, hkodd, ?_, ?_⟩
    · obtain ⟨a, ha⟩ := hodd
      obtain ⟨b, hb⟩ := hksq
      exact ⟨a - b, by omega⟩
    · obtain ⟨c, hc⟩ := hkodd
      omega
    · have := Nat.dvd_sub hdvd (dvd_refl (k ^ 2))
      simpa using this
  · -- an even position with odd square divisor q²: move to n - q², which is odd
    rintro hn heven ⟨q, hqodd, hq3, t, rfl⟩
    have hqsq : Odd (q ^ 2) := hqodd.pow
    have ht0 : t ≠ 0 := by rintro rfl; simp at hn
    have hteven : Even t := by
      rcases Nat.even_mul.mp heven with h | h
      · exact absurd h (Nat.not_even_iff_odd.mpr hqsq)
      · exact h
    have ht2 : 2 ≤ t := by
      obtain ⟨r, hr⟩ := hteven
      omega
    have hqpos : 0 < q ^ 2 := by positivity
    have hsum : q ^ 2 * (t - 1) + q ^ 2 = q ^ 2 * t := by
      rw [← Nat.mul_succ]
      congr 1
      omega
    have hlt : q ^ 2 * (t - 1) < q ^ 2 * t := by omega
    have hodd' : Odd (q ^ 2 * (t - 1)) := by
      refine hqsq.mul ?_
      obtain ⟨r, hr⟩ := hteven
      exact ⟨r - 1, by omega⟩
    intro hL
    unfold DLose at hL
    rw [lose_iff] at hL
    have hmpos : 0 < q ^ 2 * (t - 1) := Nat.mul_pos hqpos (by omega)
    exact hL _ hlt ⟨q, by omega, dvd_mul_right _ _, hmpos, hsum⟩ ((ih _ hlt).1 hodd')

/-- Part 2 (40:7): every odd `n` loses (squarefree or not). -/
theorem dLose_of_odd {n : ℕ} (h : Odd n) : DLose n := (odd_even_aux n).1 h

/-- Part 3 (40:8): an even `n ≥ 1` with an odd square divisor `q² > 1` wins. -/
theorem not_dLose_of_even_of_hasOddSq {n : ℕ} (hn : 0 < n) (he : Even n)
    (hq : HasOddSq n) : ¬ DLose n :=
  (odd_even_aux n).2 hn he hq

/-- A non-squarefree `n` with `4 ∤ n` has an odd square divisor `p²`, `p` an odd prime. -/
theorem hasOddSq_of_not_squarefree {n : ℕ} (h4 : ¬ 4 ∣ n) (hsq : ¬ Squarefree n) :
    HasOddSq n := by
  rw [Nat.squarefree_iff_prime_squarefree] at hsq
  push Not at hsq
  obtain ⟨p, hp, hpp⟩ := hsq
  rcases hp.eq_two_or_odd' with rfl | hodd
  · exact absurd hpp h4
  · exact ⟨p, hodd, by have := hp.two_le; obtain ⟨c, hc⟩ := hodd; omega, by simpa [sq] using hpp⟩

/-- 40:8, "every non-squarefree n ≡ 2 (mod 4) wins": for `n ≡ 2 (mod 4)`,
`n` loses iff `n` is squarefree. -/
theorem dLose_iff_squarefree_of_two_mod_four {n : ℕ} (h : n % 4 = 2) :
    DLose n ↔ Squarefree n := by
  refine ⟨fun hL => ?_, dLose_of_squarefree⟩
  by_contra hsq
  exact not_dLose_of_even_of_hasOddSq (by omega) (Nat.even_iff.mpr (by omega))
    (hasOddSq_of_not_squarefree (by omega) hsq) hL

end GameD
