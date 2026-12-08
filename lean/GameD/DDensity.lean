/-
Game D — the losing set has a natural density; so does S.

Source: transfer from J to D at 170-gameD-density-proof.md:80–84 (referee report row
"D → J reduction": odd n lose; n ≡ 2 mod 4 lose iff squarefree; n = 4j lose iff
j ∈ S and j loses in J). Here the transfer is done at the level of periodic
approximants, so no separate lemma about densities of dilated sets is needed:
  LD agrees with
    {n odd} ∪ {n ≡ 2 (mod 4) : n/2 ∈ TP P} ∪ {n ≡ 0 (mod 4) : n/4 ∈ Acp C P}
  outside {n ≡ 2 : n/2 ∈ TP P \ S} ∪ {n ≡ 0 : n/4 ∈ Wset C P ∪ Kset C}.
The numerical value 1/2 + (2/π²)(1 + L) (170, 122) is NOT formalised: it needs
dens S = 8/π², i.e. the density 6/π² of squarefree numbers, which Mathlib v4.36.0
does not provide.
Authorship: Claude (Anthropic).
-/
import GameD.JDensity

namespace GameD

open Finset

/-- `n ≡ 2 (mod 4)` loses iff `n/2 ∈ S` (40:8 plus `dLose_of_squarefree`). -/
lemma dLose_iff_of_two_mod_four {n : ℕ} (h : n % 4 = 2) : DLose n ↔ n / 2 ∈ S := by
  rw [dLose_iff_squarefree_of_two_mod_four h]
  have hn : n = 2 * (n / 2) := by omega
  have hm : (n / 2) % 2 = 1 := by omega
  constructor
  · intro hsq
    refine ⟨by omega, ?_⟩
    rintro ⟨q, hq, hq3, hd⟩
    have : q * q ∣ n := by rw [hn, ← sq]; exact dvd_mul_of_dvd_right hd 2
    have := hsq q this
    rw [Nat.isUnit_iff] at this
    omega
  · rintro ⟨hpos, hS⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hpp
    rcases hp.eq_two_or_odd' with rfl | hodd
    · omega
    · apply hS
      refine ⟨p, hodd, ?_, ?_⟩
      · have := hp.two_le; obtain ⟨c, hc⟩ := hodd; omega
      · have hcop : Nat.Coprime (p ^ 2) 2 :=
          Nat.Coprime.pow_left 2 (Nat.coprime_two_right.mpr hodd)
        have hcop' : Nat.Coprime (p * p) 2 := by rwa [sq] at hcop
        have hd : p * p ∣ 2 * (n / 2) := by rw [← hn]; exact hpp
        rw [sq]
        exact Nat.Coprime.dvd_of_dvd_mul_left hcop' hd

/-- `n = 4j`, `j > 0`: loses iff `j ∈ LJ`. -/
lemma dLose_four_mul_iff_LJ {j : ℕ} (hj : 0 < j) : DLose (4 * j) ↔ j ∈ LJ := by
  by_cases hS : j ∈ S
  · rw [dLose_four_mul_iff hS]
    exact ⟨fun h => ⟨hS, h⟩, fun h => h.2⟩
  · have hq : HasOddSq j := by by_contra h; exact hS ⟨hj, h⟩
    exact ⟨fun h => absurd h (not_dLose_four_mul_of_hasOddSq hj hq), fun h => absurd h.1 hS⟩

/-- Periodic approximant of `LD`. -/
def BD (C P : ℕ) : Set ℕ :=
  {n | n % 2 = 1} ∪ {n | n % 4 = 2 ∧ n / 2 ∈ TP P} ∪ {n | n % 4 = 0 ∧ n / 4 ∈ Acp C P}

/-- Exceptional set for `LD`. -/
def DD (C P : ℕ) : Set ℕ :=
  {n | n % 4 = 2 ∧ n / 2 ∈ TP P \ S} ∪ {n | n % 4 = 0 ∧ n / 4 ∈ Wset C P ∪ Kset C}

lemma BD_periodic {C P : ℕ} (hP : 3 ≤ P) :
    IsPeriod (BD C P) (4 * (4 ^ C * P.factorial ^ 2)) := by
  intro n
  set X := 4 ^ C * P.factorial ^ 2
  have hT := TP_periodic hP (adm_mul (adm_mul (adm_factorial P) (4 ^ C)) 2)
  have hA := Acp_periodic (C := C) hP (dvd_mul_right (4 ^ C) (P.factorial ^ 2))
    (adm_mul (adm_factorial P) _)
  have e2 : (n + 4 * X) / 2 = n / 2 + 2 * X := by omega
  have e4 : (n + 4 * X) / 4 = n / 4 + X := by omega
  have m2 : (n + 4 * X) % 2 = n % 2 := by omega
  have m4 : (n + 4 * X) % 4 = n % 4 := by omega
  simp only [BD, Set.mem_union, Set.mem_ofPred_eq, e2, e4, m2, m4]
  rw [hT, hA]

lemma LD_agree {C P : ℕ} (hP : 3 ≤ P) : ∀ n, n ∉ DD C P → (n ∈ LD ↔ n ∈ BD C P) := by
  intro n hn
  simp only [DD, BD, LD, Set.mem_union, Set.mem_ofPred_eq, Set.mem_sdiff, not_or,
    not_and] at hn ⊢
  obtain ⟨h2, h0⟩ := hn
  have hmod : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  rcases hmod with h | h | h | h
  · have e : n = 4 * (n / 4) := by omega
    have hB : ¬ n % 2 = 1 ∧ ¬ n % 4 = 2 := by omega
    rcases Nat.eq_zero_or_pos (n / 4) with hz | hz
    · have : n = 0 := by omega
      subst this
      simp only [lt_irrefl, false_and, false_iff]
      rintro ((h1 | ⟨h1, _⟩) | ⟨_, h1⟩)
      · omega
      · omega
      · exact absurd h1.1.1 (by simp)
    · have := h0 h
      rw [show (0 < n ∧ DLose n) ↔ n / 4 ∈ LJ by
        rw [e, dLose_four_mul_iff_LJ hz]; simp only [show 4 * (n / 4) / 4 = n / 4 by omega]
        exact ⟨fun h => h.2, fun h' => ⟨by omega, h'⟩⟩]
      rw [LJ_agree hP (n / 4) (by simpa [Set.mem_union] using this)]
      constructor
      · intro hA; exact Or.inr ⟨h, hA⟩
      · rintro ((h1 | ⟨h1, _⟩) | ⟨_, hA⟩)
        · omega
        · omega
        · exact hA
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    exact ⟨fun _ => Or.inl (Or.inl (by omega)), fun _ => ⟨by omega, dLose_of_odd hodd⟩⟩
  · rw [show (0 < n ∧ DLose n) ↔ n / 2 ∈ S from
      ⟨fun h' => (dLose_iff_of_two_mod_four h).mp h'.2,
       fun h' => ⟨by omega, (dLose_iff_of_two_mod_four h).mpr h'⟩⟩]
    have := h2 h
    constructor
    · intro hS; exact Or.inl (Or.inr ⟨h, S_subset_TP P hS⟩)
    · rintro ((h1 | ⟨_, hT⟩) | ⟨h1, _⟩)
      · omega
      · by_contra hS; exact this hT hS
      · omega
  · have hodd : Odd n := Nat.odd_iff.mpr (by omega)
    exact ⟨fun _ => Or.inl (Or.inl (by omega)), fun _ => ⟨by omega, dLose_of_odd hodd⟩⟩

lemma cnt_DD (C P N : ℕ) :
    cnt (DD C P) N ≤ cnt (TP P \ S) N + cnt (Wset C P ∪ Kset C) N := by
  refine (cnt_union_le _ _ N).trans (add_le_add ?_ ?_)
  · apply cnt_le_of_injOn (fun n => n / 2)
    · rintro n ⟨_, h⟩; exact ⟨h, Nat.div_le_self _ _⟩
    · rintro a ⟨ha, _⟩ b ⟨hb, _⟩ hab
      simp only at hab
      omega
  · apply cnt_le_of_injOn (fun n => n / 4)
    · rintro n ⟨_, h⟩; exact ⟨h, Nat.div_le_self _ _⟩
    · rintro a ⟨ha, _⟩ b ⟨hb, _⟩ hab
      simp only at hab
      omega

/-- **Theorem (170 / 178 via 170's transfer).** The set of losing positions of
game D has a natural density. -/
theorem LD_hasDens : ∃ d, HasDens LD d := by
  apply hasDens_of_approx
  intro ε hε
  obtain ⟨C, P, K, hP, hPε, hK⟩ := LJ_budget (ε / 2) (by positivity)
  refine ⟨BD C P, DD C P, 4 * (4 ^ C * P.factorial ^ 2), K, by positivity,
    BD_periodic hP, LD_agree hP, fun N => ?_⟩
  have h1 : (cnt (DD C P) N : ℝ) ≤ cnt (TP P \ S) N + cnt (Wset C P ∪ Kset C) N := by
    exact_mod_cast cnt_DD C P N
  have h2 := cnt_TP_diff P (by omega) N
  have h3 := hK N
  have hPR : (3 : ℝ) ≤ P := by exact_mod_cast hP
  have hN : (0 : ℝ) ≤ N := by positivity
  have h4 : (N : ℝ) / P ≤ ε / 2 * N := by
    calc (N : ℝ) / P = 1 / P * N := by ring
      _ ≤ ε / 2 * N := mul_le_mul_of_nonneg_right hPε hN
  linarith

/-- `S` (positions of game J) has a natural density. -/
theorem S_hasDens : ∃ d, HasDens S d := by
  apply hasDens_of_approx
  intro ε hε
  obtain ⟨P0, hP0⟩ := exists_nat_gt (1 / ε)
  set P := max P0 3
  have hP : 3 ≤ P := le_max_right _ _
  refine ⟨TP P, TP P \ S, P.factorial ^ 2, 0, by positivity,
    TP_periodic hP (adm_factorial P), fun n hn => ?_, fun N => ?_⟩
  · exact ⟨fun h => S_subset_TP P h, fun h => by by_contra hS; exact hn ⟨h, hS⟩⟩
  · have h2 := cnt_TP_diff P (by omega) N
    have hPR : (P0 : ℝ) ≤ P := by exact_mod_cast le_max_left P0 3
    have hPpos : (0 : ℝ) < P := by
      have : (3 : ℝ) ≤ P := by exact_mod_cast hP
      linarith
    have : 1 / (P : ℝ) ≤ ε := by
      rw [div_le_iff₀ hPpos]; rw [div_lt_iff₀ hε] at hP0; nlinarith
    have hN : (0 : ℝ) ≤ N := by positivity
    calc (cnt (TP P \ S) N : ℝ) ≤ N / P := h2
      _ = 1 / P * N := by ring
      _ ≤ ε * N := mul_le_mul_of_nonneg_right this hN
      _ = ε * N + 0 := by ring

end GameD
