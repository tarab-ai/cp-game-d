/-
Further statements of Sections 1–6 of the paper for Γ(b, B):
* Lemma 12 (lem:C), "in particular": ud(N_C) → 0; and the constants c₀ = 1, ℓ = 2, θ = 15/16
  for game J;
* game J is Γ(4, {p² : p odd prime});
* Lemma 15 (lem:pattern) (local patterns have densities and periodic approximations);
* Remark 17 (rem:empty) (B = ∅: the losing positions are the odd numbers, density 1/2).
Authorship: Claude (Anthropic).
-/
import GameD.Gen.Main

namespace GameD.Gen

open Finset Filter Topology

/-- **Lemma 12 (lem:C), "in particular".** `ud(N_C) → 0`. -/
theorem udens_NC_tendsto {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hB : ∃ β ∈ B, 0 < β) :
    ∀ ε > (0 : ℝ), ∃ C0, ∀ C ≥ C0, UDensLE (NC b B C) ε := by
  intro ε hε
  obtain ⟨c0, ℓ, θ, hc0, hℓ, hθ0, hθ1, h⟩ := lemma_C hb hB
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one hε hθ1
  refine ⟨c0 + t * ℓ, fun C hC => ?_⟩
  apply udensLE_of_bound (K := θ ^ (t + 1) * (b : ℝ) ^ (c0 + (t + 1) * ℓ))
  intro N
  have hN : (0 : ℝ) ≤ N := by positivity
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · simp [cnt]; positivity
  have h1 := h (t + 1) (by omega) C (by simpa using hC) N hN0
  have h2 : (cnt (NC b B C) N : ℝ) ≤ cnt (NC b B C) (N + 1) := by
    exact_mod_cast cnt_mono_right _ (Nat.le_succ N)
  have h3 : θ ^ (t + 1) ≤ θ ^ t := pow_le_pow_of_le_one hθ0 hθ1.le (by omega)
  have h4 : θ ^ (t + 1) * N ≤ ε * N := mul_le_mul_of_nonneg_right (h3.trans ht.le) hN
  nlinarith

/-! ### Game J as an instance -/

lemma S_eq_SB : S = SB OddPSq := by
  ext n
  simp only [S, SB, Set.mem_ofPred_eq, hasOddSq_iff_prime, not_exists, not_and]
  constructor
  · rintro ⟨hn, h⟩
    exact ⟨hn, by rintro _ ⟨p, hp, h2, rfl⟩; exact h p hp h2⟩
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun p hp h2 => h _ ⟨p, hp, h2, rfl⟩⟩

/-- Game J is `Γ(4, B)` with `B` the set of squares of odd primes. -/
theorem LJ_eq_LG : LJ = LG 4 OddPSq := by
  unfold LJ LG JLose JLoseT GLose
  rw [← S_eq_SB]
  rfl

/-- **Lemma 12 (lem:C) for game J** with `c₀ = 1`, `ℓ = 2`, `θ = 15/16`. -/
theorem lemma_C_J : ∀ t, 1 ≤ t → ∀ C, 1 + (t - 1) * 2 ≤ C → ∀ x : ℕ,
    (cnt (NC 4 OddPSq C) (x + 1) : ℝ) ≤ (15 / 16 : ℝ) ^ t * (x + (4 : ℝ) ^ (1 + t * 2)) := by
  have h := lemma_C_explicit (b := 4) (B := OddPSq) (c0 := 1) (ℓ := 2) (m := 9) (by norm_num)
    le_rfl (by norm_num) (by norm_num) (fun c j hc hd hS => by
      apply hS.2 9 ⟨3, Nat.prime_three, by norm_num, by norm_num⟩
      exact dvd_mul_of_dvd_right hd _)
  intro t ht C hC x
  have := h t ht C hC x
  norm_num at this ⊢
  exact this

/-! ### Lemma 15 (lem:pattern): local patterns -/

/-- `A_{w,ρ}`: positive `j` whose window `(1_S(j), 1_S(j-1), …, 1_S(j-b^C+1))` is `w`
(with `1_S(n) = 0` for `n ≤ 0`) and with `j mod b^C = ρ`. -/
def Apat (b : ℕ) (B : Set ℕ) (C : ℕ) (w : ℕ → Bool) (ρ : ℕ) : Set ℕ :=
  {j | 0 < j ∧ (∀ i < b ^ C, (j - i ∈ SB B ↔ w i = true)) ∧ j % b ^ C = ρ}

/-- **Lemma 15 (lem:pattern).** Each `A_{w,ρ}` has a natural density, and for every `ε > 0` there is a
periodic set `A'` with `ud(A_{w,ρ} ∆ A') ≤ ε`. -/
theorem lemma_pattern {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hB : ∀ β ∈ B, 2 ≤ β)
    (hs : Summable (fun β : B => (1 : ℝ) / β)) (C : ℕ) (w : ℕ → Bool) (ρ : ℕ) :
    (∃ d, HasDens (Apat b B C w ρ) d) ∧
    ∀ ε > (0 : ℝ), ∃ (A' : Set ℕ) (p : ℕ), 0 < p ∧ IsPeriod A' p ∧
      UDensLE (symmDiff (Apat b B C w ρ) A') ε := by
  have hpos : ∀ β ∈ B, 0 < β := fun β hβ => by have := hB β hβ; omega
  have hs' : Summable (wM B) := by
    rw [wM, ← summable_subtype_iff_indicator]; exact hs
  have approx : ∀ ε > (0 : ℝ), ∃ (A' E : Set ℕ) (p : ℕ) (K : ℝ), 0 < p ∧ IsPeriod A' p ∧
      (∀ n, n ∉ E → (n ∈ Apat b B C w ρ ↔ n ∈ A')) ∧ ∀ N, (cnt E N : ℝ) ≤ ε * N + K := by
    intro ε hε
    have htail := (tendsto_tailM hs').const_mul ((b : ℝ) ^ C + 1)
    rw [mul_zero] at htail
    obtain ⟨P, hP⟩ := (htail.eventually (ge_mem_nhds hε)).exists
    set p := b ^ C * P.factorial
    have hpB : ∀ β ∈ B, β ≤ P → β ∣ p := fun β hβ hβP =>
      dvd_mul_of_dvd_right (dvd_factorial_of_le hpos P β hβ hβP) _
    have hbp : b ^ C ∣ p := dvd_mul_right _ _
    have hp0 : 0 < p := by positivity
    have hbC : b ^ C ≤ p := Nat.le_of_dvd hp0 hbp
    set A' := {j | (∀ i < b ^ C, (j + p - i ∈ SP B P ↔ w i = true)) ∧ j % b ^ C = ρ}
    refine ⟨A', {n | n < b ^ C} ∪ Wset b B C P, p, b ^ C, hp0, ?_, ?_, ?_⟩
    · intro n
      simp only [A', Set.mem_ofPred_eq]
      have hm : (n + p) % b ^ C = n % b ^ C := add_mod_of_dvd hbp
      rw [hm]
      refine and_congr_left fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
      rw [show n + p + p - i = (n + p - i) + p by omega]
      exact iff_of_eq (by rw [propext (SP_shift hpB (by omega))])
    · intro n hn
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt] at hn
      obtain ⟨hnC, hW⟩ := hn
      simp only [Apat, A', Set.mem_ofPred_eq]
      have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hnC
      have key : ∀ i < b ^ C, (n - i ∈ SB B ↔ n + p - i ∈ SP B P) := by
        intro i hi
        rw [show n + p - i = (n - i) + p by omega, SP_shift hpB (by omega)]
        constructor
        · exact fun h => SB_subset_SP B P h
        · intro h
          by_contra hS
          exact hW ⟨i, mem_range.mpr (by omega), by omega, h, hS⟩
      constructor
      · rintro ⟨_, h1, h2⟩
        exact ⟨fun i hi => (key i hi).symm.trans (h1 i hi), h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨hn0, fun i hi => (key i hi).trans (h1 i hi), h2⟩
    · intro N
      have h1 : (cnt ({n | n < b ^ C} ∪ Wset b B C P) N : ℝ) ≤
          cnt {n | n < b ^ C} N + cnt (Wset b B C P) N := by exact_mod_cast cnt_union_le _ _ N
      have h2 : (cnt {n | n < b ^ C} N : ℝ) ≤ b ^ C := by exact_mod_cast cnt_lt_le _ N
      have h3 := cnt_Wset (b := b) hpos hs' C P N
      have hN : (0 : ℝ) ≤ N := by positivity
      have h4 : ((b : ℝ) ^ C + 1) * (tailM B P * N) ≤ ε * N := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hP hN
      push_cast at h2 h3 ⊢
      linarith
  refine ⟨hasDens_of_approx approx, fun ε hε => ?_⟩
  obtain ⟨A', E, p, K, hp, hA', hag, hE⟩ := approx ε hε
  refine ⟨A', p, hp, hA', udensLE_of_bound (K := K) fun N => ?_⟩
  exact (by exact_mod_cast cnt_symmDiff_le_of_agree hag N :
    (cnt (symmDiff (Apat b B C w ρ) A') N : ℝ) ≤ cnt E N).trans (hE N)

/-! ### Remark 17 (rem:empty): B = ∅ -/

lemma glose_empty {b : ℕ} (hb : 2 ≤ b) :
    ∀ n, 0 < n → (GLose b (SB ∅) n ↔ Odd n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn
  unfold GLose
  rw [lose_iff]
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_odd_iff_even] at hodd
    have hn2 : 2 ≤ n := by obtain ⟨c, hc⟩ := hodd; omega
    have hmv : GMove b (SB ∅) n (n - 1) :=
      ⟨0, by simp, by simp; omega, ⟨by omega, by simp⟩⟩
    apply h (n - 1) (by omega) hmv
    exact (ih (n - 1) (by omega) (by omega)).mpr
      (by obtain ⟨c, hc⟩ := hodd; exact ⟨c - 1, by omega⟩)
  · intro hodd m hmn ⟨a, hd, hsum, hm⟩
    have hm0 : 0 < m := hm.1
    show ¬ GLose b (SB ∅) m
    rw [ih m hmn hm0]
    have hpodd : Odd (b ^ a) := Odd.of_dvd_nat hodd hd
    intro hmo
    have : Even (m + b ^ a) := hmo.add_odd hpodd
    rw [hsum] at this
    exact (Nat.not_even_iff_odd.mpr hodd) this

/-- **Remark 17 (rem:empty).** For `B = ∅` the losing positions of `Γ(b, ∅)` are exactly the odd
numbers, so `d(𝓛) = 1/2`. -/
theorem remark_empty {b : ℕ} (hb : 2 ≤ b) :
    LG b ∅ = {n | Odd n} ∧ HasDens (LG b ∅) (1 / 2) := by
  have heq : LG b ∅ = {n | Odd n} := by
    ext n
    simp only [LG, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hS, hL⟩; exact (glose_empty hb n hS.1).mp hL
    · intro ho
      exact ⟨⟨ho.pos, by simp⟩, (glose_empty hb n ho.pos).mpr ho⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  have : {n : ℕ | Odd n} = {n | n % 2 = 1} := by ext n; simp [Nat.odd_iff]
  rw [this]
  exact odd_hasDens

end GameD.Gen
