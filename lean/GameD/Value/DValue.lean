/-
Game D — Corollary 9 (cor:LD) (decomposition of the losing set) and Theorem 1 (thm:D) with the
value of the density:  d(L_D) = 1/2 + (2/π²)(1 + λ),  λ = d(L_J)/d(S_J) ∈ [0, 1].
Authorship: Claude (Anthropic).
-/
import GameD.Value.Euler

namespace GameD

open Finset Filter Topology

/-- **Corollary 9 (cor:LD).** `L_D = {n odd} ∪ {2m : m odd squarefree} ∪ {4j : j ∈ L_J}`. -/
theorem LD_decomp :
    LD = {n | Odd n} ∪ {n | ∃ m, n = 2 * m ∧ Odd m ∧ Squarefree m} ∪ {n | ∃ j ∈ LJ, n = 4 * j} := by
  ext n
  simp only [LD, Set.mem_union, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hn, hL⟩
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨m, rfl⟩ := he
      rcases Nat.even_or_odd m with hme | hmo
      · obtain ⟨j, rfl⟩ := hme
        have hj : 0 < j := by omega
        have : DLose (4 * j) := by rwa [show j + j + (j + j) = 4 * j by ring] at hL
        exact Or.inr ⟨j, (dLose_four_mul_iff_LJ hj).mp this, by ring⟩
      · have h2 : (m + m) % 4 = 2 := by obtain ⟨c, rfl⟩ := hmo; omega
        have := (dLose_iff_of_two_mod_four h2).mp hL
        rw [show (m + m) / 2 = m by omega] at this
        exact Or.inl (Or.inr ⟨m, by ring, (SOdd_iff_squarefree.mp ⟨this, hmo⟩)⟩)
    · exact Or.inl (Or.inl ho)
  · rintro ((ho | ⟨m, rfl, hmo, hsq⟩) | ⟨j, hj, rfl⟩)
    · exact ⟨ho.pos, dLose_of_odd ho⟩
    · have h2 : (2 * m) % 4 = 2 := by obtain ⟨c, rfl⟩ := hmo; omega
      refine ⟨by have := hmo.pos; omega, (dLose_iff_of_two_mod_four h2).mpr ?_⟩
      rw [show 2 * m / 2 = m by omega]
      exact (SOdd_iff_squarefree.mpr ⟨hmo, hsq⟩).1
    · have hj0 : 0 < j := hj.1.1
      exact ⟨by omega, (dLose_four_mul_iff_LJ hj0).mpr hj⟩

lemma LD_decomp' :
    LD = {n | n % 2 = 1} ∪ {n | n % 2 = 0 ∧ n / 2 ∈ SOdd} ∪ {n | n % 4 = 0 ∧ n / 4 ∈ LJ} := by
  rw [LD_decomp]
  ext n
  simp only [Set.mem_union, Set.mem_ofPred_eq, Nat.odd_iff]
  apply or_congr (or_congr Iff.rfl ?_) ?_
  · constructor
    · rintro ⟨m, rfl, hmo, hsq⟩
      refine ⟨by omega, ?_⟩
      rw [show 2 * m / 2 = m by omega]
      exact SOdd_iff_squarefree.mpr ⟨Nat.odd_iff.mpr hmo, hsq⟩
    · rintro ⟨h0, h⟩
      have := SOdd_iff_squarefree.mp h
      exact ⟨n / 2, by omega, Nat.odd_iff.mp this.1, this.2⟩
  · constructor
    · rintro ⟨j, hj, rfl⟩
      refine ⟨by omega, ?_⟩
      rwa [show 4 * j / 4 = j by omega]
    · rintro ⟨h0, h⟩
      exact ⟨n / 4, h, by omega⟩

lemma odd_hasDens : HasDens {n | n % 2 = 1} (1 / 2) := by
  have hp : IsPeriod {n | n % 2 = 1} 2 := by
    intro n; simp only [Set.mem_ofPred_eq]; omega
  have h := hasDens_periodic (by norm_num) hp
  have : cnt {n | n % 2 = 1} 2 = 1 := by
    simp [cnt, sum_range_succ, Set.indicator]; decide
  rw [this] at h
  simpa using h

/-- **Theorem 1 (thm:D) (with the value).** With `λ = d(L_J) / d(S_J)`:
`λ ∈ [0, 1]`, `d(L_J) = (8/π²) λ`, `d(S_J) = 8/π²`, and
`d(L_D) = 1/2 + (2/π²)(1 + λ)`. -/
theorem theorem_D :
    HasDens S (8 / Real.pi ^ 2) ∧
    ∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧ HasDens LJ (8 / Real.pi ^ 2 * lam) ∧
      HasDens LD (1 / 2 + 2 / Real.pi ^ 2 * (1 + lam)) := by
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by have := Real.pi_pos; positivity
  obtain ⟨dJ, hJ⟩ := LJ_hasDens
  set lam := dJ / (8 / Real.pi ^ 2)
  have hdJ : dJ = 8 / Real.pi ^ 2 * lam := by simp only [lam]; field_simp
  have hsub : LJ ⊆ S := fun j h => h.1
  have hle : dJ ≤ 8 / Real.pi ^ 2 := dens_le_of_subset hJ S_hasDens_value hsub
  have h0 : 0 ≤ dJ := dens_nonneg hJ
  refine ⟨S_hasDens_value, lam, by positivity, ?_, by rwa [← hdJ], ?_⟩
  · simp only [lam]; rw [div_le_one (by positivity)]; exact hle
  rw [LD_decomp']
  have h1 := odd_hasDens
  have h2 := hasDens_dilate (k := 2) (by norm_num) SOdd_hasDens_value
  have h3 := hasDens_dilate (k := 4) (by norm_num) hJ
  have d12 : Disjoint {n | n % 2 = 1} {n | n % 2 = 0 ∧ n / 2 ∈ SOdd} := by
    rw [Set.disjoint_left]; rintro n h1 ⟨h2, _⟩; simp only [Set.mem_ofPred_eq] at h1; omega
  have d3 : Disjoint ({n | n % 2 = 1} ∪ {n | n % 2 = 0 ∧ n / 2 ∈ SOdd})
      {n | n % 4 = 0 ∧ n / 4 ∈ LJ} := by
    rw [Set.disjoint_left]
    rintro n (h1 | ⟨h1, h1'⟩) ⟨h2, _⟩
    · simp only [Set.mem_ofPred_eq] at h1; omega
    · have := (SOdd_iff_squarefree.mp h1').1
      rw [Nat.odd_iff] at this; omega
  have := hasDens_union (hasDens_union h1 h2 d12) h3 d3
  convert this using 1
  rw [hdJ]; push_cast; field_simp; ring

end GameD
