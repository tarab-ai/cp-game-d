/-
Game D — densities of sieved sets via the Chinese remainder theorem.

For a set `M` of pairwise coprime moduli with `Σ_{m ∈ M} 1/m < ∞` and `k ≤ m` for all
`m ∈ M`, the set
  X(M, k) = {n ≥ k : n mod m ≥ k for every m ∈ M}
has a natural density `d`, and every finite partial product `∏_{m ∈ F} (1 - k/m)` with
`M ∩ [0, P] ⊆ F ⊆ M` is within `k · Σ_{m ∈ M, m > P} 1/m` of `d`.

Uses: k = 1 gives the sets S(B) of the paper (Section 7: "if the elements of B are
pairwise coprime, the Chinese remainder theorem shows ... d(S(B)) = ∏(1 - 1/β)");
M = {p² : p odd prime} and 1 ≤ k ≤ 9 gives the sets T_k of Section 8.
Authorship: Claude (Anthropic).
-/
import GameD.Value.Density
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.ChineseRemainder

namespace GameD

open Finset Filter Topology

/-- Finite sieve: residues `≥ k` modulo every `m ∈ F`. -/
def Ysv (F : Finset ℕ) (k : ℕ) : Set ℕ := {n | ∀ m ∈ F, k ≤ n % m}

/-- Infinite sieve: `n ≥ k` and residues `≥ k` modulo every `m ∈ M`. -/
def Xsv (M : Set ℕ) (k : ℕ) : Set ℕ := {n | k ≤ n ∧ ∀ m ∈ M, k ≤ n % m}

lemma add_mod_of_dvd {n p m : ℕ} (h : m ∣ p) : (n + p) % m = n % m := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, Nat.add_mul_mod_self_right]

lemma Ysv_periodic (F : Finset ℕ) (k : ℕ) {p : ℕ} (hp : ∀ m ∈ F, m ∣ p) :
    IsPeriod (Ysv F k) p := by
  intro n
  simp only [Ysv, Set.mem_ofPred_eq]
  refine forall_congr' fun m => imp_congr_right fun hm => ?_
  rw [add_mod_of_dvd (hp m hm)]

lemma mem_Ysv_mod {F : Finset ℕ} {k b n : ℕ} (hb : ∀ m ∈ F, m ∣ b) :
    n ∈ Ysv F k ↔ n % b ∈ Ysv F k := by
  simp only [Ysv, Set.mem_ofPred_eq]
  refine forall_congr' fun m => imp_congr_right fun hm => ?_
  rw [Nat.mod_mod_of_dvd _ (hb m hm)]

/-- CRT counting for two coprime moduli. -/
lemma card_crt {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (co : a.Coprime b)
    (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    ((range (a * b)).filter (fun n => P (n % a) ∧ Q (n % b))).card =
      ((range a).filter P).card * ((range b).filter Q).card := by
  rw [← card_product]
  apply card_nbij (fun n => (n % a, n % b))
  · intro n hn
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq]
    exact ⟨⟨Nat.mod_lt _ ha, hn.2.1⟩, ⟨Nat.mod_lt _ hb, hn.2.2⟩⟩
  · intro n hn n' hn' h
    simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn hn'
    simp only [Prod.mk.injEq] at h
    have : n ≡ n' [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul co).mp ⟨h.1, h.2⟩
    exact this.eq_of_lt_of_lt hn.1 hn'.1
  · rintro ⟨r, s⟩ hrs
    simp only [coe_product, coe_filter, mem_range, Set.mem_prod, Set.mem_ofPred_eq] at hrs
    set c := Nat.chineseRemainder co r s
    have hc := c.2
    refine ⟨c.1, ?_, ?_⟩
    · simp only [coe_filter, mem_range, Set.mem_ofPred_eq]
      have h1 : c.1 % a = r := by
        have := hc.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.1.1]
      have h2 : c.1 % b = s := by
        have := hc.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.2.1]
      refine ⟨Nat.chineseRemainder_lt_mul co r s ha.ne' hb.ne', ?_, ?_⟩
      · rw [h1]; exact hrs.1.2
      · rw [h2]; exact hrs.2.2
    · simp only [Prod.mk.injEq]
      constructor
      · have := hc.1; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.1.1]
      · have := hc.2; unfold Nat.ModEq at this; rw [this, Nat.mod_eq_of_lt hrs.2.1]

/-- **CRT count.** For pairwise coprime positive moduli `F` with `k ≤ m` (`m ∈ F`):
`#{n < ∏F : n mod m ≥ k ∀ m ∈ F} = ∏ (m - k)`. -/
theorem cnt_Ysv (F : Finset ℕ) (k : ℕ) (hF : (F : Set ℕ).Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ F, 0 < m) (hk : ∀ m ∈ F, k ≤ m) :
    cnt (Ysv F k) (∏ m ∈ F, m) = ∏ m ∈ F, (m - k) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    simp [cnt, Ysv]
  | insert a F ha ih =>
    have hF' : (F : Set ℕ).Pairwise Nat.Coprime := hF.mono (by simp)
    have ih' := ih hF' (fun m hm => hpos m (mem_insert_of_mem hm))
      (fun m hm => hk m (mem_insert_of_mem hm))
    rw [prod_insert ha, prod_insert ha]
    set b := ∏ m ∈ F, m
    have hapos : 0 < a := hpos a (mem_insert_self a F)
    have hbpos : 0 < b := prod_pos fun m hm => hpos m (mem_insert_of_mem hm)
    have hdvd : ∀ m ∈ F, m ∣ b := fun m hm => dvd_prod_of_mem _ hm
    have co : a.Coprime b := by
      apply Nat.Coprime.prod_right
      intro m hm
      exact hF (mem_insert_self a F) (mem_insert_of_mem hm) (by rintro rfl; exact ha hm)
    rw [cnt_eq_card]
    have e : (range (a * b)).filter (fun n => n ∈ Ysv (insert a F) k) =
        (range (a * b)).filter (fun n => k ≤ n % a ∧ n % b ∈ Ysv F k) := by
      apply filter_congr
      intro n _
      simp only [Ysv, Set.mem_ofPred_eq, mem_insert, forall_eq_or_imp]
      exact and_congr_right fun _ => forall_congr' fun m => imp_congr_right fun hm => by
        rw [Nat.mod_mod_of_dvd _ (hdvd m hm)]
    rw [e, card_crt hapos hbpos co (fun r => k ≤ r) (fun s => s ∈ Ysv F k), ← cnt_eq_card, ih']
    congr 1
    have : (range a).filter (fun r => k ≤ r) = Ico k a := by
      ext r; simp only [mem_filter, mem_range, mem_Ico]; tauto
    rw [this, Nat.card_Ico]

/-- Density of the finite sieve set. -/
theorem hasDens_Ysv (F : Finset ℕ) (k : ℕ) (hF : (F : Set ℕ).Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ F, 0 < m) (hk : ∀ m ∈ F, k ≤ m) :
    HasDens (Ysv F k) (∏ m ∈ F, (1 - (k : ℝ) / m)) := by
  have hp : 0 < ∏ m ∈ F, m := prod_pos hpos
  have h := hasDens_periodic hp (Ysv_periodic F k fun m hm => dvd_prod_of_mem _ hm)
  rw [cnt_Ysv F k hF hpos hk] at h
  convert h using 1
  push_cast
  rw [← prod_div_distrib]
  apply prod_congr rfl
  intro m hm
  have hmR : (0 : ℝ) < m := by exact_mod_cast hpos m hm
  rw [Nat.cast_sub (hk m hm)]
  field_simp

/-- At most `k · (N / m)` numbers `n < N` with `n ≥ k` have `n mod m < k`. -/
lemma cnt_small_res (k m N : ℕ) (hm : 0 < m) :
    cnt {n | k ≤ n ∧ n % m < k} N ≤ k * (N / m) := by
  classical
  rw [cnt_eq_card]
  calc ((range N).filter (· ∈ {n | k ≤ n ∧ n % m < k})).card
      ≤ (range k ×ˢ Icc 1 (N / m)).card := by
        apply card_le_card_of_injOn (fun n => (n % m, n / m))
        · intro n hn
          simp only [coe_filter, mem_range, Set.mem_ofPred_eq] at hn
          simp only [coe_product, coe_range, coe_Icc, Set.mem_prod, Set.mem_Iio, Set.mem_Icc]
          refine ⟨hn.2.2, ?_, Nat.div_le_div_right hn.1.le⟩
          by_contra h0
          have h1 : n / m = 0 := Nat.lt_one_iff.mp (not_le.mp h0)
          have h2 : n < m := by
            rcases Nat.div_eq_zero_iff.mp h1 with h | h
            · omega
            · exact h
          rw [Nat.mod_eq_of_lt h2] at hn
          omega
        · intro n _ n' _ h
          simp only [Prod.mk.injEq] at h
          rw [← Nat.mod_add_div n m, ← Nat.mod_add_div n' m, h.1, h.2]
    _ = k * (N / m) := by simp

lemma cnt_mono_lt {A B : Set ℕ} {N : ℕ} (h : ∀ n < N, n ∈ A → n ∈ B) : cnt A N ≤ cnt B N := by
  unfold cnt
  apply sum_le_sum
  intro i hi
  rw [mem_range] at hi
  by_cases hA : i ∈ A
  · simp [hA, h i hi hA]
  · simp [hA]

lemma cnt_lt_le (k N : ℕ) : cnt {n | n < k} N ≤ k := by
  classical
  rw [cnt_eq_card]
  calc ((range N).filter (· ∈ {n | n < k})).card ≤ (range k).card := by
        apply card_le_card
        intro i; simp only [mem_filter, mem_range, Set.mem_ofPred_eq]; tauto
    _ = k := card_range k

/-- Weights `1/m` on `M`. -/
noncomputable def wM (M : Set ℕ) : ℕ → ℝ := M.indicator fun m => (1 : ℝ) / m

/-- Tail `Σ_{m ∈ M, m > P} 1/m`. -/
noncomputable def tailM (M : Set ℕ) (P : ℕ) : ℝ := ∑' i, wM M (i + (P + 1))

lemma wM_nonneg (M : Set ℕ) (m : ℕ) : 0 ≤ wM M m := by
  unfold wM; by_cases h : m ∈ M <;> simp [h]

lemma tailM_nonneg (M : Set ℕ) (P : ℕ) : 0 ≤ tailM M P :=
  tsum_nonneg fun i => wM_nonneg M _

lemma tendsto_tailM {M : Set ℕ} (hs : Summable (wM M)) : Tendsto (tailM M) atTop (𝓝 0) := by
  have := (tendsto_sum_nat_add (wM M)).comp (tendsto_add_atTop_nat 1)
  exact this

lemma sum_Ico_le_tailM {M : Set ℕ} (hs : Summable (wM M)) (P N : ℕ) :
    ∑ m ∈ Ico (P + 1) N, wM M m ≤ tailM M P := by
  rw [sum_Ico_eq_sum_range]
  have e : ∑ i ∈ range (N - (P + 1)), wM M (P + 1 + i) =
      ∑ i ∈ range (N - (P + 1)), wM M (i + (P + 1)) := by
    apply sum_congr rfl; intro i _; rw [add_comm]
  rw [e]
  exact ((summable_nat_add_iff (P + 1)).mpr hs).sum_le_tsum _ (fun i _ => wM_nonneg M _)

/-- The sieve error: `X(M,k)` and the finite sieve set `Y(F,k)` (with `F ⊇ M ∩ [0,P]`)
differ in at most `k · tail_P · N + k` places below `N`. -/
lemma cnt_sieve_diff {M : Set ℕ} {k P : ℕ} {F : Finset ℕ} (hFM : (F : Set ℕ) ⊆ M)
    (hP : ∀ m ∈ M, m ≤ P → m ∈ F) (hpos : ∀ m ∈ M, 0 < m) (hs : Summable (wM M)) (N : ℕ) :
    (cnt (symmDiff (Xsv M k) (Ysv F k)) N : ℝ) ≤ k * tailM M P * N + k := by
  classical
  set E := (Ico (P + 1) N).filter (· ∈ M)
  have hsub : ∀ n < N, n ∈ symmDiff (Xsv M k) (Ysv F k) →
      n ∈ {n | n < k} ∪ {n | ∃ m ∈ E, n ∈ {n | k ≤ n ∧ n % m < k}} := by
    intro n hnN hn
    rcases hn with ⟨hX, hY⟩ | ⟨hY, hX⟩
    · exact absurd (fun m hm => hX.2 m (hFM hm)) hY
    · simp only [Xsv, Set.mem_ofPred_eq, not_and_or, not_le, not_forall, exists_prop] at hX
      rcases hX with h | ⟨m, hm, hlt⟩
      · exact Or.inl h
      · by_cases hkn : n < k
        · exact Or.inl hkn
        · right
          have hmF : m ∉ F := fun h => absurd (hY m h) (by omega)
          have hmP : P < m := by by_contra h; exact hmF (hP m hm (by omega))
          have hmn : m ≤ n := by
            by_contra h
            rw [Nat.mod_eq_of_lt (by omega)] at hlt
            omega
          exact ⟨m, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hm⟩, by omega, hlt⟩
  have h1 := cnt_mono_lt hsub
  have h2 := cnt_union_le {n | n < k} {n | ∃ m ∈ E, n ∈ {n | k ≤ n ∧ n % m < k}} N
  have h3 := cnt_biUnion_le E (fun m => {n | k ≤ n ∧ n % m < k}) N
  have h4 : ∀ m ∈ E, (cnt {n | k ≤ n ∧ n % m < k} N : ℝ) ≤ k * N * wM M m := by
    intro m hm
    simp only [E, mem_filter, mem_Ico] at hm
    have hm0 := hpos m hm.2
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
    calc (cnt {n | k ≤ n ∧ n % m < k} N : ℝ) ≤ ((k * (N / m) : ℕ) : ℝ) := by
          exact_mod_cast cnt_small_res k m N hm0
      _ ≤ k * ((N : ℝ) / m) := by
          push_cast
          exact mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      _ = k * N * wM M m := by
          simp only [wM, Set.indicator_of_mem hm.2]; ring
  have h5 : ∑ m ∈ E, wM M m ≤ tailM M P := by
    calc ∑ m ∈ E, wM M m ≤ ∑ m ∈ Ico (P + 1) N, wM M m := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _; exact wM_nonneg M i
      _ ≤ _ := sum_Ico_le_tailM hs P N
  have h6 : (cnt {n | n < k} N : ℝ) ≤ k := by exact_mod_cast cnt_lt_le k N
  have hkN : (0 : ℝ) ≤ k * N := by positivity
  calc (cnt (symmDiff (Xsv M k) (Ysv F k)) N : ℝ)
      ≤ cnt {n | n < k} N + ∑ m ∈ E, (cnt {n | k ≤ n ∧ n % m < k} N : ℝ) := by
        have := h1.trans (h2.trans (Nat.add_le_add_left h3 _))
        exact_mod_cast this
    _ ≤ k + ∑ m ∈ E, (k * N * wM M m) := add_le_add h6 (sum_le_sum h4)
    _ = k + k * N * ∑ m ∈ E, wM M m := by rw [mul_sum]
    _ ≤ k + k * N * tailM M P := by nlinarith
    _ = k * tailM M P * N + k := by ring

/-- **Sieve density.** -/
theorem sieve_density (M : Set ℕ) (k : ℕ) (hcop : M.Pairwise Nat.Coprime)
    (hpos : ∀ m ∈ M, 0 < m) (hk : ∀ m ∈ M, k ≤ m) (hs : Summable (wM M)) :
    ∃ d, HasDens (Xsv M k) d ∧ ∀ (P : ℕ) (F : Finset ℕ), (F : Set ℕ) ⊆ M →
      (∀ m ∈ M, m ≤ P → m ∈ F) → |d - ∏ m ∈ F, (1 - (k : ℝ) / m)| ≤ k * tailM M P := by
  classical
  have hY : ∀ F : Finset ℕ, (F : Set ℕ) ⊆ M →
      HasDens (Ysv F k) (∏ m ∈ F, (1 - (k : ℝ) / m)) := fun F hF =>
    hasDens_Ysv F k (hcop.mono hF) (fun m hm => hpos m (hF hm)) (fun m hm => hk m (hF hm))
  set FP : ℕ → Finset ℕ := fun P => (range (P + 1)).filter (· ∈ M)
  have hFP : ∀ P, (FP P : Set ℕ) ⊆ M := fun P m hm => (mem_filter.mp hm).2
  have hFP' : ∀ P, ∀ m ∈ M, m ≤ P → m ∈ FP P := fun P m hm hmP =>
    mem_filter.mpr ⟨mem_range.mpr (by omega), hm⟩
  obtain ⟨d, hd⟩ : ∃ d, HasDens (Xsv M k) d := by
    apply hasDens_of_closure
    intro ε hε
    have ht := tendsto_tailM hs
    have hev : ∀ᶠ P in atTop, (k : ℝ) * tailM M P < ε := by
      have := (ht.const_mul (k : ℝ))
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds hε)
    obtain ⟨P, hP⟩ := hev.exists
    refine ⟨Ysv (FP P) k, _, hY _ (hFP P), ?_⟩
    apply udensLE_of_bound (K := k)
    intro N
    have := cnt_sieve_diff (k := k) (hFP P) (hFP' P) hpos hs N
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith
  refine ⟨d, hd, fun P F hF hPF => ?_⟩
  apply dens_close hd (hY F hF)
  apply udensLE_of_bound (K := k)
  exact cnt_sieve_diff hF hPF hpos hs

end GameD
