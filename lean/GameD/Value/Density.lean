/-
Game D — general tools for natural densities: periodic sets, sets that differ by
little, disjoint unions, dilations, monotonicity, upper density, and the
"closure" lemma of the paper (Lemma 14 (lem:closure)).
Authorship: Claude (Anthropic).
-/
import GameD.Main

namespace GameD

open Finset Filter Topology

/-- `X` has upper density at most `e` (in the counting convention of `cnt`). -/
def UDensLE (X : Set ℕ) (e : ℝ) : Prop :=
  ∀ δ > (0 : ℝ), ∀ᶠ N in atTop, (cnt X N : ℝ) ≤ (e + δ) * N

lemma udensLE_of_bound {X : Set ℕ} {e K : ℝ} (h : ∀ N, (cnt X N : ℝ) ≤ e * N + K) :
    UDensLE X e := by
  intro δ hδ
  obtain ⟨N0, hN0⟩ := exists_nat_gt (|K| / δ)
  filter_upwards [eventually_ge_atTop N0] with N hN
  have hNR : (N0 : ℝ) ≤ N := by exact_mod_cast hN
  have : |K| ≤ δ * N := by
    rw [div_lt_iff₀ hδ] at hN0; nlinarith
  have := le_abs_self K
  have := h N
  nlinarith

lemma cnt_symmDiff_le_of_agree {A B D : Set ℕ} (h : ∀ n, n ∉ D → (n ∈ A ↔ n ∈ B))
    (N : ℕ) : cnt (symmDiff A B) N ≤ cnt D N := by
  apply cnt_mono
  intro n hn
  by_contra hD
  have := h n hD
  rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 (this.mp h1)
  · exact h2 (this.mpr h1)

lemma agree_of_symmDiff (A B : Set ℕ) : ∀ n, n ∉ symmDiff A B → (n ∈ A ↔ n ∈ B) := by
  intro n hn
  simp only [Set.mem_symmDiff, not_or, not_and, not_not] at hn
  exact ⟨hn.1, hn.2⟩

/-- `|cnt A N - cnt B N| ≤ cnt (A ∆ B) N`. -/
lemma abs_cnt_sub_le (A B : Set ℕ) (N : ℕ) :
    |(cnt A N : ℝ) - cnt B N| ≤ cnt (symmDiff A B) N := by
  have h1 : cnt A N ≤ cnt B N + cnt (symmDiff A B) N :=
    cnt_le_add_of_agree (agree_of_symmDiff A B) N
  have h2 : cnt B N ≤ cnt A N + cnt (symmDiff A B) N :=
    cnt_le_add_of_agree (fun n hn => (agree_of_symmDiff A B n hn).symm) N
  rw [abs_le]
  constructor
  · have : (cnt B N : ℝ) ≤ cnt A N + cnt (symmDiff A B) N := by exact_mod_cast h2
    linarith
  · have : (cnt A N : ℝ) ≤ cnt B N + cnt (symmDiff A B) N := by exact_mod_cast h1
    linarith

lemma tendsto_cnt_div_sub {A B : Set ℕ} {a b : ℝ} (hA : HasDens A a) (hB : HasDens B b) :
    Tendsto (fun N : ℕ => |(cnt A N : ℝ) / N - cnt B N / N|) atTop (𝓝 |a - b|) :=
  ((hA.sub hB).abs)

/-- If `A` and `B` have densities `a`, `b` and `A ∆ B` has upper density `≤ e`, then
`|a - b| ≤ e`. -/
theorem dens_close {A B : Set ℕ} {a b e : ℝ} (hA : HasDens A a) (hB : HasDens B b)
    (hD : UDensLE (symmDiff A B) e) : |a - b| ≤ e := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  have hlim := tendsto_cnt_div_sub hA hB
  apply le_of_tendsto hlim
  filter_upwards [hD δ hδ, eventually_gt_atTop 0] with N hN hN0
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
  rw [← sub_div, abs_div, abs_of_pos hNR, div_le_iff₀ hNR]
  exact (abs_cnt_sub_le A B N).trans (by linarith)

lemma udensLE_mono {X Y : Set ℕ} {e : ℝ} (h : X ⊆ Y) (hY : UDensLE Y e) : UDensLE X e := by
  intro δ hδ
  filter_upwards [hY δ hδ] with N hN
  exact le_trans (by exact_mod_cast cnt_mono h N) hN

lemma udensLE_union {X Y : Set ℕ} {e f : ℝ} (hX : UDensLE X e) (hY : UDensLE Y f) :
    UDensLE (X ∪ Y) (e + f) := by
  intro δ hδ
  filter_upwards [hX (δ / 2) (by positivity), hY (δ / 2) (by positivity)] with N h1 h2
  have := cnt_union_le X Y N
  have : (cnt (X ∪ Y) N : ℝ) ≤ cnt X N + cnt Y N := by exact_mod_cast this
  nlinarith

/-- **Lemma 14 (lem:closure) (closure).** If for every `ε > 0` some set with a natural density
differs from `A` on a set of upper density `≤ ε`, then `A` has a natural density. -/
theorem hasDens_of_closure {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (A' : Set ℕ) (d' : ℝ), HasDens A' d' ∧ UDensLE (symmDiff A A') ε) :
    ∃ d, HasDens A d := by
  set u : ℕ → ℝ := fun N => (cnt A N : ℝ) / N with hu
  have key : ∀ ε > (0 : ℝ), ∃ c : ℝ, ∀ᶠ N in atTop, |u N - c| < ε := by
    intro ε hε
    obtain ⟨A', d', hA', hD⟩ := h (ε / 3) (by positivity)
    refine ⟨d', ?_⟩
    have h1 : ∀ᶠ N in atTop, |(cnt A' N : ℝ) / N - d'| < ε / 3 := by
      have := (Metric.tendsto_atTop.mp hA') (ε / 3) (by positivity)
      obtain ⟨N0, hN0⟩ := this
      filter_upwards [eventually_ge_atTop N0] with N hN
      exact hN0 N hN
    filter_upwards [h1, hD (ε / 3) (by positivity), eventually_gt_atTop 0] with N h1 h2 hN0
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN0
    have h3 := abs_cnt_sub_le A A' N
    have h4 : |(cnt A N : ℝ) / N - cnt A' N / N| ≤ 2 * ε / 3 := by
      rw [← sub_div, abs_div, abs_of_pos hNR, div_le_iff₀ hNR]
      linarith
    calc |u N - d'| = |((cnt A N : ℝ) / N - cnt A' N / N) + ((cnt A' N : ℝ) / N - d')| := by
          simp only [hu]; ring_nf
      _ ≤ |(cnt A N : ℝ) / N - cnt A' N / N| + |(cnt A' N : ℝ) / N - d'| := abs_add_le _ _
      _ < ε := by linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨c, hc⟩ := key (ε / 2) (by positivity)
    obtain ⟨N0, hN0⟩ := eventually_atTop.mp hc
    refine ⟨N0, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN0 n hn
    have h2 := hN0 N0 le_rfl
    calc |u n - u N0| = |(u n - c) - (u N0 - c)| := by ring_nf
      _ ≤ |u n - c| + |u N0 - c| := abs_sub _ _
      _ < ε := by linarith
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨d, hd⟩

/-- A periodic set has density `cnt B p / p`. -/
theorem hasDens_periodic {B : Set ℕ} {p : ℕ} (hp : 0 < p) (hB : IsPeriod B p) :
    HasDens B ((cnt B p : ℝ) / p) := by
  rw [HasDens, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N0, hN0⟩ := exists_nat_gt ((p : ℝ) / ε)
  refine ⟨N0 + 1, fun N hN => ?_⟩
  have hNR : (0 : ℝ) < N := by
    have : (1 : ℕ) ≤ N := by omega
    exact_mod_cast this
  have hb := periodic_bound hp hB N
  rw [Real.dist_eq]
  have : (cnt B N : ℝ) / N - (cnt B p : ℝ) / p =
      ((cnt B N : ℝ) - N * ((cnt B p : ℝ) / p)) / N := by field_simp
  rw [this, abs_div, abs_of_pos hNR, div_lt_iff₀ hNR]
  have : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ hε] at hN0
  nlinarith

/-- Sets whose counting functions differ by a bounded amount have the same density. -/
theorem hasDens_of_cnt_close {A B : Set ℕ} {d K : ℝ} (hB : HasDens B d)
    (h : ∀ N, |(cnt A N : ℝ) - cnt B N| ≤ K) : HasDens A d := by
  have hK : Tendsto (fun N : ℕ => K / (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat K
  have : Tendsto (fun N : ℕ => (cnt A N : ℝ) / N - cnt B N / N) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    apply squeeze_zero (fun _ => abs_nonneg _) _ ((tendsto_const_div_atTop_nhds_zero_nat |K|))
    intro N
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp
    · have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      rw [← sub_div, abs_div, abs_of_pos hNR]
      exact div_le_div_of_nonneg_right ((h N).trans (le_abs_self K)) hNR.le
  have := this.add hB
  unfold HasDens
  simpa using this

/-- Density of a set that agrees with `B` outside a finite set `[0, K)`. -/
theorem hasDens_of_agree_ge {A B : Set ℕ} {d : ℝ} (K : ℕ) (hB : HasDens B d)
    (h : ∀ n, K ≤ n → (n ∈ A ↔ n ∈ B)) : HasDens A d := by
  apply hasDens_of_cnt_close hB (K := K)
  intro N
  have h1 := abs_cnt_sub_le A B N
  have h2 : cnt (symmDiff A B) N ≤ cnt {n | n < K} N := by
    apply cnt_mono
    intro n hn
    by_contra hK
    simp only [Set.mem_ofPred_eq, not_lt] at hK
    have := h n hK
    rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 (this.mp h1)
    · exact h2 (this.mpr h1)
  have h3 : cnt {n | n < K} N ≤ K := by
    have : cnt {n | n < K} N ≤ cnt {n | n < K} K + cnt {n | n < K} N - cnt {n | n < K} K := by
      omega
    unfold cnt
    calc ∑ i ∈ range N, ({n | n < K} : Set ℕ).indicator (fun _ => 1) i
        ≤ ∑ i ∈ range N, if i < K then 1 else 0 := by
          apply sum_le_sum; intro i _
          by_cases hi : i < K <;> simp [hi]
      _ = ((range N).filter (· < K)).card := by rw [card_filter]
      _ ≤ (range K).card := by
          apply card_le_card
          intro i; simp only [mem_filter, mem_range]; tauto
      _ = K := card_range K
  calc |(cnt A N : ℝ) - cnt B N| ≤ cnt (symmDiff A B) N := h1
    _ ≤ K := by exact_mod_cast h2.trans h3

/-- Density of a disjoint union. -/
theorem hasDens_union {A B : Set ℕ} {a b : ℝ} (hA : HasDens A a) (hB : HasDens B b)
    (hd : Disjoint A B) : HasDens (A ∪ B) (a + b) := by
  have hc : ∀ N, cnt (A ∪ B) N = cnt A N + cnt B N := by
    intro N
    unfold cnt
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
    · exact absurd (Set.disjoint_left.mp hd hA) (not_not.mpr hB)
    all_goals simp [hA, hB]
  unfold HasDens
  have := hA.add hB
  refine this.congr fun N => ?_
  rw [hc N]; push_cast; ring

/-- Monotonicity of densities. -/
theorem dens_le_of_subset {A B : Set ℕ} {a b : ℝ} (hA : HasDens A a) (hB : HasDens B b)
    (h : A ⊆ B) : a ≤ b := by
  apply le_of_tendsto_of_tendsto hA hB
  filter_upwards with N
  exact div_le_div_of_nonneg_right (by exact_mod_cast cnt_mono h N) (by positivity)

theorem dens_nonneg {A : Set ℕ} {a : ℝ} (hA : HasDens A a) : 0 ≤ a :=
  ge_of_tendsto hA (Eventually.of_forall fun N => by positivity)

/-- Uniqueness of densities. -/
theorem HasDens.unique {A : Set ℕ} {a b : ℝ} (ha : HasDens A a) (hb : HasDens A b) : a = b :=
  tendsto_nhds_unique ha hb

/-- Dilation: if `X` has density `d`, then `{n : k ∣ n, n / k ∈ X}` has density `d / k`. -/
theorem hasDens_dilate {X : Set ℕ} {d : ℝ} {k : ℕ} (hk : 0 < k) (hX : HasDens X d) :
    HasDens {n | n % k = 0 ∧ n / k ∈ X} (d / k) := by
  set Y := {n | n % k = 0 ∧ n / k ∈ X}
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  -- cnt Y (k * M) = cnt X M
  have hYk : ∀ M, cnt Y (k * M) = cnt X M := by
    intro M
    induction M with
    | zero => simp [cnt]
    | succ M ih =>
      rw [show k * (M + 1) = k * M + k by ring, cnt_add, ih, cnt_add]
      congr 1
      simp only [range_one, sum_singleton, add_zero]
      rw [← Finset.add_sum_erase _ _ (mem_range.mpr hk)]
      have hz : ∑ x ∈ (range k).erase 0, Y.indicator (fun _ => 1) (k * M + x) = 0 := by
        apply sum_eq_zero
        intro x hx
        simp only [mem_erase, mem_range] at hx
        apply Set.indicator_of_notMem
        rintro ⟨h, _⟩
        have : (k * M + x) % k = x := by
          rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hx.2
        omega
      rw [hz, add_zero, add_zero]
      by_cases hM : M ∈ X
      · have : k * M ∈ Y := ⟨by simp, by rw [Nat.mul_div_cancel_left _ hk]; exact hM⟩
        simp [hM, this]
      · have : k * M ∉ Y := fun h => hM (by have := h.2; rwa [Nat.mul_div_cancel_left _ hk] at this)
        simp [hM, this]
  -- sandwich
  have hlo : ∀ N, cnt X (N / k) ≤ cnt Y N := by
    intro N
    rw [← hYk]
    exact cnt_mono_right _ (Nat.mul_div_le N k)
  have hhi : ∀ N, cnt Y N ≤ cnt X (N / k + 1) := by
    intro N
    rw [← hYk]
    apply cnt_mono_right
    have := Nat.lt_mul_div_succ N hk
    omega
  have hdiv : Tendsto (fun N : ℕ => N / k) atTop atTop := Nat.tendsto_div_const_atTop hk.ne'
  have hratio : Tendsto (fun N : ℕ => ((N / k : ℕ) : ℝ) / N) atTop (𝓝 (1 / k)) := by
    have h1 : ∀ N : ℕ, 0 < N → |((N / k : ℕ) : ℝ) / N - 1 / k| ≤ 1 / N := by
      intro N hN
      have hNR : (0 : ℝ) < N := by exact_mod_cast hN
      have a1 : ((N / k : ℕ) : ℝ) * k ≤ N := by exact_mod_cast Nat.div_mul_le_self N k
      have a2 : (N : ℝ) < ((N / k : ℕ) : ℝ) * k + k := by exact_mod_cast Nat.lt_div_mul_add hk
      rw [abs_le]
      constructor
      · rw [div_sub_div _ _ hNR.ne' hkR.ne', le_div_iff₀ (by positivity)]
        have : -(1 / (N : ℝ)) * (N * k) = -k := by field_simp
        rw [this]
        nlinarith
      · rw [div_sub_div _ _ hNR.ne' hkR.ne', div_le_div_iff₀ (by positivity) hNR]
        nlinarith
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / ε)
    refine ⟨N0 + 1, fun N hN => ?_⟩
    have hN' : 0 < N := by omega
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN'
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (h1 N hN') ?_
    rw [div_lt_iff₀ hNR]
    have : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
    rw [div_lt_iff₀ hε] at hN0
    nlinarith
  have hlow : Tendsto (fun N : ℕ => (cnt X (N / k) : ℝ) / N) atTop (𝓝 (d / k)) := by
    have := (hX.comp hdiv).mul hratio
    rw [show d / k = d * (1 / k) by ring]
    refine this.congr fun N => ?_
    simp only [Function.comp]
    rcases Nat.eq_zero_or_pos (N / k) with h0 | h0
    · rw [h0]; simp [cnt]
    · have : ((N / k : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
      field_simp
  have hup : Tendsto (fun N : ℕ => (cnt X (N / k) : ℝ) / N + 1 / N) atTop (𝓝 (d / k)) := by
    simpa using hlow.add (tendsto_const_div_atTop_nhds_zero_nat 1)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
  · intro N
    exact div_le_div_of_nonneg_right (by exact_mod_cast hlo N) (by positivity)
  · intro N
    have h1 : cnt X (N / k + 1) ≤ cnt X (N / k) + 1 := by
      rw [cnt_add]; have := ind_le_one X (N / k + 0); simp only [range_one, sum_singleton]; omega
    have : (cnt Y N : ℝ) ≤ cnt X (N / k) + 1 := by exact_mod_cast (hhi N).trans h1
    show (cnt Y N : ℝ) / N ≤ (cnt X (N / k) : ℝ) / N + 1 / N
    rw [← add_div]
    exact div_le_div_of_nonneg_right this (by positivity)

end GameD
