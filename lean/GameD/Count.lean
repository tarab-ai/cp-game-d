/-
Game D — counting functions and the "approximation by periodic sets" criterion for
the existence of a natural density.

This is the analytic frame of 178-hole-cut-general-theorem.md:23–31 ("Proof of the
theorem": limsup − liminf ≤ δ_C for every C), abstracted: a set that, for every ε,
agrees with a periodic set outside an exceptional set of upper density ≤ ε has a
natural density.
Authorship: Claude (Anthropic).
-/
import GameD.Reduction
import Mathlib.Data.Nat.Factorial.Basic

namespace GameD

open Finset Filter Topology

/-- `cnt A N = #{i < N : i ∈ A}`. -/
noncomputable def cnt (A : Set ℕ) (N : ℕ) : ℕ := ∑ i ∈ range N, A.indicator (fun _ => 1) i

/-- Natural density: `cnt A N / N → d`. -/
def HasDens (A : Set ℕ) (d : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (cnt A N : ℝ) / N) atTop (𝓝 d)

/-- `p` is a period of `B`. -/
def IsPeriod (B : Set ℕ) (p : ℕ) : Prop := ∀ n, n + p ∈ B ↔ n ∈ B

lemma ind_le_one (A : Set ℕ) (i : ℕ) : A.indicator (fun _ => (1 : ℕ)) i ≤ 1 := by
  by_cases h : i ∈ A <;> simp [h]

lemma cnt_le (A : Set ℕ) (N : ℕ) : cnt A N ≤ N := by
  unfold cnt
  calc _ ≤ ∑ _i ∈ range N, 1 := sum_le_sum fun i _ => ind_le_one A i
    _ = N := by simp

lemma cnt_mono {A B : Set ℕ} (h : A ⊆ B) (N : ℕ) : cnt A N ≤ cnt B N := by
  unfold cnt
  apply sum_le_sum
  intro i _
  by_cases hA : i ∈ A
  · simp [hA, h hA]
  · simp [hA]

lemma cnt_add (A : Set ℕ) (N k : ℕ) :
    cnt A (N + k) = cnt A N + ∑ x ∈ range k, A.indicator (fun _ => 1) (N + x) := by
  unfold cnt
  rw [sum_range_add]

lemma cnt_mono_right (A : Set ℕ) {N M : ℕ} (h : N ≤ M) : cnt A N ≤ cnt A M := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [cnt_add]
  omega

lemma cnt_union_le (A B : Set ℕ) (N : ℕ) : cnt (A ∪ B) N ≤ cnt A N + cnt B N := by
  unfold cnt
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [hA, hB]

/-- Finite unions. -/
lemma cnt_biUnion_le {ι : Type*} (s : Finset ι) (F : ι → Set ℕ) (N : ℕ) :
    cnt {j | ∃ k ∈ s, j ∈ F k} N ≤ ∑ k ∈ s, cnt (F k) N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cnt]
  | insert a s ha ih =>
    rw [sum_insert ha]
    calc cnt {j | ∃ k ∈ insert a s, j ∈ F k} N
        ≤ cnt (F a ∪ {j | ∃ k ∈ s, j ∈ F k}) N := by
          apply cnt_mono
          rintro j ⟨k, hk, hj⟩
          rcases Finset.mem_insert.mp hk with rfl | hk
          · exact Or.inl hj
          · exact Or.inr ⟨k, hk, hj⟩
      _ ≤ _ := (cnt_union_le _ _ _).trans (by omega)

/-- If `A` and `B` agree outside `D`, then `cnt A ≤ cnt B + cnt D`. -/
lemma cnt_le_add_of_agree {A B D : Set ℕ} (h : ∀ n, n ∉ D → (n ∈ A ↔ n ∈ B)) (N : ℕ) :
    cnt A N ≤ cnt B N + cnt D N := by
  unfold cnt
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hD : i ∈ D
  · have := ind_le_one A i
    simp [hD]
    omega
  · have := h i hD
    by_cases hA : i ∈ A
    · simp [hA, this.mp hA, hD]
    · simp [hA, (not_congr this).mp hA, hD]

/-- Shift: `{j | k ≤ j ∧ j - k ∈ X}` has at most as many elements below `N` as `X`. -/
lemma cnt_shift_le (X : Set ℕ) (k N : ℕ) : cnt {j | k ≤ j ∧ j - k ∈ X} N ≤ cnt X N := by
  have h1 : cnt {j | k ≤ j ∧ j - k ∈ X} (k + N) = cnt X N := by
    rw [cnt_add]
    have h0 : cnt {j | k ≤ j ∧ j - k ∈ X} k = 0 := by
      unfold cnt
      apply sum_eq_zero
      intro i hi
      have : ¬ (k ≤ i) := by simp at hi; omega
      simp [this]
    rw [h0, zero_add]
    unfold cnt
    apply sum_congr rfl
    intro x _
    by_cases hx : x ∈ X <;> simp [hx]
  calc _ ≤ cnt {j | k ≤ j ∧ j - k ∈ X} (k + N) := cnt_mono_right _ (by omega)
    _ = _ := h1

lemma cnt_eq_card (A : Set ℕ) (N : ℕ) [DecidablePred (· ∈ A)] :
    cnt A N = ((range N).filter (· ∈ A)).card := by
  unfold cnt
  rw [card_filter]
  apply sum_congr rfl
  intro i _
  by_cases h : i ∈ A <;> simp [h]

/-- Injective, non-increasing maps do not increase counts. -/
lemma cnt_le_of_injOn {A X : Set ℕ} (f : ℕ → ℕ) (hf : ∀ n ∈ A, f n ∈ X ∧ f n ≤ n)
    (hinj : Set.InjOn f A) (N : ℕ) : cnt A N ≤ cnt X N := by
  classical
  rw [cnt_eq_card, cnt_eq_card]
  apply Finset.card_le_card_of_injOn f
  · intro n hn
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at hn ⊢
    exact ⟨lt_of_le_of_lt (hf n hn.2).2 hn.1, (hf n hn.2).1⟩
  · intro a ha b hb hab
    simp only [coe_filter, Set.mem_ofPred_eq, mem_range] at ha hb
    exact hinj ha.2 hb.2 hab

/-! ### Periodic sets -/

lemma cnt_period_add {B : Set ℕ} {p : ℕ} (hB : IsPeriod B p) (n : ℕ) :
    cnt B (p + n) = cnt B p + cnt B n := by
  rw [cnt_add]
  congr 1
  unfold cnt
  apply sum_congr rfl
  intro x _
  have := hB x
  rw [add_comm p x]
  by_cases hx : x ∈ B
  · simp [hx, this.mpr hx]
  · simp [hx, (not_congr this).mpr hx]

lemma cnt_period_mul_add {B : Set ℕ} {p : ℕ} (hB : IsPeriod B p) (q r : ℕ) :
    cnt B (q * p + r) = q * cnt B p + cnt B r := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show (q + 1) * p + r = p + (q * p + r) by ring, cnt_period_add hB, ih]
    ring

/-- A periodic set is within `p` of the linear function `N · cnt B p / p`. -/
lemma periodic_bound {B : Set ℕ} {p : ℕ} (hp : 0 < p) (hB : IsPeriod B p) (N : ℕ) :
    |(cnt B N : ℝ) - N * ((cnt B p : ℝ) / p)| ≤ p := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hN : N = N / p * p + N % p := by rw [Nat.div_add_mod']
  have hc := cnt_period_mul_add hB (N / p) (N % p)
  rw [← hN] at hc
  have hr : cnt B (N % p) ≤ N % p := cnt_le B _
  have hrp : N % p < p := Nat.mod_lt _ hp
  have hcp : cnt B p ≤ p := cnt_le B p
  set q := N / p
  set r := N % p
  have hNR : (N : ℝ) = q * p + r := by exact_mod_cast hN
  have hcR : (cnt B N : ℝ) = q * cnt B p + cnt B r := by exact_mod_cast hc
  have hrR : (cnt B r : ℝ) ≤ r := by exact_mod_cast hr
  have hrpR : (r : ℝ) < p := by exact_mod_cast hrp
  have hcpR : (cnt B p : ℝ) ≤ p := by exact_mod_cast hcp
  have hcp0 : (0 : ℝ) ≤ cnt B p := by positivity
  have hr0 : (0 : ℝ) ≤ cnt B r := by positivity
  have hr0' : (0 : ℝ) ≤ r := by positivity
  rw [hNR, hcR, abs_le]
  have e : ((q : ℝ) * p + r) * ((cnt B p : ℝ) / p) = q * cnt B p + r * (cnt B p / p) := by
    field_simp
  rw [e]
  have h1 : (r : ℝ) * (cnt B p / p) ≤ r := by
    calc (r : ℝ) * (cnt B p / p) ≤ r * 1 := by
          apply mul_le_mul_of_nonneg_left _ hr0'
          rw [div_le_one hpR]; exact hcpR
      _ = r := by ring
  have h2 : 0 ≤ (r : ℝ) * (cnt B p / p) := by positivity
  constructor <;> linarith

/-- **Approximation criterion.** If for every `ε > 0` the set `A` agrees with some
periodic set outside an exceptional set `D` with `cnt D N ≤ ε N + K`, then `A` has a
natural density. -/
theorem hasDens_of_approx {A : Set ℕ}
    (h : ∀ ε > (0 : ℝ), ∃ (B D : Set ℕ) (p : ℕ) (K : ℝ), 0 < p ∧ IsPeriod B p ∧
      (∀ n, n ∉ D → (n ∈ A ↔ n ∈ B)) ∧ ∀ N, (cnt D N : ℝ) ≤ ε * N + K) :
    ∃ d, HasDens A d := by
  set u : ℕ → ℝ := fun N => (cnt A N : ℝ) / N with hu
  -- for every ε, u is eventually within ε of some constant
  have key : ∀ ε > (0 : ℝ), ∃ c : ℝ, ∃ N0 : ℕ, ∀ N ≥ N0, |u N - c| < ε := by
    intro ε hε
    obtain ⟨B, D, p, K, hp, hB, hagree, hD⟩ := h (ε / 2) (by positivity)
    refine ⟨(cnt B p : ℝ) / p, ?_⟩
    obtain ⟨N0, hN0⟩ := exists_nat_gt (2 * (|K| + p) / ε)
    refine ⟨N0 + 1, fun N hN => ?_⟩
    have hNpos : (0 : ℝ) < N := by
      have : (1 : ℕ) ≤ N := by omega
      exact_mod_cast this
    have hb := periodic_bound hp hB N
    have h1 : (cnt A N : ℝ) ≤ cnt B N + cnt D N := by
      exact_mod_cast cnt_le_add_of_agree hagree N
    have h2 : (cnt B N : ℝ) ≤ cnt A N + cnt D N := by
      exact_mod_cast cnt_le_add_of_agree (fun n hn => (hagree n hn).symm) N
    have hDN := hD N
    have habs : |(cnt A N : ℝ) - N * ((cnt B p : ℝ) / p)| ≤ ε / 2 * N + |K| + p := by
      rw [abs_le] at hb ⊢
      have := le_abs_self K
      constructor <;> nlinarith
    have hNbig : 2 * (|K| + p) / ε < N := by
      have : (N0 : ℝ) + 1 ≤ N := by exact_mod_cast hN
      linarith
    have hKN : (|K| + p) < ε / 2 * N := by
      rw [div_lt_iff₀ hε] at hNbig
      linarith
    have : u N - (cnt B p : ℝ) / p = ((cnt A N : ℝ) - N * ((cnt B p : ℝ) / p)) / N := by
      simp only [hu]
      field_simp
    rw [this, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
    linarith
  have hcauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨c, N0, hN0⟩ := key (ε / 2) (by positivity)
    refine ⟨N0, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have h1 := hN0 n hn
    have h2 := hN0 N0 le_rfl
    calc |u n - u N0| = |(u n - c) - (u N0 - c)| := by ring_nf
      _ ≤ |u n - c| + |u N0 - c| := abs_sub _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := by ring
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete hcauchy
  exact ⟨d, hd⟩

end GameD
