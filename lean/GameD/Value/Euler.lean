/-
Game D — the densities of the position set of game J and of the odd squarefree
numbers: d(S_J) = 8/π² and d(odd squarefree) = 4/π² (paper, Section 7).

Route: S_J is the sieve set X(M, 1) with M = {p² : p odd prime} (Sieve.lean), so its
density is the limit of ∏_{p odd, p < n} (1 - 1/p²). Euler's product for ζ(2)
(Mathlib: `riemannZeta_eulerProduct`, `riemannZeta_two`) gives
∏_{p < n} (1 - 1/p²) → 6/π², and removing the factor 1 - 1/4 for p = 2 gives 8/π².
Authorship: Claude (Anthropic).
-/
import GameD.Value.Sieve
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.PSeries

namespace GameD

open Finset Filter Topology Nat

/-- **Euler product** for `1/ζ(2)`: `∏_{p < n} (1 - 1/p²) → 6/π²`. -/
theorem euler_prod_two :
    Tendsto (fun n : ℕ => ∏ p ∈ primesBelow n, (1 - 1 / (p : ℝ) ^ 2)) atTop
      (𝓝 (6 / Real.pi ^ 2)) := by
  have h := riemannZeta_eulerProduct (s := 2) (by norm_num)
  rw [riemannZeta_two] at h
  have hpi : (Real.pi : ℂ) ^ 2 / 6 ≠ 0 := by
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp [this]
  have h2 := h.inv₀ hpi
  have h3 := (Complex.continuous_re.tendsto _).comp h2
  have e : ∀ p : ℕ, (1 - (p : ℂ) ^ (-2 : ℂ)) = ((1 - 1 / (p : ℝ) ^ 2 : ℝ) : ℂ) := by
    intro p
    rw [Complex.cpow_neg, Complex.cpow_ofNat]
    push_cast; ring
  convert h3 using 1
  · ext n
    simp only [Function.comp, ← prod_inv_distrib, inv_inv, e]
    rw [← Complex.ofReal_prod, Complex.ofReal_re]
  · congr 1
    rw [inv_div]
    have : ((6 : ℂ) / (Real.pi : ℂ) ^ 2) = ((6 / Real.pi ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.ofReal_re]

/-- Squares of odd primes. -/
def OddPSq : Set ℕ := {m | ∃ p, p.Prime ∧ p ≠ 2 ∧ m = p ^ 2}

lemma oddPSq_pos : ∀ m ∈ OddPSq, 0 < m := by
  rintro m ⟨p, hp, -, rfl⟩; exact pow_pos hp.pos 2

lemma oddPSq_ge_nine : ∀ m ∈ OddPSq, 9 ≤ m := by
  rintro m ⟨p, hp, h2, rfl⟩
  have : 3 ≤ p := by
    have := hp.two_le
    rcases hp.eq_two_or_odd' with h | h
    · exact absurd h h2
    · obtain ⟨c, hc⟩ := h; omega
  nlinarith

lemma oddPSq_coprime : OddPSq.Pairwise Nat.Coprime := by
  rintro _ ⟨p, hp, -, rfl⟩ _ ⟨q, hq, -, rfl⟩ hne
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hp hq]
  rintro rfl; exact hne rfl

/-- `Σ_{m ∈ M} 1/m < ∞` whenever `M` consists of squares. -/
lemma summable_wM_of_squares {M : Set ℕ} (hM : ∀ m ∈ M, ∃ p, m = p ^ 2) :
    Summable (wM M) := by
  have hinj : Function.Injective (fun n : ℕ => n ^ 2) := Nat.pow_left_injective (by norm_num)
  rw [← hinj.summable_iff]
  · apply Summable.of_nonneg_of_le (fun n => wM_nonneg M _)
      (f := fun n : ℕ => 1 / (n : ℝ) ^ 2)
    · intro n
      simp only [Function.comp, wM]
      by_cases h : n ^ 2 ∈ M
      · simp [h]
      · simp only [h, not_false_eq_true, Set.indicator_of_notMem]; positivity
    · exact Real.summable_one_div_nat_pow.mpr (by norm_num)
  · intro m hm
    simp only [wM]
    apply Set.indicator_of_notMem
    intro h
    obtain ⟨p, rfl⟩ := hM m h
    exact hm ⟨p, rfl⟩

lemma summable_wM_insert {M : Set ℕ} (a : ℕ) (hs : Summable (wM M)) :
    Summable (wM (insert a M)) := by
  apply Summable.of_nonneg_of_le (fun n => wM_nonneg _ _)
    (f := fun n => wM M n + if n = a then 1 else 0)
  · intro n
    simp only [wM, Set.indicator]
    by_cases ha : n = a
    · subst ha
      by_cases h : n ∈ M
      · simp only [Set.mem_insert_iff, true_or, if_true, h]
        have : (1 : ℝ) / n ≤ 1 := by
          rcases Nat.eq_zero_or_pos n with h0 | h0
          · simp [h0]
          · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast h0
        linarith
      · simp only [Set.mem_insert_iff, true_or, if_true, h, if_false, zero_add]
        rcases Nat.eq_zero_or_pos n with h0 | h0
        · simp [h0]
        · rw [div_le_one (by exact_mod_cast h0)]; exact_mod_cast h0
    · have : n ∈ insert a M ↔ n ∈ M := by simp [Set.mem_insert_iff, ha]
      simp only [ha, if_false, add_zero]
      by_cases h : n ∈ M
      · rw [if_pos (this.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (this.mp h')), if_neg h]
  · exact hs.add (summable_of_ne_finset_zero (s := {a}) (by intro n hn; simp at hn; simp [hn]))

lemma summable_wM_oddPSq : Summable (wM OddPSq) :=
  summable_wM_of_squares fun m ⟨p, _, _, h⟩ => ⟨p, h⟩

/-- `HasOddSq n` iff some odd prime square divides `n`. -/
lemma hasOddSq_iff_prime {n : ℕ} : HasOddSq n ↔ ∃ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n := by
  constructor
  · rintro ⟨q, hq, hq3, hd⟩
    have hq1 : q ≠ 1 := by omega
    refine ⟨q.minFac, Nat.minFac_prime hq1, ?_, ?_⟩
    · intro h2
      have : 2 ∣ q := h2 ▸ Nat.minFac_dvd q
      exact (Nat.not_even_iff_odd.mpr hq) (even_iff_two_dvd.mpr this)
    · exact dvd_trans (pow_dvd_pow_of_dvd (Nat.minFac_dvd q) 2) hd
  · rintro ⟨p, hp, h2, hd⟩
    refine ⟨p, hp.eq_two_or_odd'.resolve_left h2, ?_, hd⟩
    have := hp.two_le
    rcases hp.eq_two_or_odd' with h | ⟨c, hc⟩
    · exact absurd h h2
    · omega

/-- The position set of game J is the sieve set `X(OddPSq, 1)`. -/
lemma S_eq_Xsv : S = Xsv OddPSq 1 := by
  ext n
  simp only [S, Xsv, Set.mem_ofPred_eq, hasOddSq_iff_prime, not_exists, not_and]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    rintro m ⟨p, hp, h2, rfl⟩
    have := h p hp h2
    rw [Nat.dvd_iff_mod_eq_zero] at this
    exact Nat.pos_of_ne_zero this
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun p hp h2 hd => ?_⟩
    have := h (p ^ 2) ⟨p, hp, h2, rfl⟩
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    rw [hd] at this
    exact absurd this (by norm_num)

/-- Odd members of `S` = odd squarefree numbers = `X({2} ∪ OddPSq, 1)`. -/
def SOdd : Set ℕ := {n | n ∈ S ∧ Odd n}

lemma SOdd_eq_Xsv : SOdd = Xsv (insert 2 OddPSq) 1 := by
  ext n
  simp only [SOdd, S_eq_Xsv, Xsv, Set.mem_ofPred_eq, Set.mem_insert_iff, forall_eq_or_imp,
    Nat.odd_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega, h2⟩
  · rintro ⟨h1, h3, h2⟩; exact ⟨⟨h1, h2⟩, by omega⟩

lemma SOdd_iff_squarefree {n : ℕ} : n ∈ SOdd ↔ Odd n ∧ Squarefree n := by
  simp only [SOdd, S, Set.mem_ofPred_eq, hasOddSq_iff_prime, not_exists, not_and]
  constructor
  · rintro ⟨⟨hn, h⟩, ho⟩
    refine ⟨ho, ?_⟩
    rw [Nat.squarefree_iff_prime_squarefree]
    intro p hp hd
    by_cases h2 : p = 2
    · subst h2
      have : 2 ∣ n := dvd_trans (dvd_mul_right 2 2) hd
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr this)
    · exact h p hp h2 (by rw [sq]; exact hd)
  · rintro ⟨ho, hsq⟩
    refine ⟨⟨ho.pos, fun p hp _ hd => ?_⟩, ho⟩
    rw [Nat.squarefree_iff_prime_squarefree] at hsq
    exact hsq p hp (by rw [← sq]; exact hd)

/-- Finite sets of odd prime squares below `n`. -/
def FOdd (n : ℕ) : Finset ℕ := ((primesBelow n).filter (· ≠ 2)).image (· ^ 2)

lemma FOdd_sub (n : ℕ) : (FOdd n : Set ℕ) ⊆ OddPSq := by
  intro m hm
  simp only [FOdd, coe_image, coe_filter, Set.mem_image, Set.mem_ofPred_eq, mem_primesBelow] at hm
  obtain ⟨p, ⟨⟨_, hp⟩, h2⟩, rfl⟩ := hm
  exact ⟨p, hp, h2, rfl⟩

lemma FOdd_full (n : ℕ) : ∀ m ∈ OddPSq, m ≤ n → m ∈ FOdd (n + 1) := by
  rintro m ⟨p, hp, h2, rfl⟩ hm
  simp only [FOdd, mem_image, mem_filter, mem_primesBelow]
  refine ⟨p, ⟨⟨?_, hp⟩, h2⟩, rfl⟩
  have : p ≤ p ^ 2 := by nlinarith [hp.pos]
  omega

lemma prod_FOdd (n : ℕ) (k : ℝ) :
    ∏ m ∈ FOdd n, (1 - k / m) = ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - k / (p : ℝ) ^ 2) := by
  rw [FOdd, prod_image]
  · simp
  · intro a _ b _ h
    exact Nat.pow_left_injective (by norm_num) h

lemma prod_primesBelow_split (n : ℕ) (hn : 3 ≤ n) (f : ℕ → ℝ) :
    ∏ p ∈ primesBelow n, f p = f 2 * ∏ p ∈ (primesBelow n).filter (· ≠ 2), f p := by
  have h2 : 2 ∈ primesBelow n := mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  rw [← mul_prod_erase _ _ h2]
  congr 1
  apply prod_congr _ (fun _ _ => rfl)
  ext p; simp [and_comm]

/-- Partial products over odd primes converge to `8/π²`. -/
theorem euler_prod_two_odd :
    Tendsto (fun n : ℕ => ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - 1 / (p : ℝ) ^ 2)) atTop
      (𝓝 (8 / Real.pi ^ 2)) := by
  have h := euler_prod_two.const_mul (4 / 3 : ℝ)
  rw [show (4 / 3 : ℝ) * (6 / Real.pi ^ 2) = 8 / Real.pi ^ 2 by ring] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 3] with n hn
  rw [prod_primesBelow_split n hn]
  norm_num
  ring

/-- Sieve-density data for `X(M, k)` with `M = OddPSq`, expressed through primes. -/
lemma oddPSq_density (k : ℕ) (hk : k ≤ 9) :
    ∃ d, HasDens (Xsv OddPSq k) d ∧
      Tendsto (fun n : ℕ => ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - (k : ℝ) / (p : ℝ) ^ 2))
        atTop (𝓝 d) := by
  obtain ⟨d, hd, hclose⟩ := sieve_density OddPSq k oddPSq_coprime oddPSq_pos
    (fun m hm => hk.trans (oddPSq_ge_nine m hm)) summable_wM_oddPSq
  refine ⟨d, hd, ?_⟩
  have ht := (tendsto_tailM summable_wM_oddPSq).const_mul (k : ℝ)
  rw [mul_zero] at ht
  have ht' := ht.comp (tendsto_sub_atTop_nat 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ ht'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have := hclose (n - 1) (FOdd n) (FOdd_sub n)
    (by have := FOdd_full (n - 1); rwa [Nat.sub_add_cancel hn] at this)
  rw [prod_FOdd] at this
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact this

/-- **d(S_J) = 8/π².** -/
theorem S_hasDens_value : HasDens S (8 / Real.pi ^ 2) := by
  obtain ⟨d, hd, ht⟩ := oddPSq_density 1 (by norm_num)
  have : d = 8 / Real.pi ^ 2 := by
    apply tendsto_nhds_unique ht
    simpa using euler_prod_two_odd
  rw [S_eq_Xsv, ← this]; exact hd

/-- **The odd squarefree numbers have density 4/π².** -/
theorem SOdd_hasDens_value : HasDens SOdd (4 / Real.pi ^ 2) := by
  have hcop : (insert 2 OddPSq).Pairwise Nat.Coprime := by
    apply oddPSq_coprime.insert
    rintro _ ⟨p, hp, h2, rfl⟩ -
    refine ⟨?_, ?_⟩
    · apply Nat.Coprime.pow_right
      rw [Nat.coprime_primes Nat.prime_two hp]; exact fun h => h2 h.symm
    · apply Nat.Coprime.pow_left
      rw [Nat.coprime_primes hp Nat.prime_two]; exact h2
  have hpos : ∀ m ∈ insert 2 OddPSq, 0 < m := by
    rintro m (rfl | hm); · norm_num
    exact oddPSq_pos m hm
  have hk : ∀ m ∈ insert 2 OddPSq, 1 ≤ m := fun m hm => hpos m hm
  obtain ⟨d, hd, hclose⟩ := sieve_density _ 1 hcop hpos hk
    (summable_wM_insert 2 summable_wM_oddPSq)
  have hlim : Tendsto (fun n : ℕ => (1 - 1 / (2 : ℝ)) *
      ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - 1 / (p : ℝ) ^ 2)) atTop (𝓝 d) := by
    have ht := (tendsto_tailM (summable_wM_insert 2 summable_wM_oddPSq)).const_mul (1 : ℝ)
    rw [mul_zero] at ht
    have ht' := ht.comp (tendsto_sub_atTop_nat 1)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) _ ht'
    filter_upwards [eventually_ge_atTop 3] with n hn
    have h2F : 2 ∉ FOdd n := by
      intro h; simp only [FOdd, mem_image] at h; obtain ⟨p, _, hp⟩ := h
      have : p ≤ 1 := by nlinarith
      have : p ^ 2 ≤ 1 := by nlinarith
      omega
    have := hclose (n - 1) (insert 2 (FOdd n))
      (by rw [coe_insert]; exact Set.insert_subset_insert (FOdd_sub n))
      (by
        rintro m (rfl | hm) hmn
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (by have := FOdd_full (n - 1) m hm hmn
                                      rwa [Nat.sub_add_cancel (by omega)] at this))
    rw [prod_insert h2F, prod_FOdd] at this
    simp only [Function.comp, Nat.cast_one] at this ⊢
    rw [Real.norm_eq_abs, abs_sub_comm]
    simpa using this
  have : d = 4 / Real.pi ^ 2 := by
    apply tendsto_nhds_unique hlim
    have := euler_prod_two_odd.const_mul (1 - 1 / (2 : ℝ))
    convert this using 2
    ring
  rw [SOdd_eq_Xsv, ← this]; exact hd

end GameD
