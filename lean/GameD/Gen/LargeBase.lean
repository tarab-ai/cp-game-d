/-
Proposition 8 (prop:limit) and Section 8 of the paper: large bases.
For B = {p² : p odd prime} (so S(B) = S_J) and b ≥ 2, with λ_b = d(𝓛(b,B))/d(S_J),
  |λ_b − λ_∞| ≤ π²/b,   λ_∞ = (1/D₁) Σ_{k ∈ {1,3,5,7}} (D_k − D_{k+1}),
  D_k = ∏_{p odd prime} (1 − k/p²)  (D₉ = 0),
together with the facts used in the proof: 1 ≤ x − h(x) ≤ 8; x ∈ 𝓛_∞ ⇔ x − h(x) odd;
{x ∈ S_J : x − h(x) = k} = T_k \ T_{k+1}; d(T_k) = D_k.
Authorship: Claude (Anthropic).
-/
import GameD.Gen.Extras

namespace GameD.Gen

open Finset Filter Topology Nat

/-- `T_k`: the `k` consecutive integers `x, x-1, …, x-k+1` all lie in `S_J`. -/
def Tk (k : ℕ) : Set ℕ := {x | ∀ i < k, x - i ∈ S}

lemma Tk_succ_subset (k : ℕ) : Tk (k + 1) ⊆ Tk k := fun x hx i hi => hx i (by omega)

lemma Tk_eq_Xsv {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 9) : Tk k = Xsv OddPSq k := by
  ext x
  simp only [Tk, Xsv, Set.mem_ofPred_eq]
  rw [S_eq_SB]
  constructor
  · intro h
    have hx : k ≤ x := by
      have := (h (k - 1) (by omega)).1; omega
    refine ⟨hx, fun m hm => ?_⟩
    by_contra hlt
    push Not at hlt
    have hm9 := oddPSq_ge_nine m hm
    have hdvd : m ∣ x - x % m := by
      rw [Nat.dvd_iff_mod_eq_zero, Nat.sub_mod_eq_zero_of_mod_eq]; simp
    exact (h (x % m) hlt).2 m hm hdvd
  · rintro ⟨hx, h⟩ i hi
    refine ⟨by omega, fun m hm hd => ?_⟩
    have hm9 := oddPSq_ge_nine m hm
    have hmx := h m hm
    have : x % m = i % m := by
      have := (Nat.modEq_iff_dvd' (by omega : i ≤ x)).mpr hd
      exact this.symm
    rw [this, Nat.mod_eq_of_lt (by omega)] at hmx
    omega

/-- `D_k = ∏_{p odd prime} (1 - k/p²)`, as the limit of the partial products. -/
noncomputable def Dk (k : ℕ) : ℝ :=
  limUnder atTop (fun n : ℕ => ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - (k : ℝ) / (p : ℝ) ^ 2))

/-- `d(T_k) = D_k`, and the partial products converge to `D_k` (`1 ≤ k ≤ 9`). -/
theorem Tk_hasDens {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 9) :
    HasDens (Tk k) (Dk k) ∧
    Tendsto (fun n : ℕ => ∏ p ∈ (primesBelow n).filter (· ≠ 2), (1 - (k : ℝ) / (p : ℝ) ^ 2))
      atTop (𝓝 (Dk k)) := by
  obtain ⟨d, hd, ht⟩ := oddPSq_density k hk
  have : Dk k = d := ht.limUnder_eq
  rw [this, Tk_eq_Xsv hk1 hk]
  exact ⟨hd, ht⟩

theorem D9_eq_zero : Dk 9 = 0 := by
  have ht := (Tk_hasDens (k := 9) (by norm_num) le_rfl).2
  apply tendsto_nhds_unique ht
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop 4] with n hn
  have h3 : 3 ∈ (primesBelow n).filter (· ≠ 2) :=
    mem_filter.mpr ⟨mem_primesBelow.mpr ⟨by omega, Nat.prime_three⟩, by norm_num⟩
  rw [prod_eq_zero h3 (by norm_num)]

theorem T9_empty : Tk 9 = ∅ := by
  ext x
  simp only [Tk, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  refine ⟨x % 9, Nat.mod_lt _ (by norm_num), fun h => ?_⟩
  rw [S_eq_SB] at h
  apply h.2 9 ⟨3, Nat.prime_three, by norm_num, by norm_num⟩
  exact Nat.dvd_sub_mod x

theorem D1_eq : Dk 1 = 8 / Real.pi ^ 2 :=
  (Tk_hasDens (k := 1) le_rfl (by norm_num)).1.unique
    (by
      have : Tk 1 = S := by
        ext x; simp only [Tk, Set.mem_ofPred_eq]
        exact ⟨fun h => by simpa using h 0 (by norm_num), fun h i hi => by
          rw [show i = 0 by omega]; simpa using h⟩
      rw [this]; exact S_hasDens_value)

/-! ### The largest hole below `x` -/

/-- `h(x)`: the largest hole `< x` (holes: `n ∉ S_J`, including `0`). -/
noncomputable def hole (x : ℕ) : ℕ := by
  classical exact Nat.findGreatest (fun n => n ∉ S) (x - 1)

lemma zero_not_mem_S : (0 : ℕ) ∉ S := fun h => lt_irrefl 0 h.1

lemma hole_spec {x : ℕ} (hx : 1 ≤ x) :
    hole x < x ∧ hole x ∉ S ∧ ∀ n, hole x < n → n < x → n ∈ S := by
  classical
  unfold hole
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.findGreatest_le (P := fun n => n ∉ S) (x - 1); omega
  · exact Nat.findGreatest_spec (P := fun n => n ∉ S) (Nat.zero_le _) zero_not_mem_S
  · intro n h1 h2
    by_contra hn
    exact Nat.findGreatest_is_greatest h1 (by omega) hn

lemma le_hole {x n : ℕ} (hn : n < x) (hS : n ∉ S) : n ≤ hole x := by
  classical
  unfold hole
  exact Nat.le_findGreatest (P := fun n => n ∉ S) (by omega) hS

/-- `1 ≤ x - h(x) ≤ 8` for `x ∈ S_J`. -/
theorem hole_gap {x : ℕ} (hx : x ∈ S) : 1 ≤ x - hole x ∧ x - hole x ≤ 8 := by
  have hx1 : 1 ≤ x := hx.1
  obtain ⟨hlt, -, -⟩ := hole_spec hx1
  refine ⟨by omega, ?_⟩
  have hy : 9 * (x / 9) ∉ S := by
    rw [S_eq_SB]; intro h
    exact h.2 9 ⟨3, Nat.prime_three, by norm_num, by norm_num⟩ (dvd_mul_right _ _)
  have hne : 9 * (x / 9) ≠ x := fun h => hy (by rw [h]; exact hx)
  have hle : 9 * (x / 9) ≤ x := Nat.mul_div_le x 9
  have := le_hole (by omega : 9 * (x / 9) < x) hy
  have := Nat.mod_add_div x 9
  have := Nat.mod_lt x (by norm_num : 0 < 9)
  omega

/-- `{x ∈ S_J : x - h(x) = k} = T_k \ T_{k+1}` (`k ≥ 1`). -/
theorem gap_iff {x k : ℕ} (hk : 1 ≤ k) :
    (x ∈ S ∧ x - hole x = k) ↔ (x ∈ Tk k ∧ x ∉ Tk (k + 1)) := by
  constructor
  · rintro ⟨hx, hgap⟩
    obtain ⟨hlt, hh, hbetw⟩ := hole_spec hx.1
    refine ⟨fun i hi => ?_, fun h => ?_⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi0
      · simpa using hx
      · exact hbetw _ (by omega) (by omega)
    · have := h k (by omega)
      rw [show x - k = hole x by omega] at this
      exact hh this
  · rintro ⟨hT, hT'⟩
    have hx : x ∈ S := by simpa using hT 0 (by omega)
    obtain ⟨hlt, hh, hbetw⟩ := hole_spec hx.1
    have hxk : k ≤ x := by
      by_contra h
      have := hT x (by omega)
      simp only [Nat.sub_self] at this
      exact zero_not_mem_S this
    have hnot : x - k ∉ S := by
      intro h
      apply hT'
      intro i hi
      rcases Nat.lt_or_ge i k with h1 | h1
      · exact hT i h1
      · rw [show i = k by omega]; exact h
    have h1 : x - k ≤ hole x := le_hole (by omega) hnot
    have h2 : hole x ≤ x - k := by
      by_contra h
      have hi : x - hole x < k := by omega
      have := hT (x - hole x) hi
      rw [show x - (x - hole x) = hole x by omega] at this
      exact hh this
    exact ⟨hx, by omega⟩

/-! ### The limiting game Γ_∞ and comparison with base b -/

/-- `Γ_∞`: the only move is `x → x - 1`, legal when `x - 1 ∈ S_J`. -/
def InfMove (x y : ℕ) : Prop := y + 1 = x ∧ y ∈ S

def Linf : Set ℕ := {x | x ∈ S ∧ Lose InfMove x}

lemma Tk_diff_pred {k x : ℕ} (hk : 1 ≤ k) (h : x ∈ Tk (k + 1) ∧ x ∉ Tk (k + 2)) :
    1 ≤ x ∧ x - 1 ∈ Tk k ∧ x - 1 ∉ Tk (k + 1) := by
  obtain ⟨hT, hT'⟩ := h
  have hx1 : 1 ≤ x := by
    by_contra h0; have := (hT 0 (by omega)).1; simp at this; omega
  have hxk : k + 1 ≤ x := by
    by_contra h
    have := hT x (by omega)
    simp only [Nat.sub_self] at this
    exact zero_not_mem_S this
  refine ⟨hx1, fun i hi => ?_, fun h => hT' fun i hi => ?_⟩
  · rw [show x - 1 - i = x - (i + 1) by omega]; exact hT (i + 1) (by omega)
  · rcases Nat.eq_zero_or_pos i with rfl | hi0
    · exact hT 0 (by omega)
    · have := h (i - 1) (by omega)
      rwa [show x - 1 - (i - 1) = x - i by omega] at this

/-- In `Γ_∞`, a position in `T_k \ T_{k+1}` loses iff `k` is odd. -/
theorem inf_lose_iff : ∀ k, 1 ≤ k → ∀ x, x ∈ Tk k → x ∉ Tk (k + 1) → (Lose InfMove x ↔ Odd k) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hT hT'
    rw [lose_iff]
    simp only [odd_one, iff_true]
    rintro y hy ⟨rfl, hyS⟩
    exfalso
    apply hT'
    intro i hi
    rcases Nat.lt_or_ge i 1 with h | h
    · exact hT i h
    · rw [show i = 1 by omega, show y + 1 - 1 = y by omega]; exact hyS
  | succ k hk ih =>
    intro x hT hT'
    obtain ⟨hx1, hT1, hT1'⟩ := Tk_diff_pred hk ⟨hT, hT'⟩
    have hprev := ih (x - 1) hT1 hT1'
    rw [lose_iff]
    have hS1 : x - 1 ∈ S := by simpa using hT1 0 (by omega)
    constructor
    · intro h
      have := h (x - 1) (by omega) ⟨by omega, hS1⟩
      rw [hprev] at this
      rcases Nat.even_or_odd k with he | ho
      · exact he.add_one
      · exact absurd ho this
    · intro hodd y hy ⟨hyx, hyS⟩
      rw [show y = x - 1 by omega, hprev]
      intro hko
      exact (Nat.not_even_iff_odd.mpr hodd) hko.add_one

/-- **`x ∈ 𝓛_∞ ⇔ x - h(x)` is odd** (for `x ∈ S_J`). -/
theorem Linf_iff {x : ℕ} (hx : x ∈ S) : x ∈ Linf ↔ Odd (x - hole x) := by
  set k := x - hole x
  have hk := hole_gap hx
  have hg := (gap_iff (x := x) (k := k) hk.1).mp ⟨hx, rfl⟩
  simp only [Linf, Set.mem_ofPred_eq]
  rw [← inf_lose_iff k hk.1 x hg.1 hg.2]
  exact ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩

/-- In `Γ(b, B)`, a position in `T_k \ T_{k+1}` with no multiple of `b` among
`x-k+1, …, x` loses iff `k` is odd. -/
theorem base_lose_iff {b : ℕ} (hb : 2 ≤ b) : ∀ k, 1 ≤ k → ∀ x, x ∈ Tk k → x ∉ Tk (k + 1) →
    (∀ i < k, ¬ b ∣ x - i) → (GLose b (SB OddPSq) x ↔ Odd k) := by
  have hmoves : ∀ x y, (∀ i < 1, ¬ b ∣ x - i) → (GMove b (SB OddPSq) x y ↔ InfMove x y) := by
    intro x y hnb
    have hnb0 : ¬ b ∣ x := by simpa using hnb 0 (by norm_num)
    rw [← S_eq_SB]
    constructor
    · rintro ⟨a, hd, hsum, hyS⟩
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact ⟨by simpa using hsum, hyS⟩
      · exact absurd (dvd_trans (dvd_pow_self b ha.ne') hd) hnb0
    · rintro ⟨hyx, hyS⟩
      exact ⟨0, by simp, by simpa using hyx, hyS⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro x hT hT' hnb
    unfold GLose
    rw [lose_iff]
    simp only [odd_one, iff_true]
    intro y hy hm
    rw [hmoves x y hnb] at hm
    obtain ⟨rfl, hyS⟩ := hm
    exfalso
    apply hT'
    intro i hi
    rcases Nat.lt_or_ge i 1 with h | h
    · exact hT i h
    · rw [show i = 1 by omega, show y + 1 - 1 = y by omega]; exact hyS
  | succ k hk ih =>
    intro x hT hT' hnb
    obtain ⟨hx1, hT1, hT1'⟩ := Tk_diff_pred hk ⟨hT, hT'⟩
    have hnb' : ∀ i < k, ¬ b ∣ x - 1 - i := fun i hi => by
      rw [show x - 1 - i = x - (i + 1) by omega]; exact hnb (i + 1) (by omega)
    have hprev := ih (x - 1) hT1 hT1' hnb'
    have hS1 : x - 1 ∈ S := by simpa using hT1 0 (by omega)
    have hm := fun y => hmoves x y (fun i hi => hnb i (by omega))
    unfold GLose at hprev ⊢
    rw [lose_iff]
    constructor
    · intro h
      have := h (x - 1) (by omega) ((hm _).mpr ⟨by omega, hS1⟩)
      rw [hprev] at this
      rcases Nat.even_or_odd k with he | ho
      · exact he.add_one
      · exact absurd ho this
    · intro hodd y hy hmv
      obtain ⟨hyx, hyS⟩ := (hm y).mp hmv
      rw [show y = x - 1 by omega, hprev]
      intro hko
      exact (Nat.not_even_iff_odd.mpr hodd) hko.add_one

/-- Outside `E_b = {x : b ∣ x - i for some i < 8, i ≤ x}`, the losing sets of `Γ(b, B)` and
`Γ_∞` agree. -/
lemma LG_Linf_agree {b : ℕ} (hb : 2 ≤ b) :
    ∀ x, x ∉ {x | ∃ i < 8, i ≤ x ∧ b ∣ x - i} → (x ∈ LG b OddPSq ↔ x ∈ Linf) := by
  intro x hx
  simp only [Set.mem_ofPred_eq, not_exists, not_and] at hx
  by_cases hS : x ∈ S
  · set k := x - hole x
    have hk := hole_gap hS
    have hg := (gap_iff (x := x) (k := k) hk.1).mp ⟨hS, rfl⟩
    have hnb : ∀ i < k, ¬ b ∣ x - i := fun i hi => hx i (by omega) (by
      have := hole_spec hS.1; omega)
    simp only [LG, Linf, Set.mem_ofPred_eq]
    rw [base_lose_iff hb k hk.1 x hg.1 hg.2 hnb, inf_lose_iff k hk.1 x hg.1 hg.2, ← S_eq_SB]
  · simp only [LG, Linf, Set.mem_ofPred_eq, ← S_eq_SB]
    exact ⟨fun h => absurd h.1 hS, fun h => absurd h.1 hS⟩

lemma cnt_mult_le (b N : ℕ) (hb : 0 < b) : (cnt {j | b ∣ j} N : ℝ) ≤ N / b + 1 := by
  have h1 : cnt {j | b ∣ j} N ≤ cnt {j | 0 < j ∧ b ∣ j} N + 1 := by
    have : {j | b ∣ j} ⊆ {j | 0 < j ∧ b ∣ j} ∪ {j | j < 1} := by
      intro j hj
      rcases Nat.eq_zero_or_pos j with rfl | h
      · exact Or.inr (by simp)
      · exact Or.inl ⟨h, hj⟩
    exact (cnt_mono this N).trans ((cnt_union_le _ _ N).trans (by
      have := cnt_lt_le 1 N; omega))
  have h2 := cnt_multiples b N
  have h3 : ((N / b : ℕ) : ℝ) ≤ (N : ℝ) / b := Nat.cast_div_le
  have : (cnt {j | b ∣ j} N : ℝ) ≤ ((N / b : ℕ) : ℝ) + 1 := by exact_mod_cast h1.trans (by omega)
  linarith

lemma udens_Eb {b : ℕ} (hb : 2 ≤ b) : UDensLE {x | ∃ i < 8, i ≤ x ∧ b ∣ x - i} (8 / b) := by
  apply udensLE_of_bound (K := 8)
  intro N
  have h1 := cnt_biUnion_le (range 8) (fun i => {j | i ≤ j ∧ j - i ∈ {j | b ∣ j}}) N
  have hsub : {x | ∃ i < 8, i ≤ x ∧ b ∣ x - i} ⊆
      {j | ∃ k ∈ range 8, j ∈ {j | k ≤ j ∧ j - k ∈ {j | b ∣ j}}} := by
    rintro x ⟨i, hi, hix, hd⟩; exact ⟨i, mem_range.mpr hi, hix, hd⟩
  have h2 : ∀ i ∈ range 8, (cnt {j | i ≤ j ∧ j - i ∈ {j | b ∣ j}} N : ℝ) ≤ N / b + 1 :=
    fun i _ => (show (cnt {j | i ≤ j ∧ j - i ∈ {j | b ∣ j}} N : ℝ) ≤ cnt {j | b ∣ j} N by
      exact_mod_cast cnt_shift_le _ i N).trans (cnt_mult_le b N (by omega))
  calc (cnt {x | ∃ i < 8, i ≤ x ∧ b ∣ x - i} N : ℝ)
      ≤ ∑ i ∈ range 8, (cnt {j | i ≤ j ∧ j - i ∈ {j | b ∣ j}} N : ℝ) := by
        exact_mod_cast (cnt_mono hsub N).trans h1
    _ ≤ ∑ _i ∈ range 8, ((N : ℝ) / b + 1) := sum_le_sum h2
    _ = 8 / b * N + 8 := by simp; ring

lemma hasDens_diff {A B : Set ℕ} {a c : ℝ} (hA : HasDens A a) (hB : HasDens B c) (h : B ⊆ A) :
    HasDens (A \ B) (a - c) := by
  have e : ∀ N, (cnt (A \ B) N : ℝ) = cnt A N - cnt B N := by
    intro N
    have : cnt A N = cnt (A \ B) N + cnt B N := by
      unfold cnt; rw [← sum_add_distrib]; apply sum_congr rfl; intro i _
      by_cases hA : i ∈ A <;> by_cases hB : i ∈ B
      · simp [hA, hB]
      · simp [hA, hB]
      · exact absurd (h hB) hA
      · simp [hA, hB]
    rw [this]; push_cast; ring
  unfold HasDens
  refine (hA.sub hB).congr fun N => ?_
  rw [e, sub_div]

/-- `𝓛_∞ = ⋃_{k ∈ {1,3,5,7}} (T_k \ T_{k+1})`. -/
lemma Linf_eq : Linf = (Tk 1 \ Tk 2) ∪ (Tk 3 \ Tk 4) ∪ (Tk 5 \ Tk 6) ∪ (Tk 7 \ Tk 8) := by
  ext x
  simp only [Set.mem_union, Set.mem_diff]
  constructor
  · intro hx
    have hS := hx.1
    have hodd := (Linf_iff hS).mp hx
    set k := x - hole x
    have hk := hole_gap hS
    have hg := (gap_iff (x := x) (k := k) hk.1).mp ⟨hS, rfl⟩
    have : k = 1 ∨ k = 3 ∨ k = 5 ∨ k = 7 := by
      obtain ⟨c, hc⟩ := hodd; omega
    rcases this with h | h | h | h <;> rw [h] at hg
    · exact Or.inl (Or.inl (Or.inl hg))
    · exact Or.inl (Or.inl (Or.inr hg))
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg
  · intro h
    have key : ∀ k, 1 ≤ k → Odd k → x ∈ Tk k ∧ x ∉ Tk (k + 1) → x ∈ Linf := by
      intro k hk hko hg
      have hS : x ∈ S := by simpa using hg.1 0 (by omega)
      rw [Linf_iff hS]
      have := (gap_iff hk).mpr hg
      rw [this.2]; exact hko
    rcases h with ((h | h) | h) | h
    · exact key 1 le_rfl (by decide) h
    · exact key 3 (by norm_num) (by decide) h
    · exact key 5 (by norm_num) (by decide) h
    · exact key 7 (by norm_num) (by decide) h

/-- `d(𝓛_∞) = Σ_{k ∈ {1,3,5,7}} (D_k − D_{k+1})`. -/
theorem Linf_hasDens :
    HasDens Linf ((Dk 1 - Dk 2) + (Dk 3 - Dk 4) + (Dk 5 - Dk 6) + (Dk 7 - Dk 8)) := by
  have hd : ∀ k, 1 ≤ k → k ≤ 8 → HasDens (Tk k \ Tk (k + 1)) (Dk k - Dk (k + 1)) :=
    fun k h1 h2 => hasDens_diff (Tk_hasDens h1 (by omega)).1 (Tk_hasDens (by omega) (by omega)).1
      (Tk_succ_subset k)
  have disj : ∀ j k, j < k → Disjoint (Tk j \ Tk (j + 1)) (Tk k \ Tk (k + 1)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    rintro x ⟨_, hj⟩ ⟨hk, _⟩
    exact hj (fun i hi => hk i (by omega))
  rw [Linf_eq]
  refine hasDens_union (hasDens_union (hasDens_union (hd 1 le_rfl (by norm_num))
    (hd 3 (by norm_num) (by norm_num)) (disj 1 3 (by norm_num)))
    (hd 5 (by norm_num) (by norm_num)) ?_) (hd 7 (by norm_num) (by norm_num)) ?_
  · exact Set.disjoint_union_left.mpr ⟨disj 1 5 (by norm_num), disj 3 5 (by norm_num)⟩
  · exact Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr
      ⟨disj 1 7 (by norm_num), disj 3 7 (by norm_num)⟩, disj 5 7 (by norm_num)⟩

/-- `λ_∞ = (1/D₁) Σ_{k ∈ {1,3,5,7}} (D_k − D_{k+1})`. -/
noncomputable def lamInf : ℝ :=
  1 / Dk 1 * ((Dk 1 - Dk 2) + (Dk 3 - Dk 4) + (Dk 5 - Dk 6) + (Dk 7 - Dk 8))

/-- **Proposition 8 (prop:limit).** For every `b ≥ 2`, `𝓛(b, B)` (`B` = squares of odd primes) has a
density, and `λ_b = d(𝓛(b, B)) / d(S_J)` satisfies `|λ_b − λ_∞| ≤ π²/b`. -/
theorem prop_large_bases {b : ℕ} (hb : 2 ≤ b) :
    ∃ db, HasDens (LG b OddPSq) db ∧ |db / (8 / Real.pi ^ 2) - lamInf| ≤ Real.pi ^ 2 / b := by
  have hs : Summable (fun β : OddPSq => (1 : ℝ) / β) := by
    have := summable_wM_oddPSq
    rw [wM, ← summable_subtype_iff_indicator] at this; exact this
  obtain ⟨⟨db, hdb⟩, -, -⟩ := theorem_density (B := OddPSq) hb (fun β hβ => by
    have := oddPSq_ge_nine β hβ; omega) ⟨9, 3, Nat.prime_three, by norm_num, by norm_num⟩ hs
  refine ⟨db, hdb, ?_⟩
  have hclose := dens_close hdb Linf_hasDens
    (udensLE_mono (by
      intro x hx
      by_contra h
      have := LG_Linf_agree hb x h
      rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2 (this.mp h1)
      · exact h2 (this.mpr h1)) (udens_Eb hb))
  have hpi : (0 : ℝ) < Real.pi ^ 2 := by have := Real.pi_pos; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  unfold lamInf
  rw [D1_eq]
  have e : db / (8 / Real.pi ^ 2) - 1 / (8 / Real.pi ^ 2) *
      ((8 / Real.pi ^ 2 - Dk 2) + (Dk 3 - Dk 4) + (Dk 5 - Dk 6) + (Dk 7 - Dk 8)) =
      (Real.pi ^ 2 / 8) * (db - ((8 / Real.pi ^ 2 - Dk 2) + (Dk 3 - Dk 4) + (Dk 5 - Dk 6) +
        (Dk 7 - Dk 8))) := by field_simp
  rw [D1_eq] at hclose
  rw [e, abs_mul, abs_of_pos (by positivity)]
  calc Real.pi ^ 2 / 8 * |db - _| ≤ Real.pi ^ 2 / 8 * (8 / b) :=
        mul_le_mul_of_nonneg_left hclose (by positivity)
    _ = Real.pi ^ 2 / b := by field_simp

end GameD.Gen
