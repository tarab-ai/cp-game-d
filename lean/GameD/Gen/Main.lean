/-
Theorem 6 (thm:main) of the paper (density of the losing set of Γ(b, B)) in full generality,
with its periodic-approximation and arithmetic-progression assertions; Lemma 13 (lem:tail)
(tail), Lemma 15 (lem:pattern) (local patterns), and Remark 17 (rem:empty) (B = ∅).
Authorship: Claude (Anthropic).
-/
import GameD.Gen.LemmaC

namespace GameD.Gen

open Finset Filter Topology

/-- `S_P = {n ≥ 1 : β ∤ n for all β ∈ B with β ≤ P}`. -/
def SP (B : Set ℕ) (P : ℕ) : Set ℕ := {n | 0 < n ∧ ∀ β ∈ B, β ≤ P → ¬ β ∣ n}

lemma SB_subset_SP (B : Set ℕ) (P : ℕ) : SB B ⊆ SP B P :=
  fun _ ⟨h0, h⟩ => ⟨h0, fun β hβ _ => h β hβ⟩

lemma SP_shift {B : Set ℕ} {P p n : ℕ} (hp : ∀ β ∈ B, β ≤ P → β ∣ p) (hn : 0 < n) :
    n + p ∈ SP B P ↔ n ∈ SP B P := by
  simp only [SP, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨hn, fun β hβ hβP hd => h β hβ hβP (dvd_add hd (hp β hβ hβP))⟩
  · rintro ⟨_, h⟩
    exact ⟨by omega, fun β hβ hβP hd => h β hβ hβP ((Nat.dvd_add_left (hp β hβ hβP)).mp hd)⟩

lemma SP_periodic {B : Set ℕ} {P p β0 : ℕ} (hβ0 : β0 ∈ B) (hβ0P : β0 ≤ P)
    (hp : ∀ β ∈ B, β ≤ P → β ∣ p) : IsPeriod (SP B P) p := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, SP, Set.mem_ofPred_eq, lt_irrefl, false_and, iff_false, not_and]
    intro _ h
    exact h β0 hβ0 hβ0P (hp β0 hβ0 hβ0P)
  · exact SP_shift hp hn

lemma dvd_factorial_of_le {B : Set ℕ} (hpos : ∀ β ∈ B, 0 < β) (P : ℕ) :
    ∀ β ∈ B, β ≤ P → β ∣ P.factorial := fun β hβ hβP => Nat.dvd_factorial (hpos β hβ) hβP

lemma cnt_multiples' (k x : ℕ) : cnt {j | 0 < j ∧ k ∣ j} (x + 1) ≤ x / k := by
  induction x with
  | zero => simp [cnt]
  | succ x ih =>
    rw [cnt_add, Nat.succ_div]
    simp only [range_one, sum_singleton]
    by_cases hd : k ∣ x + 1
    · simp only [hd, ite_true]
      have := ind_le_one {j | 0 < j ∧ k ∣ j} (x + 1 + 0)
      omega
    · simp [hd]
      omega

/-- The finite set `{β ∈ B : β ≤ P}`. -/
noncomputable def BP (B : Set ℕ) (P : ℕ) : Finset ℕ := by
  classical exact (range (P + 1)).filter (· ∈ B)

lemma mem_BP {B : Set ℕ} {P β : ℕ} : β ∈ BP B P ↔ β ∈ B ∧ β ≤ P := by
  classical
  simp only [BP, mem_filter, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h2, by omega⟩
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h1⟩

/-- **Lemma 13 (lem:tail).** `S_P` is periodic: for `n ≥ 1`, `n ∈ S_P ↔ n + M_P ∈ S_P` with
`M_P = lcm {β ∈ B : β ≤ P}`; and `(S_P \ S)(x) ≤ τ_P x` with `τ_P = Σ_{β ∈ B, β > P} 1/β`. -/
theorem lemma_tail {B : Set ℕ} (hpos : ∀ β ∈ B, 0 < β) (hs : Summable (wM B)) (P : ℕ) :
    (∀ n, 1 ≤ n → (n ∈ SP B P ↔ n + (BP B P).lcm id ∈ SP B P)) ∧
    ∀ x : ℕ, (cnt (SP B P \ SB B) (x + 1) : ℝ) ≤ tailM B P * x := by
  refine ⟨fun n hn => (SP_shift (fun β hβ hβP => Finset.dvd_lcm (mem_BP.mpr ⟨hβ, hβP⟩)) hn).symm,
    fun x => ?_⟩
  classical
  set E := (Ico (P + 1) (x + 1)).filter (· ∈ B)
  have hsub : ∀ n < x + 1, n ∈ SP B P \ SB B → n ∈ {n | ∃ β ∈ E, n ∈ {j | 0 < j ∧ β ∣ j}} := by
    rintro n hn ⟨⟨h0, hP⟩, hS⟩
    simp only [SB, Set.mem_ofPred_eq, not_and, not_forall, not_not, exists_prop] at hS
    obtain ⟨β, hβ, hd⟩ := hS h0
    have hβP : P < β := by by_contra h; exact hP β hβ (by omega) hd
    have hβn : β ≤ n := Nat.le_of_dvd h0 hd
    exact ⟨β, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, hβ⟩, h0, hd⟩
  have h1 := cnt_mono_lt hsub
  have h2 := cnt_biUnion_le E (fun β => {j | 0 < j ∧ β ∣ j}) (x + 1)
  have h3 : ∀ β ∈ E, (cnt {j | 0 < j ∧ β ∣ j} (x + 1) : ℝ) ≤ x * wM B β := by
    intro β hβ
    simp only [E, mem_filter] at hβ
    have hβR : (0 : ℝ) < β := by exact_mod_cast hpos β hβ.2
    calc (cnt {j | 0 < j ∧ β ∣ j} (x + 1) : ℝ) ≤ ((x / β : ℕ) : ℝ) := by
          exact_mod_cast cnt_multiples' β x
      _ ≤ (x : ℝ) / β := Nat.cast_div_le
      _ = x * wM B β := by simp only [wM, Set.indicator_of_mem hβ.2]; ring
  have h5 : ∑ β ∈ E, wM B β ≤ tailM B P := by
    calc ∑ β ∈ E, wM B β ≤ ∑ β ∈ Ico (P + 1) (x + 1), wM B β := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro i _ _; exact wM_nonneg B i
      _ ≤ _ := sum_Ico_le_tailM hs P (x + 1)
  calc (cnt (SP B P \ SB B) (x + 1) : ℝ) ≤ ∑ β ∈ E, (cnt {j | 0 < j ∧ β ∣ j} (x + 1) : ℝ) := by
        exact_mod_cast h1.trans h2
    _ ≤ ∑ β ∈ E, (x * wM B β) := sum_le_sum h3
    _ = x * ∑ β ∈ E, wM B β := by rw [mul_sum]
    _ ≤ x * tailM B P := mul_le_mul_of_nonneg_left h5 (by positivity)
    _ = tailM B P * x := by ring

lemma cnt_SP_diff {B : Set ℕ} (hpos : ∀ β ∈ B, 0 < β) (hs : Summable (wM B)) (P N : ℕ) :
    (cnt (SP B P \ SB B) N : ℝ) ≤ tailM B P * N :=
  (by exact_mod_cast cnt_mono_right _ (Nat.le_succ N) :
      (cnt (SP B P \ SB B) N : ℝ) ≤ cnt (SP B P \ SB B) (N + 1)).trans
    ((lemma_tail hpos hs P).2 N)

/-! ### The approximant -/

/-- Periodic approximant of `𝓛(b, B)`: `j ∈ S_P`, some truncation `y_c(j)` with `c < C` is a
hole of `S_P`, and `j` loses in `Γ(b, ·)` played on `S_P`. -/
def Acp (b : ℕ) (B : Set ℕ) (C P : ℕ) : Set ℕ :=
  {j | j ∈ SP B P ∧ (∃ c < C, yc b c j ∉ SP B P) ∧ GLose b (SP B P) j}

/-- `S` and `S_P` differ somewhere in `[j - b^C, j]`. -/
def Wset (b : ℕ) (B : Set ℕ) (C P : ℕ) : Set ℕ :=
  {j | ∃ k ∈ range (b ^ C + 1), j ∈ {j | k ≤ j ∧ j - k ∈ SP B P \ SB B}}

/-- No level `c ∈ [c₀, C)` with `m ∣ ⌊j/b^c⌋`. -/
def Kset (b c0 m C : ℕ) : Set ℕ := {j | ∀ c < C, c0 ≤ c → ¬ m ∣ j / b ^ c}

lemma glose_shift {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} {P C p β0 n c : ℕ} (hβ0 : β0 ∈ B)
    (hβ0P : β0 ≤ P) (hpB : ∀ β ∈ B, β ≤ P → β ∣ p) (hbC : b ^ C ∣ p)
    (hn : n ∈ SP B P) (hc : c < C) (hyc : yc b c n ∉ SP B P) :
    GLose b (SP B P) (n + p) ↔ GLose b (SP B P) n := by
  have hT := SP_periodic hβ0 hβ0P hpB
  have h4 : b ^ c ∣ p := dvd_trans (pow_dvd_pow b hc.le) hbC
  set y := yc b c n
  set R := n % b ^ c
  have hn' : y + R = n := yc_add_mod b c n
  have hR0 : 0 < R := by
    rcases Nat.eq_zero_or_pos R with h | h
    · exfalso; apply hyc; rw [h, add_zero] at hn'; rw [hn']; exact hn
    · exact h
  have hRlt : R < b ^ c := Nat.mod_lt _ (by positivity)
  have hy : b ^ c ∣ y := dvd_mul_right _ _
  have key := hole_wall hb (T := SP B P) (T' := SP B P) (y := y) (y' := y + p) (R := R) hy
    (dvd_add hy h4) hyc (by rw [hT]; exact hyc) hRlt
    (fun r _ _ => by rw [add_right_comm, hT]) R hR0 le_rfl
  rw [hn'] at key
  rw [show n + p = y + p + R by omega]
  exact key.symm

lemma Acp_periodic {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} {P C p β0 : ℕ} (hβ0 : β0 ∈ B)
    (hβ0P : β0 ≤ P) (hpB : ∀ β ∈ B, β ≤ P → β ∣ p) (hbC : b ^ C ∣ p) :
    IsPeriod (Acp b B C P) p := by
  intro n
  have hT := SP_periodic hβ0 hβ0P hpB
  have hy : ∀ c < C, yc b c (n + p) = yc b c n + p := by
    intro c hc
    have h4 : b ^ c ∣ p := dvd_trans (pow_dvd_pow b hc.le) hbC
    unfold yc
    rw [Nat.add_div_of_dvd_left h4, mul_add, Nat.mul_div_cancel' h4]
  have hex : (∃ c < C, yc b c (n + p) ∉ SP B P) ↔ (∃ c < C, yc b c n ∉ SP B P) := by
    constructor
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rwa [hy c hc, hT] at h⟩
    · rintro ⟨c, hc, h⟩; exact ⟨c, hc, by rwa [hy c hc, hT]⟩
  simp only [Acp, Set.mem_ofPred_eq]
  rw [hT, hex]
  constructor
  · rintro ⟨hn, ⟨c, hc, hyc⟩, hL⟩
    exact ⟨hn, ⟨c, hc, hyc⟩, (glose_shift hb hβ0 hβ0P hpB hbC hn hc hyc).mp hL⟩
  · rintro ⟨hn, ⟨c, hc, hyc⟩, hL⟩
    exact ⟨hn, ⟨c, hc, hyc⟩, (glose_shift hb hβ0 hβ0P hpB hbC hn hc hyc).mpr hL⟩

/-- Outside `Wset ∪ Kset`, the losing set and the approximant agree. -/
lemma LG_agree {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} {P C c0 m β0 : ℕ} (hβ0 : β0 ∈ B)
    (hβ0P : β0 ≤ P)
    (hhole : ∀ c j, c0 ≤ c → m ∣ j / b ^ c → β0 ∣ yc b c j) :
    ∀ j, j ∉ Wset b B C P ∪ Kset b c0 m C → (j ∈ LG b B ↔ j ∈ Acp b B C P) := by
  intro j hj
  simp only [Set.mem_union, not_or] at hj
  obtain ⟨hW, hK⟩ := hj
  have hW' : ∀ k ≤ b ^ C, k ≤ j → j - k ∈ SP B P → j - k ∈ SB B := by
    intro k hk hkj hT
    by_contra hS
    exact hW ⟨k, mem_range.mpr (by omega), hkj, hT, hS⟩
  simp only [Kset, Set.mem_ofPred_eq, not_forall, not_not, exists_prop] at hK
  obtain ⟨c, hc, hc0, hm⟩ := hK
  have hyT : yc b c j ∉ SP B P := fun h => h.2 β0 hβ0 hβ0P (hhole c j hc0 hm)
  have hyS : yc b c j ∉ SB B := fun h => hyT (SB_subset_SP B P h)
  have hcC : b ^ c ≤ b ^ C := Nat.pow_le_pow_right (by omega) hc.le
  simp only [LG, Acp, Set.mem_ofPred_eq]
  by_cases hjS : j ∈ SB B
  · have hjT := SB_subset_SP B P hjS
    set R := j % b ^ c
    have hn' : yc b c j + R = j := yc_add_mod b c j
    have hR0 : 0 < R := by
      rcases Nat.eq_zero_or_pos R with h | h
      · exfalso; apply hyS; rw [h, add_zero] at hn'; rw [hn']; exact hjS
      · exact h
    have hRlt : R < b ^ c := Nat.mod_lt _ (by positivity)
    have key := hole_wall hb (T := SB B) (T' := SP B P) (y := yc b c j) (y' := yc b c j) (R := R)
      (dvd_mul_right _ _) (dvd_mul_right _ _) hyS hyT hRlt
      (fun r hr0 hrR => ⟨fun h => SB_subset_SP B P h, fun h => by
        have := hW' (R - r) (by omega) (by omega)
          (by rwa [show j - (R - r) = yc b c j + r by omega])
        rwa [show j - (R - r) = yc b c j + r by omega] at this⟩) R hR0 le_rfl
    rw [hn'] at key
    exact ⟨fun ⟨_, h⟩ => ⟨hjT, ⟨c, hc, hyT⟩, key.mp h⟩, fun ⟨_, _, h⟩ => ⟨hjS, key.mpr h⟩⟩
  · constructor
    · rintro ⟨h, _⟩; exact absurd h hjS
    · rintro ⟨hT, _, _⟩
      exact absurd (by simpa using hW' 0 (by positivity) (by omega) (by simpa using hT)) hjS

lemma cnt_Wset {b : ℕ} {B : Set ℕ} (hpos : ∀ β ∈ B, 0 < β) (hs : Summable (wM B))
    (C P N : ℕ) : (cnt (Wset b B C P) N : ℝ) ≤ (b ^ C + 1) * (tailM B P * N) := by
  have h1 := cnt_biUnion_le (range (b ^ C + 1))
    (fun k => {j | k ≤ j ∧ j - k ∈ SP B P \ SB B}) N
  have h2 : ∀ k ∈ range (b ^ C + 1),
      (cnt {j | k ≤ j ∧ j - k ∈ SP B P \ SB B} N : ℝ) ≤ tailM B P * N := fun k _ =>
    (by exact_mod_cast cnt_shift_le _ k N : (cnt {j | k ≤ j ∧ j - k ∈ SP B P \ SB B} N : ℝ)
      ≤ cnt (SP B P \ SB B) N).trans (cnt_SP_diff hpos hs P N)
  calc (cnt (Wset b B C P) N : ℝ)
      ≤ ∑ k ∈ range (b ^ C + 1), (cnt {j | k ≤ j ∧ j - k ∈ SP B P \ SB B} N : ℝ) := by
        exact_mod_cast h1
    _ ≤ ∑ _k ∈ range (b ^ C + 1), (tailM B P * N) := sum_le_sum h2
    _ = (b ^ C + 1) * (tailM B P * N) := by simp

lemma Kset_subset_Kt {b c0 m C ℓ t : ℕ} (hℓ : 0 < ℓ) (h : c0 + t * ℓ ≤ C) :
    Kset b c0 m C ⊆ Kt b c0 ℓ m t := by
  intro j hj i hi
  apply hj (c0 + i * ℓ) _ (by omega)
  have := Nat.mul_lt_mul_of_pos_right hi hℓ
  omega

/-- Standing data extracted from the hypotheses. -/
structure Data (b : ℕ) (B : Set ℕ) where
  β0 : ℕ
  hβ0 : β0 ∈ B
  pos : 0 < β0
  m : ℕ
  hm : 0 < m
  hmQ : m ≤ b ^ m
  hhole : ∀ c j, β0 ≤ c → m ∣ j / b ^ c → β0 ∣ yc b c j

noncomputable def mkData {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hne : B.Nonempty)
    (hpos : ∀ β ∈ B, 0 < β) : Data b B where
  β0 := hne.some
  hβ0 := hne.some_mem
  pos := hpos _ hne.some_mem
  m := hne.some / Nat.gcd hne.some (b ^ hne.some)
  hm := beta0_m_pos (hpos _ hne.some_mem)
  hmQ := (Nat.lt_pow_self (by omega)).le
  hhole := fun _ _ hc hd => beta0_hole (hpos _ hne.some_mem) hc hd

/-- Error budget: for every `ε > 0` there are `C`, `P ≥ β₀` with
`#((Wset ∪ Kset) ∩ [0, N)) ≤ εN + K`. -/
lemma budget {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hpos : ∀ β ∈ B, 0 < β) (hs : Summable (wM B))
    (D : Data b B) (ε : ℝ) (hε : 0 < ε) :
    ∃ C P : ℕ, ∃ K : ℝ, D.β0 ≤ P ∧
      ∀ N, (cnt (Wset b B C P ∪ Kset b D.β0 D.m C) N : ℝ) ≤ ε * N + K := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hθ1 : 1 - 1 / (b : ℝ) ^ D.m < 1 := by
    have : (0 : ℝ) < 1 / (b : ℝ) ^ D.m := by positivity
    linarith
  have hθ0 : 0 ≤ 1 - 1 / (b : ℝ) ^ D.m := by
    have : (1 : ℝ) ≤ (b : ℝ) ^ D.m := one_le_pow₀ (by linarith)
    rw [sub_nonneg, div_le_one (by positivity)]; exact this
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (half_pos hε) hθ1
  set C := D.β0 + t * D.m
  -- choose P with (b^C+1) τ_P ≤ ε/2
  have htail := (tendsto_tailM hs).const_mul ((b : ℝ) ^ C + 1)
  rw [mul_zero] at htail
  obtain ⟨P0, hP0⟩ := (htail.eventually (ge_mem_nhds (half_pos hε))).exists_forall_of_atTop
  set P := max P0 D.β0
  refine ⟨C, P, (1 - 1 / (b : ℝ) ^ D.m) ^ t * (b : ℝ) ^ (D.β0 + t * D.m), le_max_right _ _,
    fun N => ?_⟩
  have hW := cnt_Wset (b := b) hpos hs C P N
  have hK : (cnt (Kset b D.β0 D.m C) N : ℝ) ≤
      (1 - 1 / (b : ℝ) ^ D.m) ^ t * (N + (b : ℝ) ^ (D.β0 + t * D.m)) := by
    calc (cnt (Kset b D.β0 D.m C) N : ℝ) ≤ cnt (Kt b D.β0 D.m D.m t) (N + 1) := by
          exact_mod_cast (cnt_mono (Kset_subset_Kt D.hm le_rfl) N).trans (cnt_mono_right _ (by omega))
      _ ≤ _ := cnt_Kt hb D.hm D.hmQ t N
  have hU : (cnt (Wset b B C P ∪ Kset b D.β0 D.m C) N : ℝ) ≤
      cnt (Wset b B C P) N + cnt (Kset b D.β0 D.m C) N := by exact_mod_cast cnt_union_le _ _ N
  have hN : (0 : ℝ) ≤ N := by positivity
  have h1 : ((b : ℝ) ^ C + 1) * (tailM B P * N) ≤ ε / 2 * N := by
    have := hP0 P (le_max_left _ _)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right this hN
  have h2 : (1 - 1 / (b : ℝ) ^ D.m) ^ t * N ≤ ε / 2 * N := mul_le_mul_of_nonneg_right ht.le hN
  push_cast at hW
  nlinarith

/-- **Theorem 6 (thm:main).** Let `b ≥ 2` and `B` a nonempty set of integers `≥ 2` with
`Σ_{β ∈ B} 1/β < ∞`. Then the losing set `𝓛 = 𝓛(b, B)` has a natural density; for every
`ε > 0` there is a periodic set `A'` with `ud(𝓛 ∆ A') ≤ ε`; and `𝓛` has a natural density
inside every arithmetic progression `{r + q i : i ∈ ℕ}`. -/
theorem theorem_density {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hB : ∀ β ∈ B, 2 ≤ β)
    (hne : B.Nonempty) (hs : Summable (fun β : B => (1 : ℝ) / β)) :
    (∃ d, HasDens (LG b B) d) ∧
    (∀ ε > (0 : ℝ), ∃ (A' : Set ℕ) (p : ℕ), 0 < p ∧ IsPeriod A' p ∧
      UDensLE (symmDiff (LG b B) A') ε) ∧
    (∀ q r : ℕ, 0 < q → ∃ d, HasDens (LG b B ∩ {n | ∃ i, n = r + q * i}) d) := by
  have hpos : ∀ β ∈ B, 0 < β := fun β hβ => by have := hB β hβ; omega
  have hs' : Summable (wM B) := by
    rw [wM, ← summable_subtype_iff_indicator]; exact hs
  set D := mkData hb hne hpos
  -- for every ε: an approximant with period p and an exceptional set
  have approx : ∀ ε > (0 : ℝ), ∃ (A' E : Set ℕ) (p : ℕ) (K : ℝ), 0 < p ∧ IsPeriod A' p ∧
      (∀ n, n ∉ E → (n ∈ LG b B ↔ n ∈ A')) ∧ ∀ N, (cnt E N : ℝ) ≤ ε * N + K := by
    intro ε hε
    obtain ⟨C, P, K, hP, hK⟩ := budget hb hpos hs' D ε hε
    refine ⟨Acp b B C P, Wset b B C P ∪ Kset b D.β0 D.m C, b ^ C * P.factorial, K,
      by positivity, Acp_periodic hb D.hβ0 hP
        (fun β hβ hβP => dvd_mul_of_dvd_right (dvd_factorial_of_le hpos P β hβ hβP) _)
        (dvd_mul_right _ _),
      LG_agree hb D.hβ0 hP D.hhole, hK⟩
  refine ⟨hasDens_of_approx approx, fun ε hε => ?_, fun q r hq => ?_⟩
  · obtain ⟨A', E, p, K, hp, hA', hag, hE⟩ := approx ε hε
    refine ⟨A', p, hp, hA', ?_⟩
    apply udensLE_of_bound (K := K)
    intro N
    exact (by exact_mod_cast cnt_symmDiff_le_of_agree hag N :
      (cnt (symmDiff (LG b B) A') N : ℝ) ≤ cnt E N).trans (hE N)
  · -- first the residue class `n ≡ r (mod q)`, then the progression itself
    have hres : ∃ d, HasDens (LG b B ∩ {n | n % q = r % q}) d := by
      apply hasDens_of_approx
      intro ε hε
      obtain ⟨A', E, p, K, hp, hA', hag, hE⟩ := approx ε hε
      refine ⟨A' ∩ {n | n % q = r % q}, E, q * p, K, by positivity, ?_, ?_, hE⟩
      · have hA'q : ∀ k, IsPeriod A' (k * p) := by
          intro k n
          induction k with
          | zero => simp
          | succ k ih =>
            rw [show n + (k + 1) * p = (n + k * p) + p by ring, hA']
            exact ih
        intro n
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hA'q q n, show (n + q * p) % q = n % q by
          rw [Nat.add_mul_mod_self_left]]
      · intro n hn
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
        rw [hag n hn]
    obtain ⟨d, hd⟩ := hres
    refine ⟨d, hasDens_of_agree_ge r hd fun n hn => ?_⟩
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine and_congr_right fun _ => ?_
    constructor
    · rintro ⟨i, rfl⟩; rw [Nat.add_mul_mod_self_left]
    · intro h
      have : q ∣ n - r := by
        have := (Nat.modEq_iff_dvd' hn).mp h.symm
        exact this
      obtain ⟨i, hi⟩ := this
      exact ⟨i, by omega⟩

end GameD.Gen
