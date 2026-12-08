/-
Lemma 12 (lem:C) of the paper (holes at truncations are frequent), for general b ≥ 2 and B.
Proof as in the paper: fix β₀ ∈ B, write β₀ = g·m with g = gcd(β₀, b^β₀); then
g ∣ b^c for c ≥ c₀ := β₀, so m ∣ ⌊j/b^c⌋ makes y_c(j) a hole; with ℓ := m and
Q := b^ℓ > m, each block of ℓ digits has a chance ≥ 1/Q to produce a hole.
(The paper takes c₀ minimal with g ∣ b^{c₀} and ℓ minimal with b^ℓ ≥ m; the lemma
only asserts existence, and these larger choices make the proof shorter.)
Authorship: Claude (Anthropic).
-/
import GameD.Gen.Basic

namespace GameD.Gen

open Finset Filter Topology

lemma cnt_div_preimage (X : Set ℕ) {k : ℕ} (hk : 0 < k) (M : ℕ) :
    cnt {j | j / k ∈ X} (k * M) = k * cnt X M := by
  induction M with
  | zero => simp [cnt]
  | succ M ih =>
    rw [show k * (M + 1) = k * M + k by ring, cnt_add, ih, cnt_add, mul_add]
    congr 1
    simp only [range_one, sum_singleton, add_zero]
    have : ∀ x ∈ range k, ({j | j / k ∈ X} : Set ℕ).indicator (fun _ => 1) (k * M + x) =
        X.indicator (fun _ => 1) M := by
      intro x hx
      rw [mem_range] at hx
      have e : (k * M + x) / k = M := by
        rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hx, add_zero]
      by_cases hM : M ∈ X
      · have : k * M + x ∈ {j | j / k ∈ X} := by simp only [Set.mem_ofPred_eq, e]; exact hM
        simp [hM, this]
      · have : k * M + x ∉ {j | j / k ∈ X} := by simp only [Set.mem_ofPred_eq, e]; exact hM
        simp [hM, this]
    rw [sum_congr rfl this, sum_const, card_range, smul_eq_mul]

/-- `u` such that `m ∤ ⌊u / Q^i⌋` for all `i < t`. -/
def GQ (Q m t : ℕ) : Set ℕ := {u | ∀ i < t, ¬ m ∣ u / Q ^ i}

lemma mem_GQ_succ {Q m t u : ℕ} (h : u ∈ GQ Q m (t + 1)) : ¬ m ∣ u ∧ u / Q ∈ GQ Q m t := by
  refine ⟨by simpa using h 0 (by omega), fun i hi => ?_⟩
  have := h (i + 1) (by omega)
  rwa [Nat.div_div_eq_div_mul, ← pow_succ']

lemma blockQ_le {Q m : ℕ} (hm : 0 < m) (hmQ : m ≤ Q) (t M : ℕ) :
    ∑ s ∈ range Q, (GQ Q m (t + 1)).indicator (fun _ => (1 : ℕ)) (Q * M + s)
      ≤ (Q - 1) * (GQ Q m t).indicator (fun _ => (1 : ℕ)) M := by
  by_cases hM : M ∈ GQ Q m t
  · rw [Set.indicator_of_mem hM]
    set s0 := (m - (Q * M) % m) % m with hs0
    have hs0m : s0 < m := Nat.mod_lt _ hm
    have hs0lt : s0 ∈ range Q := by rw [mem_range]; omega
    have hdvd : m ∣ Q * M + s0 := by
      apply Nat.dvd_of_mod_eq_zero
      have h1 : (Q * M) % m < m := Nat.mod_lt _ hm
      rw [Nat.add_mod, hs0, Nat.mod_mod]
      rcases Nat.eq_zero_or_pos ((Q * M) % m) with h0 | h0
      · rw [h0]; simp
      · rw [Nat.mod_eq_of_lt (by omega : m - Q * M % m < m)]
        rw [show Q * M % m + (m - Q * M % m) = m by omega, Nat.mod_self]
    rw [← add_sum_erase _ _ hs0lt]
    have hz : (GQ Q m (t + 1)).indicator (fun _ => (1 : ℕ)) (Q * M + s0) = 0 := by
      apply Set.indicator_of_notMem
      intro hmem
      exact (mem_GQ_succ hmem).1 hdvd
    rw [hz, zero_add]
    calc ∑ x ∈ (range Q).erase s0, (GQ Q m (t + 1)).indicator (fun _ => (1 : ℕ)) (Q * M + x)
        ≤ ∑ _x ∈ (range Q).erase s0, 1 := sum_le_sum fun x _ => ind_le_one _ _
      _ = Q - 1 := by rw [sum_const, card_erase_of_mem hs0lt]; simp
      _ = (Q - 1) * 1 := by ring
  · rw [Set.indicator_of_notMem hM, mul_zero, Nat.le_zero]
    apply sum_eq_zero
    intro s hs
    apply Set.indicator_of_notMem
    intro hmem
    apply hM
    have := (mem_GQ_succ hmem).2
    rw [mem_range] at hs
    have hQ : 0 < Q := by omega
    have e : (Q * M + s) / Q = M := by
      rw [Nat.mul_add_div hQ, Nat.div_eq_of_lt hs, add_zero]
    rwa [e] at this

lemma cnt_GQ_succ {Q m : ℕ} (hm : 0 < m) (hmQ : m ≤ Q) (t M : ℕ) :
    cnt (GQ Q m (t + 1)) (Q * M) ≤ (Q - 1) * cnt (GQ Q m t) M := by
  induction M with
  | zero => simp [cnt]
  | succ M ih =>
    rw [show Q * (M + 1) = Q * M + Q by ring, cnt_add, cnt_add]
    have := blockQ_le hm hmQ t M
    simp only [range_one, sum_singleton, add_zero]
    rw [mul_add]
    omega

lemma cnt_GQ_pow {Q m : ℕ} (hm : 0 < m) (hmQ : m ≤ Q) (t M : ℕ) :
    cnt (GQ Q m t) (Q ^ t * M) ≤ (Q - 1) ^ t * M := by
  induction t generalizing M with
  | zero => simpa using cnt_le (GQ Q m 0) M
  | succ t ih =>
    rw [pow_succ', mul_assoc]
    calc cnt (GQ Q m (t + 1)) (Q * (Q ^ t * M)) ≤ (Q - 1) * cnt (GQ Q m t) (Q ^ t * M) :=
          cnt_GQ_succ hm hmQ t _
      _ ≤ (Q - 1) * ((Q - 1) ^ t * M) := Nat.mul_le_mul_left _ (ih M)
      _ = (Q - 1) ^ (t + 1) * M := by ring

/-- `j` with `m ∤ ⌊j / b^(c₀ + iℓ)⌋` for all `i < t`. -/
def Kt (b c0 ℓ m t : ℕ) : Set ℕ := {j | ∀ i < t, ¬ m ∣ j / b ^ (c0 + i * ℓ)}

lemma Kt_eq (b c0 ℓ m t : ℕ) : Kt b c0 ℓ m t = {j | j / b ^ c0 ∈ GQ (b ^ ℓ) m t} := by
  ext j
  simp only [Kt, GQ, Set.mem_ofPred_eq]
  refine forall_congr' fun i => imp_congr_right fun _ => ?_
  rw [Nat.div_div_eq_div_mul, ← pow_mul, ← pow_add, mul_comm ℓ i]

/-- Counting bound for `Kt`, real form: `#(Kt ∩ [0, N)) ≤ θ^t (N + b^(c₀+tℓ))`,
`θ = 1 - b^{-ℓ}`. -/
lemma cnt_Kt {b c0 ℓ m : ℕ} (hb : 2 ≤ b) (hm : 0 < m) (hmQ : m ≤ b ^ ℓ) (t N : ℕ) :
    (cnt (Kt b c0 ℓ m t) (N + 1) : ℝ) ≤ (1 - 1 / (b : ℝ) ^ ℓ) ^ t * (N + b ^ (c0 + t * ℓ)) := by
  set Q := b ^ ℓ with hQ
  set L := b ^ (c0 + t * ℓ) with hL
  have hQpos : 0 < Q := by positivity
  have hLpos : 0 < L := by positivity
  have hLe : L = b ^ c0 * Q ^ t := by rw [hL, hQ, ← pow_mul, pow_add, mul_comm ℓ t]
  set M := N / L + 1
  have hNM : N + 1 ≤ L * M := by
    have := Nat.lt_mul_div_succ N hLpos
    simp only [M]; omega
  have h1 : cnt (Kt b c0 ℓ m t) (N + 1) ≤ b ^ c0 * ((Q - 1) ^ t * M) := by
    calc cnt (Kt b c0 ℓ m t) (N + 1) ≤ cnt (Kt b c0 ℓ m t) (L * M) := cnt_mono_right _ hNM
      _ = cnt {j | j / b ^ c0 ∈ GQ Q m t} (b ^ c0 * (Q ^ t * M)) := by
          rw [Kt_eq, hLe, mul_assoc]
      _ = b ^ c0 * cnt (GQ Q m t) (Q ^ t * M) := cnt_div_preimage _ (by positivity) _
      _ ≤ b ^ c0 * ((Q - 1) ^ t * M) := Nat.mul_le_mul_left _ (cnt_GQ_pow hm hmQ t M)
  have hQR : (1 : ℝ) ≤ Q := by exact_mod_cast hQpos
  have hθ : (1 - 1 / (b : ℝ) ^ ℓ) = ((Q - 1 : ℕ) : ℝ) / Q := by
    rw [Nat.cast_sub (by omega)]; simp only [hQ]; push_cast; field_simp
  have hLR : (L : ℝ) = (b : ℝ) ^ c0 * (Q : ℝ) ^ t := by rw [hLe]; push_cast; ring
  have hLM : (L : ℝ) * M ≤ N + L := by
    have : L * (N / L) ≤ N := Nat.mul_div_le N L
    have : (L : ℝ) * ((N / L : ℕ) : ℝ) ≤ N := by exact_mod_cast this
    simp only [M]; push_cast; nlinarith
  have hθ0 : (0 : ℝ) ≤ ((Q - 1 : ℕ) : ℝ) / Q := by positivity
  calc (cnt (Kt b c0 ℓ m t) (N + 1) : ℝ) ≤ ((b ^ c0 * ((Q - 1) ^ t * M) : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = (((Q - 1 : ℕ) : ℝ) / Q) ^ t * (L * M) := by
        rw [hLR, div_pow]; push_cast; field_simp
    _ ≤ (((Q - 1 : ℕ) : ℝ) / Q) ^ t * (N + L) :=
        mul_le_mul_of_nonneg_left hLM (pow_nonneg hθ0 t)
    _ = _ := by rw [hθ, hL]; push_cast; ring

/-- Data attached to an element `β₀ ∈ B`: `m = β₀ / gcd(β₀, b^β₀)`. If `c ≥ β₀` and
`m ∣ ⌊j / b^c⌋`, then `β₀ ∣ y_c(j)`. -/
lemma beta0_hole {b β0 c j : ℕ} (hβ : 0 < β0) (hc : β0 ≤ c)
    (h : β0 / Nat.gcd β0 (b ^ β0) ∣ j / b ^ c) : β0 ∣ yc b c j := by
  set g := Nat.gcd β0 (b ^ β0)
  have hg : g ∣ b ^ c := dvd_trans (Nat.gcd_dvd_right _ _) (pow_dvd_pow b hc)
  have e : β0 = g * (β0 / g) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  rw [e]
  exact mul_dvd_mul hg h

lemma beta0_m_pos {b β0 : ℕ} (hβ : 0 < β0) : 0 < β0 / Nat.gcd β0 (b ^ β0) :=
  Nat.div_pos (Nat.le_of_dvd hβ (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hβ)

/-- `N_C`: positive `j` none of whose truncations `y_1(j), …, y_C(j)` is a hole. -/
def NC (b : ℕ) (B : Set ℕ) (C : ℕ) : Set ℕ :=
  {j | 0 < j ∧ ∀ c, 1 ≤ c → c ≤ C → yc b c j ∈ SB B}

/-- Lemma 12 (lem:C) with explicit parameters: if `m ∣ ⌊j/b^c⌋` (`c ≥ c₀`) always makes
`y_c(j)` a hole, and `m ≤ b^ℓ`, then `N_C(x) ≤ θ^t (x + b^(c₀+tℓ))`, `θ = 1 - b^{-ℓ}`,
for `t ≥ 1`, `C ≥ c₀ + (t-1)ℓ`. -/
theorem lemma_C_explicit {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} {c0 ℓ m : ℕ} (hc0 : 1 ≤ c0)
    (hm : 0 < m) (hmQ : m ≤ b ^ ℓ)
    (hhole : ∀ c j, c0 ≤ c → m ∣ j / b ^ c → yc b c j ∉ SB B) :
    ∀ t, 1 ≤ t → ∀ C, c0 + (t - 1) * ℓ ≤ C → ∀ x : ℕ,
      (cnt (NC b B C) (x + 1) : ℝ) ≤ (1 - 1 / (b : ℝ) ^ ℓ) ^ t * (x + (b : ℝ) ^ (c0 + t * ℓ)) := by
  intro t ht C hC x
  have hsub : NC b B C ⊆ Kt b c0 ℓ m t := by
    rintro j ⟨_, hj⟩ i hi hd
    have hc1 : 1 ≤ c0 + i * ℓ := by omega
    have hcC : c0 + i * ℓ ≤ C := by
      have : i * ℓ ≤ (t - 1) * ℓ := Nat.mul_le_mul_right _ (by omega)
      omega
    exact hhole _ j (by omega) hd (hj _ hc1 hcC)
  calc (cnt (NC b B C) (x + 1) : ℝ) ≤ cnt (Kt b c0 ℓ m t) (x + 1) := by
        exact_mod_cast cnt_mono hsub _
    _ ≤ _ := cnt_Kt hb hm hmQ t x

/-- **Lemma 12 (lem:C).** There are `c₀ ≥ 1`, `ℓ ≥ 1` and `θ < 1` such that for all `t ≥ 1`,
`C ≥ c₀ + (t-1)ℓ` and `x ≥ 1`: `N_C(x) ≤ θ^t (x + b^(c₀+tℓ))`. -/
theorem lemma_C {b : ℕ} (hb : 2 ≤ b) {B : Set ℕ} (hB : ∃ β ∈ B, 0 < β) :
    ∃ (c0 ℓ : ℕ) (θ : ℝ), 1 ≤ c0 ∧ 1 ≤ ℓ ∧ 0 ≤ θ ∧ θ < 1 ∧
      ∀ t, 1 ≤ t → ∀ C, c0 + (t - 1) * ℓ ≤ C → ∀ x, 1 ≤ x →
        (cnt (NC b B C) (x + 1) : ℝ) ≤ θ ^ t * (x + (b : ℝ) ^ (c0 + t * ℓ)) := by
  obtain ⟨β0, hβB, hβ⟩ := hB
  set m := β0 / Nat.gcd β0 (b ^ β0)
  have hm : 0 < m := beta0_m_pos hβ
  have hmQ : m ≤ b ^ m := (Nat.lt_pow_self (by omega)).le
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  refine ⟨β0, m, 1 - 1 / (b : ℝ) ^ m, hβ, hm, ?_, ?_, ?_⟩
  · have : (1 : ℝ) ≤ (b : ℝ) ^ m := one_le_pow₀ (by linarith)
    rw [sub_nonneg, div_le_one (by positivity)]; exact this
  · have : (0 : ℝ) < 1 / (b : ℝ) ^ m := by positivity
    linarith
  intro t ht C hC x _
  exact lemma_C_explicit hb hβ hm hmQ
    (fun c j hc hd hS => hS.2 β0 hβB (beta0_hole hβ hc hd)) t ht C hC x

end GameD.Gen
