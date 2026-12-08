/-
The games Γ(b, B) of the paper (Definition 5), Lemma 10 (lem:B) (no move jumps over a
truncation) and Lemma 11 (lem:hole) (a hole is a wall), for arbitrary b ≥ 2 and B.
Authorship: Claude (Anthropic).
-/
import GameD.Value.DValue

namespace GameD.Gen

open Finset Filter Topology

/-- `S(B) = {n ≥ 1 : β ∤ n for every β ∈ B}`. -/
def SB (B : Set ℕ) : Set ℕ := {n | 0 < n ∧ ∀ β ∈ B, ¬ β ∣ n}

/-- A move of `Γ(b, ·)` on a position set `T`: subtract `b^a` with `b^a ∣ j`, landing in `T`. -/
def GMove (b : ℕ) (T : Set ℕ) (j i : ℕ) : Prop := ∃ a, b ^ a ∣ j ∧ i + b ^ a = j ∧ i ∈ T

/-- Losing positions of `Γ(b, ·)` played on `T` (meaningful for `j ∈ T`). -/
def GLose (b : ℕ) (T : Set ℕ) : ℕ → Prop := Lose (GMove b T)

/-- `𝓛(b, B)`: the losing positions of `Γ(b, B)`. -/
def LG (b : ℕ) (B : Set ℕ) : Set ℕ := {j | j ∈ SB B ∧ GLose b (SB B) j}

/-- Truncation `y_c(j) = b^c ⌊j / b^c⌋`. -/
def yc (b c j : ℕ) : ℕ := b ^ c * (j / b ^ c)

lemma yc_add_mod (b c j : ℕ) : yc b c j + j % b ^ c = j := Nat.div_add_mod j (b ^ c)

/-- **Lemma 10 (lem:B).** If `b^c ∣ y` and `y < x < y + b^c`, then for every `a`:
`b^a ∣ x ↔ a < c ∧ b^a ∣ x - y`, and in that case `x - b^a ≥ y`. -/
theorem lemma_B {b c y x : ℕ} (hb : 2 ≤ b) (hy : b ^ c ∣ y) (h1 : y < x) (h2 : x < y + b ^ c)
    (a : ℕ) : (b ^ a ∣ x ↔ a < c ∧ b ^ a ∣ x - y) ∧ (b ^ a ∣ x → y ≤ x - b ^ a) := by
  have hxy : x = y + (x - y) := by omega
  have key : b ^ a ∣ x ↔ a < c ∧ b ^ a ∣ x - y := by
    constructor
    · intro hd
      have hac : a < c := by
        by_contra hca
        push Not at hca
        have h3 : b ^ c ∣ x := dvd_trans (pow_dvd_pow b hca) hd
        rw [hxy] at h3
        have h4 : b ^ c ∣ x - y := (Nat.dvd_add_right hy).mp h3
        have := Nat.le_of_dvd (by omega) h4
        omega
      refine ⟨hac, ?_⟩
      have hay : b ^ a ∣ y := dvd_trans (pow_dvd_pow b hac.le) hy
      rw [hxy] at hd
      exact (Nat.dvd_add_right hay).mp hd
    · rintro ⟨hac, hd⟩
      have hay : b ^ a ∣ y := dvd_trans (pow_dvd_pow b hac.le) hy
      rw [hxy]; exact dvd_add hay hd
  refine ⟨key, fun hd => ?_⟩
  have := Nat.le_of_dvd (by omega) (key.mp hd).2
  omega

/-- Moves from `y + r` (`0 < r < b^c`, `b^c ∣ y`, `y ∉ T`) in local coordinates. -/
lemma gmove_local {b : ℕ} (hb : 2 ≤ b) {T : Set ℕ} {y c r i : ℕ} (hy : b ^ c ∣ y) (hyT : y ∉ T)
    (hr0 : 0 < r) (hr : r < b ^ c) :
    GMove b T (y + r) i ↔ ∃ s a, 0 < s ∧ i = y + s ∧ s + b ^ a = r ∧ b ^ a ∣ r ∧ y + s ∈ T := by
  constructor
  · rintro ⟨a, hdvd, hsum, hiT⟩
    have hB := (lemma_B hb hy (by omega : y < y + r) (by omega) a).1.mp hdvd
    rw [show y + r - y = r by omega] at hB
    have hle : b ^ a ≤ r := Nat.le_of_dvd hr0 hB.2
    have hne : b ^ a ≠ r := by
      intro h
      apply hyT
      have : i = y := by omega
      rw [← this]; exact hiT
    refine ⟨r - b ^ a, a, by omega, by omega, by omega, hB.2, ?_⟩
    have : i = y + (r - b ^ a) := by omega
    rw [← this]; exact hiT
  · rintro ⟨s, a, hs0, rfl, hsum, har, hsT⟩
    have hpa : 0 < b ^ a := by positivity
    have hle : b ^ a < b ^ c := by omega
    have hac : a < c := (Nat.pow_lt_pow_iff_right (by omega)).mp hle
    have hay : b ^ a ∣ y := dvd_trans (pow_dvd_pow b hac.le) hy
    exact ⟨a, dvd_add hay har, by omega, hsT⟩

lemma glose_local {b : ℕ} (hb : 2 ≤ b) {T : Set ℕ} {y c r : ℕ} (hy : b ^ c ∣ y) (hyT : y ∉ T)
    (hr0 : 0 < r) (hr : r < b ^ c) :
    GLose b T (y + r) ↔
      ∀ s a, 0 < s → s + b ^ a = r → b ^ a ∣ r → y + s ∈ T → ¬ GLose b T (y + s) := by
  unfold GLose
  rw [lose_iff]
  constructor
  · intro h s a hs0 hsum har hsT
    have hpa : 0 < b ^ a := by positivity
    exact h (y + s) (by omega)
      ((gmove_local hb hy hyT hr0 hr).mpr ⟨s, a, hs0, rfl, hsum, har, hsT⟩)
  · intro h m _ hm
    obtain ⟨s, a, hs0, rfl, hsum, har, hsT⟩ := (gmove_local hb hy hyT hr0 hr).mp hm
    exact h s a hs0 hsum har hsT

/-- **Lemma 11 (lem:hole) (a hole is a wall)**, in a two-set form: position sets `T`, `T'`, cut
points `y`, `y'` (multiples of `b^c`, holes of `T`, `T'`), patterns agreeing on
`(y, y + R]` and `(y', y' + R]` with `R < b^c`: then outcomes agree there. -/
theorem hole_wall {b : ℕ} (hb : 2 ≤ b) {T T' : Set ℕ} {y y' c R : ℕ} (hy : b ^ c ∣ y)
    (hy' : b ^ c ∣ y') (hyT : y ∉ T) (hyT' : y' ∉ T') (hR : R < b ^ c)
    (hagree : ∀ r, 0 < r → r ≤ R → (y + r ∈ T ↔ y' + r ∈ T')) :
    ∀ r, 0 < r → r ≤ R → (GLose b T (y + r) ↔ GLose b T' (y' + r)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr0 hrR
  rw [glose_local hb hy hyT hr0 (by omega), glose_local hb hy' hyT' hr0 (by omega)]
  refine forall_congr' fun s => forall_congr' fun a => ?_
  refine imp_congr_right fun hs0 => imp_congr_right fun hsum => imp_congr_right fun _ => ?_
  have hsr : s < r := by
    have : 0 < b ^ a := by positivity
    omega
  rw [hagree s hs0 (by omega), ih s hsr hs0 (by omega)]

/-- **Lemma 11 (lem:hole)**, as stated in the paper (one position set `S = S(B)`). -/
theorem lemma_hole {b : ℕ} (hb : 2 ≤ b) (B : Set ℕ) {y y' c R : ℕ} (hy : b ^ c ∣ y)
    (hy' : b ^ c ∣ y') (hyS : y ∉ SB B) (hyS' : y' ∉ SB B) (hR1 : 1 ≤ R) (hR : R < b ^ c)
    (hagree : ∀ r, 1 ≤ r → r ≤ R → (y + r ∈ SB B ↔ y' + r ∈ SB B)) :
    ∀ r, 1 ≤ r → r ≤ R → y + r ∈ SB B → (y + r ∈ LG b B ↔ y' + r ∈ LG b B) := by
  intro r hr1 hrR hyr
  have h := hole_wall hb hy hy' hyS hyS' hR hagree r hr1 hrR
  simp only [LG, Set.mem_ofPred_eq]
  exact ⟨fun ⟨_, hl⟩ => ⟨(hagree r hr1 hrR).mp hyr, h.mp hl⟩, fun ⟨_, hl⟩ => ⟨hyr, h.mpr hl⟩⟩

end GameD.Gen
