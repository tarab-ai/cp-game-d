/-
Game J over an arbitrary position set — Lemma B and the hole cut.

Source: 178-hole-cut-general-theorem.md:7–11 (Lemma B, "Hole cut"), base b = 4.
Lemma B: with y = 4^c·⌊j/4^c⌋, every move from x ∈ (y, j] lands at or above y, and
the move 4^a from x is legal iff 4^a ∣ (x − y) and the landing point is a position.
Hole cut: if y is not a position, (y, j] is a closed subgame, so the outcome of j
depends only on the position set on (y, j] and on j − y.
Formalised here in the two-set form used later: two position sets T, T' and two
cut points y, y' (both multiples of 4^c, both holes) that agree on the windows
(y, y + R] and (y', y' + R] give the same outcomes there.
Authorship: Claude (Anthropic).
-/
import GameD.Count

namespace GameD

/-- Lemma B + hole cut, move form: from `y + r` with `0 < r < 4^c`, `4^c ∣ y`,
`y ∉ T`, the moves are exactly to `y + s` with `0 < s`, `s + 4^a = r`, `4^a ∣ r`,
`y + s ∈ T`. -/
lemma jmove_local {T : Set ℕ} {y c r i : ℕ} (hy : 4 ^ c ∣ y) (hyT : y ∉ T) (hr0 : 0 < r)
    (hr : r < 4 ^ c) :
    JMoveT T (y + r) i ↔ ∃ s a, 0 < s ∧ i = y + s ∧ s + 4 ^ a = r ∧ 4 ^ a ∣ r ∧ y + s ∈ T := by
  constructor
  · rintro ⟨a, hdvd, hsum, hiT⟩
    have hac : a < c := by
      by_contra hca
      push Not at hca
      have h1 : 4 ^ c ∣ y + r := dvd_trans (pow_dvd_pow 4 hca) hdvd
      have h2 : 4 ^ c ∣ r := (Nat.dvd_add_right hy).mp h1
      have := Nat.le_of_dvd hr0 h2
      omega
    have hay : 4 ^ a ∣ y := dvd_trans (pow_dvd_pow 4 hac.le) hy
    have har : 4 ^ a ∣ r := (Nat.dvd_add_right hay).mp hdvd
    have hle : 4 ^ a ≤ r := Nat.le_of_dvd hr0 har
    have hne : 4 ^ a ≠ r := by
      intro h
      apply hyT
      have : i = y := by omega
      rw [← this]; exact hiT
    refine ⟨r - 4 ^ a, a, by omega, by omega, by omega, har, ?_⟩
    have : i = y + (r - 4 ^ a) := by omega
    rw [← this]; exact hiT
  · rintro ⟨s, a, hs0, rfl, hsum, har, hsT⟩
    have hle : 4 ^ a < 4 ^ c := by omega
    have hac : a < c := (Nat.pow_lt_pow_iff_right (by norm_num)).mp hle
    have hay : 4 ^ a ∣ y := dvd_trans (pow_dvd_pow 4 hac.le) hy
    exact ⟨a, dvd_add hay har, by omega, hsT⟩

/-- The losing recursion in local coordinates. -/
lemma jlose_local {T : Set ℕ} {y c r : ℕ} (hy : 4 ^ c ∣ y) (hyT : y ∉ T) (hr0 : 0 < r)
    (hr : r < 4 ^ c) :
    JLoseT T (y + r) ↔
      ∀ s a, 0 < s → s + 4 ^ a = r → 4 ^ a ∣ r → y + s ∈ T → ¬ JLoseT T (y + s) := by
  unfold JLoseT
  rw [lose_iff]
  constructor
  · intro h s a hs0 hsum har hsT
    exact h (y + s) (by omega) ((jmove_local hy hyT hr0 hr).mpr ⟨s, a, hs0, rfl, hsum, har, hsT⟩)
  · intro h m _ hm
    obtain ⟨s, a, hs0, rfl, hsum, har, hsT⟩ := (jmove_local hy hyT hr0 hr).mp hm
    exact h s a hs0 hsum har hsT

/-- **Hole cut** (178:9–11), two-set form. -/
theorem hole_cut {T T' : Set ℕ} {y y' c R : ℕ} (hy : 4 ^ c ∣ y) (hy' : 4 ^ c ∣ y')
    (hyT : y ∉ T) (hyT' : y' ∉ T') (hR : R < 4 ^ c)
    (hagree : ∀ r, 0 < r → r ≤ R → (y + r ∈ T ↔ y' + r ∈ T')) :
    ∀ r, 0 < r → r ≤ R → (JLoseT T (y + r) ↔ JLoseT T' (y' + r)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro hr0 hrR
  rw [jlose_local hy hyT hr0 (by omega), jlose_local hy' hyT' hr0 (by omega)]
  refine forall_congr' fun s => forall_congr' fun a => ?_
  refine imp_congr_right fun hs0 => imp_congr_right fun hsum => imp_congr_right fun _ => ?_
  have hsr : s < r := by have : 0 < 4 ^ a := by positivity
                         omega
  rw [hagree s hs0 (by omega), ih s hsr hs0 (by omega)]

end GameD
