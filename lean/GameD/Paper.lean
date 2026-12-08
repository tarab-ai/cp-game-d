/-
Game D — index: every numbered statement of the paper, with the Lean theorem that
proves it. Statement labels refer to `paper/paper.tex` (theorem counter is global:
Theorem 1, Theorem 2, Definition 3, …).
Authorship: Claude (Anthropic).
-/
import GameD.Examples

namespace GameD

open Filter Topology

/-- Section 7: if the elements of `B` are pairwise coprime (all `≥ 2`, `Σ 1/β < ∞`), then
`d(S(B)) = ∏_{β ∈ B} (1 - 1/β)`, the product being the limit of the partial products over
`β ≤ P`. -/
theorem coprime_density {B : Set ℕ} (hB : ∀ β ∈ B, 2 ≤ β) (hcop : B.Pairwise Nat.Coprime)
    (hs : Summable (fun β : B => (1 : ℝ) / β)) :
    ∃ d, HasDens (Gen.SB B) d ∧
      Tendsto (fun P => ∏ β ∈ Gen.BP B P, (1 - 1 / (β : ℝ))) atTop (𝓝 d) := by
  have hpos : ∀ β ∈ B, 0 < β := fun β hβ => by have := hB β hβ; omega
  have hs' : Summable (wM B) := by
    rw [wM, ← summable_subtype_iff_indicator]; exact hs
  obtain ⟨d, hd, hclose⟩ := sieve_density B 1 hcop hpos (fun β hβ => hpos β hβ) hs'
  have hSB : Gen.SB B = Xsv B 1 := by
    ext n
    simp only [Gen.SB, Xsv, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hn, h⟩
      exact ⟨hn, fun β hβ => Nat.pos_of_ne_zero fun h0 => h β hβ (Nat.dvd_of_mod_eq_zero h0)⟩
    · rintro ⟨hn, h⟩
      exact ⟨hn, fun β hβ hd => by have := h β hβ; rw [Nat.mod_eq_zero_of_dvd hd] at this; omega⟩
  refine ⟨d, hSB ▸ hd, ?_⟩
  have ht := tendsto_tailM hs'
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero (fun _ => norm_nonneg _) _ ht
  intro P
  have := hclose P (Gen.BP B P) (fun β hβ => (Gen.mem_BP.mp hβ).1)
    (fun β hβ hβP => Gen.mem_BP.mpr ⟨hβ, hβP⟩)
  rw [Real.norm_eq_abs, abs_sub_comm]
  simpa using this

/-- In the notation of Proposition 8, the constant of Theorem 1 is `λ = λ₄`. -/
theorem lam_eq_lam4 {d : ℝ} : HasDens LJ d ↔ HasDens (Gen.LG 4 OddPSq) d := by
  rw [Gen.LJ_eq_LG]

end GameD
