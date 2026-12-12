import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction
import Schauder.Geometry.Link.Spectral.LinkHighHilbertBasis

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem sum_sq_value_coeff_le_norm_sq_linkSobolev
    {l d s : ℕ} {Γ : Set (Vec d)} {ι : Type*}
    (A : LinkAtlas l Γ) {b : ι → LinkJetL2 A 0}
    (hb : Orthonormal ℝ b) (J : Finset ι) (u : LinkSobolev A s) :
    (∑ i ∈ J, ‖⟪b i, lowerLinkJet A (Nat.zero_le s) u⟫_ℝ‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let x := lowerLinkJet A (Nat.zero_le s) u
  have hbessel : (∑ i ∈ J, ‖⟪b i, x⟫_ℝ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using hb.sum_inner_products_le x
  have hnorm : ‖x‖ ≤ ‖u‖ := by
    dsimp [x]
    rw [← restrictLinkJetCLM_eq_lowerLinkJet A (Nat.zero_le s) u]
    exact norm_restrictLinkJetCLM_apply_le A (Nat.zero_le s) u.val
  calc
    (∑ i ∈ J, ‖⟪b i, lowerLinkJet A (Nat.zero_le s) u⟫_ℝ‖ ^ 2) ≤ ‖x‖ ^ 2 := by
      simpa only [x] using hbessel
    _ ≤ ‖u‖ ^ 2 := (sq_le_sq₀ (norm_nonneg x) (norm_nonneg u)).2 hnorm

end Schauder
