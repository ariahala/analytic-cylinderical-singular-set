import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms
import Schauder.Estimates.FixedDomain.Minimal.MinimalConeBlocks
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric

/-! Passage from the normalized high-mode jets to the full mixed norm. -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENNReal NNReal

variable {l d n s : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1000000 in
/-- The higher angular lifts of the normalized high-mode jets provide exact
conical tensor witnesses and a bound on all eight mixed norms. -/
theorem exists_cylMinimalXOn_le_of_normalized_jets_with_hessian
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) {R S : ℝ} (hRS : R ≤ S)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (Q : Point n → LinkSobolev A (s + 2))
    (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (hz : ContDiffOn ℝ 2 (fun x => x.1⁻¹ • zH x) (cylinder n S))
    (hQ : ∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (p.1⁻¹ • zH p))
    (hW : ∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
      (W p) (rCylGradient (fun x => x.1⁻¹ • zH x) p))
    {B : ℝ≥0∞}
    (hB : cylHolder α R Q + cylHolder α R W + cylHolder α R (rSqCylHessian (fun x => x.1⁻¹ • zH x)) +
      cylHolder α R (cylGradient z0) + cylHolder α R (weightedHessian z0) +
      cylHolder α R z1 + cylHolder α R (rCylGradient z1) + cylHolder α R (rSqCylHessian z1) ≤ B) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R,
        has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) ∧
      (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) ∧
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H ≤ ((d : ℝ≥0∞) + 5) * B := by
  let q := fun x : Point n => x.1⁻¹ • zH x
  have hzq : EqOn zH (fun x => x.1 • q x) (cylinder n S) := by
    intro p hp
    change zH p = p.1 • (p.1⁻¹ • zH p)
    rw [smul_smul, mul_inv_cancel₀ hp.1.1.ne', one_smul]
  obtain ⟨U, M, H, hBlocks, hExact, hCone⟩ :=
    exists_coneAngularBlocks_of_normalized_jets_on_with_hessian A hsphere hs
    (metricLinkTensorCLM A hsphere s) (norm_metricLinkTensorCLM_le A hsphere s)
    (linkTensorValueComponent_metricLinkTensorCLM A hsphere (s := s)) α hRS zH q hz hzq Q W hQ hW
  refine ⟨U, M, H, hBlocks, hExact, ?_⟩
  let C : ℝ≥0∞ := (d : ℝ≥0∞) + 5
  have hC : 1 ≤ C := (by norm_num : (1 : ℝ≥0∞) ≤ 5).trans le_add_self
  have hScale (a : ℝ≥0∞) : a ≤ C * a := by
    simpa only [one_mul] using mul_le_mul_left hC a
  refine le_trans ?_ (mul_le_mul_right hB C)
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder, mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (by simpa only [mul_add] using hCone) (hScale _)) (hScale _)) (hScale _)) (hScale _)) (hScale _)

/-- The selected conical blocks and their mixed estimate. -/
theorem exists_cylMinimalXOn_le_of_normalized_jets
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (k : ℕ) (α : ℝ≥0) {R S : ℝ} (hRS : R ≤ S)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (Q : Point n → LinkSobolev A (s + 2))
    (W : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (hz : ContDiffOn ℝ 2 (fun x => x.1⁻¹ • zH x) (cylinder n S))
    (hQ : ∀ p ∈ cylinder n R, agrees_at_lower_order A (show s ≤ s + 2 by omega) (Q p) (p.1⁻¹ • zH p))
    (hW : ∀ p ∈ cylinder n R, agrees_array_at_lower_order A (show s ≤ s + 1 by omega)
      (W p) (rCylGradient (fun x => x.1⁻¹ • zH x) p))
    {B : ℝ≥0∞}
    (hB : cylHolder α R Q + cylHolder α R W + cylHolder α R (rSqCylHessian (fun x => x.1⁻¹ • zH x)) +
      cylHolder α R (cylGradient z0) + cylHolder α R (weightedHessian z0) +
      cylHolder α R z1 + cylHolder α R (rCylGradient z1) + cylHolder α R (rSqCylHessian z1) ≤ B) :
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n R,
        has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M p) (H p)) ∧
      cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H ≤ ((d : ℝ≥0∞) + 5) * B := by
  obtain ⟨U,M,H,hBlocks,_,hBounds⟩ :=
    exists_cylMinimalXOn_le_of_normalized_jets_with_hessian A hsphere hs k α hRS zH z0 z1 Q W hz hQ hW hB
  exact ⟨U,M,H,hBlocks,hBounds⟩


end Schauder.Analyticity
