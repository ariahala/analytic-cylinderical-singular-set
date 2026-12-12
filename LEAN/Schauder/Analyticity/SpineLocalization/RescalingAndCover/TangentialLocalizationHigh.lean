import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators
import Schauder.Geometry.Link.Sobolev.LinkSobolevOperator

/-!
# Spinal rescaling of the high-mode Jacobi equation
-/

namespace Schauder.Analyticity

open scoped ContDiff

/-- The high block of Proposition 2.10 retains its angular Jacobi witness
under the manuscript's normalized spinal dilation. -/
theorem high_jacobi_equation_spineRescale
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ)
    (y₀ : Vec n) {ρ R S : ℝ} (zH fH : Point n → LinkSobolev A s)
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S)
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k zH p - fH p)) :
    let T := spineRescale y₀ ρ
    let zH' := fun p => ρ⁻¹ • zH (T p)
    ∀ p ∈ cylinder n R, ∃ u : LinkSobolev A (s + 2),
      agrees_at_lower_order A (show s ≤ s + 2 by omega) u (p.1⁻¹ • zH' p) ∧
      has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u
        (p.1 • translationOp k zH' p - fH (T p)) := by
  intro T zH' p hp
  have hTp : T p ∈ cylinder n S := mapsTo_spineRescale_cylinder y₀ hρ hfit hp
  have hp₀ : p.1 ≠ 0 := (show 0 < p.1 from hp.1.1).ne'
  have hz : ContDiffOn ℝ 2 zH (cylinder n S) := by
    refine (contDiff_fst.contDiffOn.smul hq).congr ?_
    intro x hx
    have hx₀ : x.1 ≠ 0 := (show 0 < x.1 from hx.1.1).ne'
    change zH x = x.1 • (x.1⁻¹ • zH x)
    rw [smul_smul, mul_inv_cancel₀ hx₀, one_smul]
  have hOpen : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hzAt : ContDiffAt ℝ 2 zH (T p) := hz.contDiffAt (hOpen.mem_nhds hTp)
  have hquotient : p.1⁻¹ • zH' p = (T p).1⁻¹ • zH (T p) := by
    change p.1⁻¹ • (ρ⁻¹ • zH (T p)) = (ρ * p.1)⁻¹ • zH (T p)
    rw [smul_smul, mul_inv_rev]
  have hscale : ρ⁻¹ * ρ ^ 2 = ρ := by
    rw [pow_two, ← mul_assoc, inv_mul_cancel₀ hρ.ne', one_mul]
  have hoperator : p.1 • translationOp k zH' p = (T p).1 • translationOp k zH (T p) := by
    change p.1 • translationOp k (fun x => ρ⁻¹ • zH (spineRescale y₀ ρ x)) p =
      (ρ * p.1) • translationOp k zH (spineRescale y₀ ρ p)
    rw [translationOp_spineRescale_smul k y₀ hρ.ne' ρ⁻¹ hp₀ hzAt, hscale,
      smul_smul, mul_comm p.1 ρ]
  rw [hquotient, hoperator]
  exact hEq (T p) hTp

end Schauder.Analyticity
