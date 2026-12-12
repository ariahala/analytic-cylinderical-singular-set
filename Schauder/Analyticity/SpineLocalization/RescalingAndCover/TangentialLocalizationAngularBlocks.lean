import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators
import Schauder.MinimalFixedEstimate

/-!
# Spinal rescaling of the angular blocks in Proposition 2.10
-/

namespace Schauder.Analyticity

/-- The angular jet witnesses for the high mode are preserved under spinal
rescaling. The normalized height is pulled back and the first derivatives
of the rescaled height equal the pulled-back first derivatives. -/
theorem has_cone_angular_blocks_spineRescale_iff
    {l d n s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hs : 2 ≤ s)
    (y₀ : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0) {z : Point n → LinkSobolev A s}
    {p : Point n} (hz : DifferentiableAt ℝ z (spineRescale y₀ ρ p))
    (U : LinkTensorSobolev A 1 s)
    (M : PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s))
    (H : LinkTensorSobolev A 2 s) :
    has_cone_angular_blocks A hs
      (fun x => ρ⁻¹ • z (spineRescale y₀ ρ x))
      (fun x => (spineRescale y₀ ρ x).1⁻¹ • z (spineRescale y₀ ρ x)) p U M H ↔
    has_cone_angular_blocks A hs z (fun x => x.1⁻¹ • z x)
      (spineRescale y₀ ρ p) U M H := by
  have hderiv (v : Point n) :
      dirDeriv v (fun x => ρ⁻¹ • z (spineRescale y₀ ρ x)) p =
        dirDeriv v z (spineRescale y₀ ρ p) := by
    rw [dirDeriv_spineRescale_smul y₀ ρ ρ⁻¹ hz v, inv_mul_cancel₀ hρ, one_smul]
  simp only [has_cone_angular_blocks, hderiv]

end Schauder.Analyticity
