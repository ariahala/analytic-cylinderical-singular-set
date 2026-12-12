import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem

/-! Green's identity for the ambient-coordinate Laplacian on the compact link. -/

namespace Schauder

open Bundle MeasureTheory
open scoped ContDiff Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The scalar Laplace–Beltrami operator of the metric induced on the link. -/
def LinkAtlas.scalarLaplacian (A : LinkAtlas l Γ) (u : Γ → ℝ) : Γ → ℝ := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  exact TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec l)) u

/-- The scalar Laplacian on the link is symmetric for its induced volume. -/
theorem LinkAtlas.integral_mul_scalarLaplacian_eq (A : LinkAtlas l Γ) {u v : Γ → ℝ}
    (hu : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 u)
    (hv : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 v) :
    (∫ θ, u θ * A.scalarLaplacian v θ ∂A.riemannianVolume) =
      ∫ θ, A.scalarLaplacian u θ * v θ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  exact TauCeti.Manifold.integral_mul_laplaceBeltrami_right_eq_left hu
    (HasCompactSupport.of_compactSpace u) hv

end

end Schauder
