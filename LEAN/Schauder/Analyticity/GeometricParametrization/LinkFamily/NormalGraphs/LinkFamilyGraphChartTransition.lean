import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Differential and Hessian along graph chart transitions

On an overlap the spherical normal graph charts agree after the original
chart transition. The extra term in the second derivative is in the image
of the graph chart differential.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem fderiv_fderiv_of_eventuallyEq_comp_apply
    {f g : Vec l → Vec d} {τ : Vec l → Vec l} {p : Vec l}
    (hτ : ContDiffAt ℝ 2 τ p) (hg : ContDiffAt ℝ 2 g (τ p))
    (he : f =ᶠ[𝓝 p] g ∘ τ) (u w : Vec l) :
    fderiv ℝ (fderiv ℝ f) p u w =
      fderiv ℝ (fderiv ℝ g) (τ p) (fderiv ℝ τ p u) (fderiv ℝ τ p w) +
        fderiv ℝ g (τ p) (fderiv ℝ (fderiv ℝ τ) p u w) := by
  have hD : fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ (g ∘ τ) := he.fderiv
  rw [hD.fderiv_eq (𝕜 := ℝ)]
  exact TauCeti.fderiv_fderiv_comp_apply hg hτ u w

/-- Coordinate Hessian entries are evaluations of the ambient second
Fréchet derivative, with the outer direction first. -/
theorem chartPartial_chartPartial_eq_fderiv_fderiv_apply {f : Vec l → Vec d} {p : Vec l}
    (hf : ContDiffAt ℝ 2 f p) (a b : Fin l) :
    chartPartial a (chartPartial b f) p = fderiv ℝ (fderiv ℝ f) p
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
  let e (j : Fin l) : Vec l := EuclideanSpace.single j 1
  have hb := hf.hasFDerivAt_fderiv_apply le_rfl (e b)
  exact congrArg (fun D : Vec l →L[ℝ] Vec d => D (e a)) hb.fderiv

set_option maxHeartbeats 600000 in
/-- The first graph differentials on an overlap are related by an invertible
change of chart coordinates. The second graph differentials satisfy the
chain rule with a correction in the chart tangent directions. -/
theorem linkNormalGraphChart_transition_derivatives (A : LinkAtlas l Γ) (v : NormalSection Γ)
    {i j : Fin A.count} {p q : Vec l} (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (hpoint : (A.param i) p = (A.param j) q)
    (hFj : ContDiffAt ℝ 2 (fun z => (linkNormalGraphChart A v j z).val) q)
    (hregI : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v i z).val) p)) :
    let f := fun z => (linkNormalGraphChart A v i z).val
    let g := fun z => (linkNormalGraphChart A v j z).val
    let τ := fun z => (A.param j).symm ((A.param i) z)
    ∃ L : Vec l ≃ₗ[ℝ] Vec l, (∀ u, fderiv ℝ f p u = fderiv ℝ g q (L u)) ∧
      ∀ u w, fderiv ℝ (fderiv ℝ f) p u w = fderiv ℝ (fderiv ℝ g) q (L u) (L w) +
        fderiv ℝ g q (fderiv ℝ (fderiv ℝ τ) p u w) := by
  intro f g τ
  let x := A.param i
  let y := A.param j
  have htarget : x p ∈ y.target := by
    rw [show x p = y q from hpoint]
    exact y.map_source hq
  have hτq : τ p = q := by
    change y.symm (x p) = q
    rw [show x p = y q from hpoint, y.left_inv hq]
  have hτ : ContDiffAt ℝ 2 τ p := A.contDiffAt_transition hp htarget 2
  have hg : ContDiffAt ℝ 2 g (τ p) := by
    rw [hτq]
    exact hFj
  have hnear : ∀ᶠ z in 𝓝 p, x z ∈ y.target := x.continuousAt hp (y.open_target.mem_nhds htarget)
  have he : f =ᶠ[𝓝 p] g ∘ τ := by
    filter_upwards [hnear] with z hz
    change linkDirection v (x z) = linkDirection v (y (y.symm (x z)))
    rw [y.right_inv hz]
  have ht : HasFDerivAt τ (fderiv ℝ τ p) p := (hτ.differentiableAt (by simp)).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g (τ p)) (τ p) := (hg.differentiableAt (by simp)).hasFDerivAt
  have hFirst := ((hgd.comp p ht).congr_of_eventuallyEq he).fderiv
  rw [hτq] at hFirst
  have hInj : Function.Injective (fderiv ℝ τ p) := by
    intro a b hab
    apply hregI
    change fderiv ℝ f p a = fderiv ℝ f p b
    rw [hFirst]
    exact congrArg (fun z => fderiv ℝ g q z) hab
  let L := LinearEquiv.ofInjectiveEndo (fderiv ℝ τ p).toLinearMap hInj
  refine ⟨L, ?_, ?_⟩
  · intro a
    exact congrArg (fun D : Vec l →L[ℝ] Vec d => D a) hFirst
  · intro a b
    simpa only [hτq, L, LinearEquiv.coe_ofInjectiveEndo, ContinuousLinearMap.coe_coe] using
      fderiv_fderiv_of_eventuallyEq_comp_apply hτ hg he a b

end Schauder.Analyticity
