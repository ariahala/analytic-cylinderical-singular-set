import Schauder.Geometry.Link.Charts.LinkTangentFiber
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyPolarNormalTransport

/-! # Fixed normal coordinates for the local nonlinear slice -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped ContDiff Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- In one reference chart, use the polar transport from the normal fiber at
the center to the normal fiber at the varying angular point. -/
def unitAnnulusBaseNormalCoordinates (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ p : Vec l) : Vec d →L[ℝ] Vec d :=
  projectionPolarTransport (sphericalNormalFiber Γ (A.param i p₀)).starProjection
    (sphericalNormalFiber Γ (A.param i p)).starProjection

@[simp] theorem unitAnnulusBaseNormalCoordinates_self (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ : Vec l) : unitAnnulusBaseNormalCoordinates A i p₀ p₀ = 1 :=
  projectionPolarTransport_self _ (Submodule.isIdempotentElem_starProjection _)

/-- Near a point of the reference chart, the ambient normal transport is a
smooth coordinate map from one fixed normal fiber onto the varying fiber. -/
theorem exists_unitAnnulusBaseNormalCoordinates (A : LinkAtlas l Γ) (i : Fin A.count)
    (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hp₀ : p₀ ∈ (A.param i).source) :
    ∃ U : Set (Vec l), IsOpen U ∧ p₀ ∈ U ∧ U ⊆ (A.param i).source ∧
      ContDiffOn ℝ ∞ (unitAnnulusBaseNormalCoordinates A i p₀) U ∧
      ∀ p ∈ U, ∃ E : sphericalNormalFiber Γ (A.param i p₀) ≃ₗᵢ[ℝ]
          sphericalNormalFiber Γ (A.param i p),
        ∀ v, (E v).val = unitAnnulusBaseNormalCoordinates A i p₀ p v.val := by
  let P (p : Vec l) : Vec d →L[ℝ] Vec d := (sphericalNormalFiber Γ (A.param i p)).starProjection
  have hP (p : Vec l) (hp : p ∈ (A.param i).source) : ContDiffAt ℝ ∞ P p :=
    contDiffAt_infty.mpr fun m => A.contDiffAt_sphericalNormalProjection hsphere hp m
  have hNorm : ContinuousAt (fun p => ‖P p₀ - P p‖) p₀ :=
    (continuousAt_const.sub (hP p₀ hp₀).continuousAt).norm
  have hGap : {p | ‖P p₀ - P p‖ < 1} ∈ 𝓝 p₀ :=
    hNorm.tendsto.eventually_lt_const (by simp)
  have hNear : (A.param i).source ∩ {p | ‖P p₀ - P p‖ < 1} ∈ 𝓝 p₀ :=
    inter_mem ((A.param i).open_source.mem_nhds hp₀) hGap
  obtain ⟨ρ, hρ, hBall⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨ball p₀ ρ, isOpen_ball, mem_ball_self hρ, hBall.trans inter_subset_left, ?_, ?_⟩
  · intro p hp
    let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
    have hT : ContDiffAt ℝ ∞ (fun w : (Vec d →L[ℝ] Vec d) × (Vec d →L[ℝ] Vec d) =>
        projectionPolarTransport w.1 w.2) (P p₀, P p) :=
      (analyticAt_projectionPolarTransport_pair (z := (P p₀, P p)) (hBall hp).2).contDiffAt
    have hPair : ContDiffAt ℝ ∞ (fun q => (P p₀, P q)) p :=
      contDiffAt_const.prodMk (hP p (hBall hp).1)
    exact (hT.comp p hPair).contDiffWithinAt
  · intro p hp
    exact exists_projectionPolarTransport_linearIsometryEquiv _ _ (hBall hp).2

end

end Schauder.Analyticity
