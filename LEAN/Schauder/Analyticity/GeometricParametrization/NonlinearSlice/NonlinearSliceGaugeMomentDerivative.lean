import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeChartDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeMoments

/-! Differentiation of both angular gauge moments of a chart-smooth normal field. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Set
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 1300000 in
/-- The order-zero angular jet and the two gauge moments can be differentiated
in the trial parameters. Their derivative is obtained by applying the same
linear realization and projections to the pointwise normal derivative. -/
theorem exists_unitAnnulusGaugeMoments_hasFDerivAt
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    {S : Set E} (hS : IsOpen S) (N : E × Γ → Vec d)
    (hSmooth : ∀ t ∈ S, ∀ θ : Γ, UnitAnnulusChartSmoothAt A N (t, θ)) :
    ∃ (f : E → C(Γ, Vec d)) (D : E → C(Γ, E →L[ℝ] Vec d)),
      (∀ t ∈ S, ∀ θ : Γ, f t θ = N (t, θ) ∧
        D t θ = fderiv ℝ (fun a : E => N (a, θ)) t) ∧
      ∀ t ∈ S,
        HasFDerivAt (fun a => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f a)))
          ((unitAnnulusGaugeMoments A hsphere k).comp
            ((linkContinuousJetL A).comp (continuousMapPointwiseLinear (D t)))) t := by
  classical
  let deriv (z : E × Γ) : E →L[ℝ] Vec d := fderiv ℝ (fun a : E => N (a, z.2)) z.1
  have hN (t : E) (ht : t ∈ S) : Continuous (fun θ : Γ => N (t, θ)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact ((hSmooth t ht θ).continuousAt_and_trialDerivative).1.comp
      (continuousAt_const.prodMk continuousAt_id)
  have hDeriv (t : E) (ht : t ∈ S) : Continuous (fun θ : Γ => deriv (t, θ)) := by
    refine continuous_iff_continuousAt.mpr fun θ => ?_
    exact ((hSmooth t ht θ).continuousAt_and_trialDerivative).2.2.comp
      (continuousAt_const.prodMk continuousAt_id)
  let f (t : E) : C(Γ, Vec d) := if ht : t ∈ S then ⟨fun θ => N (t, θ), hN t ht⟩ else 0
  let D (t : E) : C(Γ, E →L[ℝ] Vec d) :=
    if ht : t ∈ S then ⟨fun θ => deriv (t, θ), hDeriv t ht⟩ else 0
  have hf_eq (t : E) (ht : t ∈ S) (θ : Γ) : f t θ = N (t, θ) := by
    simp only [f, dite_eq_left ht, ContinuousMap.coe_mk]
  have hD_eq (t : E) (ht : t ∈ S) (θ : Γ) : D t θ = deriv (t, θ) := by
    simp only [D, dite_eq_left ht, ContinuousMap.coe_mk]
  refine ⟨f, D, fun t ht θ => ⟨hf_eq t ht θ, hD_eq t ht θ⟩, ?_⟩
  have hJoint : ContinuousOn (fun z : E × Γ => D z.1 z.2) (S ×ˢ univ) := by
    have hc : ContinuousOn deriv (S ×ˢ univ) :=
      fun z hz => ((hSmooth z.1 hz.1 z.2).continuousAt_and_trialDerivative).2.2.continuousWithinAt
    exact hc.congr fun z hz => hD_eq z.1 hz.1 z.2
  have hPointwise (t : E) (ht : t ∈ S) (θ : Γ) :
      HasFDerivAt (fun a => f a θ) (D t θ) t := by
    rw [hD_eq t ht θ]
    apply ((hSmooth t ht θ).continuousAt_and_trialDerivative).2.1.congr_of_eventuallyEq
    filter_upwards [hS.mem_nhds ht] with a ha using hf_eq a ha θ
  intro t ht
  have hfd := hasFDerivAt_continuousMap_of_pointwise hS ht f D hJoint hPointwise
  exact (unitAnnulusGaugeMoments A hsphere k).hasFDerivAt.comp t
    ((linkContinuousJetL A).hasFDerivAt.comp t hfd)

end Schauder.Analyticity
