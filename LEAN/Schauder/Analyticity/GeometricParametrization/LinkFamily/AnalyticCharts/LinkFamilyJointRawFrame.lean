import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyRawFrameJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticPolarTransportJets

/-! # Joint smoothness of the normal transport in chart coordinates -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Set
open scoped ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option maxHeartbeats 850000 in
/-- Joint smoothness of the height gives joint smoothness of both raw
augmented frames. The second derivative entry is the spatial derivative
of the joint chart position. -/
theorem contDiffOn_linkNormalRawFramePair_of_joint_height
    (V : E → NormalSection Γ) {U : Set E} (hU : IsOpen U) (i : Fin A.count)
    (hV : ContDiffOn ℝ ∞ (fun z : E × Vec l => (V z.1 (A.param i z.2)).val)
      (U ×ˢ (A.param i).source)) :
    ContDiffOn ℝ ∞ (fun z : E × Vec l => linkNormalRawFramePair A (V z.1) i z.2)
      (U ×ˢ (A.param i).source) := by
  let S := (A.param i).source
  let O := U ×ˢ S
  let f (p : Vec l) := (A.param i p).val
  let Z (z : E × Vec l) := (V z.1 (A.param i z.2)).val
  let Y (z : E × Vec l) := f z.2 + Z z
  have hS : IsOpen S := (A.param i).open_source
  have hO : IsOpen O := hU.prod hS
  have hf : ContDiffOn ℝ ∞ f S := contDiffOn_infty.mpr (fun n => A.smooth_param i n)
  have hF : ContDiffOn ℝ ∞ (fun z : E × Vec l => f z.2) O :=
    hf.comp contDiff_snd.contDiffOn (fun _ hz => hz.2)
  have hY : ContDiffOn ℝ ∞ Y O := hF.add hV
  let spatial (z : E × Vec l) := (fderiv ℝ Y z).comp (inr ℝ E (Vec l))
  have hPartial : ContDiffOn ℝ ∞ spatial O :=
    (hY.fderiv_of_isOpen hO (m := ∞) (by simp)).clm_comp contDiffOn_const
  have hEq (z : E × Vec l) (hz : z ∈ O) :
      fderiv ℝ (fun q => Y (z.1, q)) z.2 = spatial z := by
    have h₁ : HasFDerivAt Y (fderiv ℝ Y z) (z.1, z.2) :=
      (((hY z hz).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasFDerivAt (fun q : Vec l => (z.1, q)) (inr ℝ E (Vec l)) z.2 :=
      hasFDerivAt_prodMk_right z.1 z.2
    exact (h₁.comp z.2 h₂).fderiv
  have hLeft : ContDiffOn ℝ ∞
      (fun z : E × Vec l => sphericalChartRadialDifferential l d (f z.2, fderiv ℝ f z.2)) O :=
    (sphericalChartRadialDifferential l d).contDiff.comp_contDiffOn
      (hF.prodMk ((hf.fderiv_of_isOpen hS (m := ∞) (by simp)).comp
        contDiff_snd.contDiffOn (fun _ hz => hz.2)))
  have hRight : ContDiffOn ℝ ∞
      (fun z : E × Vec l => sphericalChartRadialDifferential l d (Y z, spatial z)) O :=
    (sphericalChartRadialDifferential l d).contDiff.comp_contDiffOn (hY.prodMk hPartial)
  refine (hLeft.prodMk hRight).congr ?_
  intro z hz
  change (_, sphericalChartRadialDifferential l d (_, fderiv ℝ (fun q => Y (z.1, q)) z.2)) =
    (_, sphericalChartRadialDifferential l d (_, spatial z))
  rw [hEq z hz]

set_option maxHeartbeats 850000 in
/-- Jointly smooth minimal heights with a small geometric projection gap
give jointly smooth normal transport in every reference chart. -/
theorem contDiffOn_linkPolarNormalTransportAt_of_joint_height
    (V : E → NormalSection Γ) {U : Set E} (hU : IsOpen U) (i : Fin A.count)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hMin : ∀ b ∈ U, isC2MinimalLinkGraph A (V b))
    (hGap : ∀ b ∈ U, ∀ θ : Γ,
      ‖(sphericalNormalFiber Γ θ).starProjection -
        (sphericalNormalFiber (range (linkDirection (V b))) (linkNormalGraphPoint (V b) θ)).starProjection‖ < 1)
    (hV : ContDiffOn ℝ ∞ (fun z : E × Vec l => (V z.1 (A.param i z.2)).val)
      (U ×ˢ (A.param i).source)) :
    ContDiffOn ℝ ∞ (fun z : E × Vec l => linkPolarNormalTransportAt (V z.1) (A.param i z.2))
      (U ×ˢ (A.param i).source) := by
  let B (z : E × Vec l) := linkNormalRawFramePair A (V z.1) i z.2
  have hB := contDiffOn_linkNormalRawFramePair_of_joint_height V hU i hV
  have hO := hU.prod (A.param i).open_source
  suffices h : ContDiffOn ℝ ∞ (framePolarTransport ∘ B) (U ×ˢ (A.param i).source) by
    exact h.congr fun z hz => (framePolarTransport_linkNormalRawFramePair A
      (V z.1) (hMin z.1 hz.1) hz.2).symm
  intro z hz
  have hL : Function.Injective (B z).1 :=
    injective_sphericalChartRadialDifferential _ _ (hsphere (A.param i z.2))
      (A.regular_param i z.2 hz.2) (A.inner_chartDerivative_radial_eq_zero hsphere hz.2)
  have hR : Function.Injective (B z).2 :=
    (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A (V z.1) hz.2
      (hMin z.1 hz.1)).2
  have hQ : ((B z).1.rangeᗮ.starProjection, (B z).2.rangeᗮ.starProjection) =
      ((sphericalNormalFiber Γ (A.param i z.2)).starProjection, (sphericalNormalFiber
        (range (linkDirection (V z.1))) (linkNormalGraphPoint (V z.1) (A.param i z.2))).starProjection) :=
    normalProjections_linkNormalRawFramePair A (V z.1) (hMin z.1 hz.1) hz.2
  have hLeftProj : (B z).1.rangeᗮ.starProjection =
      (sphericalNormalFiber Γ (A.param i z.2)).starProjection := congrArg Prod.fst hQ
  have hRightProj : (B z).2.rangeᗮ.starProjection = (sphericalNormalFiber
      (range (linkDirection (V z.1))) (linkNormalGraphPoint (V z.1) (A.param i z.2))).starProjection :=
    congrArg Prod.snd hQ
  have hSmall : ‖(B z).1.rangeᗮ.starProjection - (B z).2.rangeᗮ.starProjection‖ < 1 := by
    rw [hLeftProj, hRightProj]
    exact hGap z.1 hz.1 (A.param i z.2)
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  have hFrame : ContDiffAt ℝ ∞ framePolarTransport (B z) :=
    (analyticAt_framePolarTransport (B z) hL hR hSmall).contDiffAt
  exact (ContDiffAt.comp (f := B) (g := framePolarTransport) z hFrame
    (hB.contDiffAt (hO.mem_nhds hz))).contDiffWithinAt

end Schauder.Analyticity
