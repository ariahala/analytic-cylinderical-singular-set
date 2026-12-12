import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticHolderJetPair
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticPolarTransportJets

/-! Analytic Hölder fields of the spatial derivatives of normal transport. -/

namespace Schauder.Analyticity

open Filter Set TauCeti
open scoped ContDiff NNReal Topology InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The polar formula is analytic at the actual reference and moving frames
on a regular spherical graph chart with projection gap less than one. -/
theorem analyticAt_framePolarTransport_linkNormalRawFramePair (A : LinkAtlas l Γ)
    (v : NormalSection Γ) (hv : isC2MinimalLinkGraph A v)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hGap : ‖(sphericalNormalFiber Γ (A.param i p)).starProjection - (sphericalNormalFiber
      (range (linkDirection v)) (linkNormalGraphPoint v (A.param i p))).starProjection‖ < 1) :
    AnalyticAt ℝ framePolarTransport (linkNormalRawFramePair A v i p) := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  let B := linkNormalRawFramePair A v i p
  have hL : Function.Injective B.1 :=
    injective_sphericalChartRadialDifferential _ _ (hsphere (A.param i p))
      (A.regular_param i p hp) (A.inner_chartDerivative_radial_eq_zero hsphere hp)
  have hR : Function.Injective B.2 :=
    (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A v hp hv).2
  have hEq := congrArg (fun w : (Vec d →L[ℝ] Vec d) × (Vec d →L[ℝ] Vec d) => ‖w.1 - w.2‖)
    (normalProjections_linkNormalRawFramePair A v hv hp)
  have hSmall : ‖B.1.rangeᗮ.starProjection - B.2.rangeᗮ.starProjection‖ < 1 := hEq.symm ▸ hGap
  exact analyticAt_framePolarTransport B hL hR hSmall

/-- Pointwise spatial smoothness of the geometric normal transport. -/
theorem contDiffAt_linkPolarNormalTransportAt_in_chart (A : LinkAtlas l Γ)
    (v : SmoothNormalSection A) (hv : isC2MinimalLinkGraph A v.val)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hGap : ‖(sphericalNormalFiber Γ (A.param i p)).starProjection - (sphericalNormalFiber
      (range (linkDirection v.val)) (linkNormalGraphPoint v.val (A.param i p))).starProjection‖ < 1) :
    ContDiffAt ℝ ∞ (fun q => linkPolarNormalTransportAt v.val (A.param i q)) p := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  have hNear := (A.param i).open_source.mem_nhds hp
  have hB : ContDiffAt ℝ ∞ (linkNormalRawFramePair A v.val i) p :=
    (contDiffOn_linkNormalRawFramePair A v i).contDiffAt hNear
  have hΦ := (analyticAt_framePolarTransport_linkNormalRawFramePair A v.val hv hsphere hp hGap).contDiffAt
    (n := ∞)
  refine (hΦ.comp p hB).congr_of_eventuallyEq ?_
  filter_upwards [hNear] with q hq
  exact (framePolarTransport_linkNormalRawFramePair A v.val hv hq).symm

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 850000 in
/-- One compact convex chart core carries analytic Hölder fields of every
spatial transport jet throughout the original open parameter domain. -/
theorem exists_analytic_holderPolarTransportJets_on_chart
    {domain : Set Z} (hOpen : IsOpen domain) (height : domain → SmoothNormalSection A)
    (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K) (hConv : Convex ℝ K)
    (hSrc : K ⊆ (A.param i).source) (hHeight : analyticNormalSectionJetsOnChart A domain height i K)
    (hMin : ∀ b : domain, isC2MinimalLinkGraph A (height b).val)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hGap : ∀ (b : domain) (θ : Γ),
      ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection (height b).val)) (linkNormalGraphPoint (height b).val θ)).starProjection‖ < 1)
    {α : ℝ≥0} (hα : α ≤ 1) (j : ℕ) :
    ∃ U : Z → HolderSpace α K (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) (Vec d →L[ℝ] Vec d)),
      AnalyticOnNhd ℝ U domain ∧ ∀ (b : domain) (p : K),
        U b.val p = iteratedFDeriv ℝ j
          (fun q => linkPolarNormalTransportAt (height b).val (A.param i q)) p.val := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  let g (b : domain) (q : Vec l) := linkPolarNormalTransportAt (height b).val (A.param i q)
  have hSmooth (b : domain) (p : K) : ContDiffAt ℝ ∞ (g b) p :=
    contDiffAt_linkPolarNormalTransportAt_in_chart A (height b) (hMin b) hsphere
      (hSrc p.property) (hGap b (A.param i p))
  exact exists_analyticOnNhd_holderJet_of_uniformJets hConv hα hOpen g hSmooth
    (analyticNormalSectionPolarTransportJetsOnChart_of_heightJets domain height i hK hSrc hHeight hMin hsphere hGap) j

end
end Schauder.Analyticity
