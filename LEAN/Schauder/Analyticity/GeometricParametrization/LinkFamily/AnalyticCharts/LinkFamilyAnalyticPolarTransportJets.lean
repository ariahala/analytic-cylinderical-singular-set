import Schauder.Analyticity.Foundations.SharedAnalysis.BoundedAnalyticCompositionJets
import Schauder.Analyticity.Foundations.SharedAnalysis.BoundedAnalyticEuclideanJet
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyPairedFramePolarTransport
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyRawFrameJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGraphPolarNormalTransport
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer

/-! Analyticity of all spatial jets of the polar normal transport. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction Filter Metric Set
open scoped BoundedContinuousFunction ContDiff Topology InnerProductSpace

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The projections read from the unnormalized frame pair are exactly the
geometric projections in the reference and moving normal fibers. -/
theorem normalProjections_linkNormalRawFramePair (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let B := linkNormalRawFramePair A v i p
    (B.1.rangeᗮ.starProjection, B.2.rangeᗮ.starProjection) =
      ((sphericalNormalFiber Γ (A.param i p)).starProjection,
        (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v (A.param i p))).starProjection) := by
  intro B
  apply Prod.ext
  · exact congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A hp).symm
  · exact congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection)
      (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A v hp hv).1.symm

set_option maxHeartbeats 650000 in
/-- The geometric transport agrees with the pointwise polar formula in
any of the original link charts. -/
theorem framePolarTransport_linkNormalRawFramePair (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    framePolarTransport (linkNormalRawFramePair A v i p) = linkPolarNormalTransportAt v (A.param i p) := by
  let B := linkNormalRawFramePair A v i p
  let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
  let Q := (sphericalNormalFiber (range (linkDirection v)) (linkNormalGraphPoint v (A.param i p))).starProjection
  have hEq : (B.1.rangeᗮ.starProjection, B.2.rangeᗮ.starProjection) = (P, Q) :=
    normalProjections_linkNormalRawFramePair A v hv hp
  have hP : B.1.rangeᗮ.starProjection = P := congrArg Prod.fst hEq
  have hQ : B.2.rangeᗮ.starProjection = Q := congrArg Prod.snd hEq
  change projectionPolarTransport B.1.rangeᗮ.starProjection B.2.rangeᗮ.starProjection = projectionPolarTransport P Q
  rw [hP, hQ]

/-- The polar normal transport has analytic spatial derivative fields of
all orders on a given chart core, throughout one parameter domain. -/
def analyticNormalSectionPolarTransportJetsOnChart (A : LinkAtlas l Γ) (domain : Set Z)
    (height : domain → SmoothNormalSection A) (i : Fin A.count) (K : Set (Vec l)) : Prop :=
  let _ : NormedAddCommGroup (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.toNormedAddCommGroup
  ∀ j : ℕ,
    let _ : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l)
      (Vec d →L[ℝ] Vec d)) := ContinuousMultilinearMap.normedAddCommGroup'
    ∃ U : Z → BoundedContinuousFunction K
      (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) (Vec d →L[ℝ] Vec d)),
      AnalyticOnNhd ℝ U domain ∧ ∀ (b : domain) (p : K),
        U b.val p = iteratedFDeriv ℝ j
          (fun q => linkPolarNormalTransportAt (height b).val (A.param i q)) p.val

/-- Analytic compact-chart polar transport jets on a common parameter domain. -/
def analyticNormalSectionPolarTransportJets (A : LinkAtlas l Γ) (domain : Set Z)
    (height : domain → SmoothNormalSection A) : Prop :=
  ∀ (i : Fin A.count) (c : Vec l) (r : ℝ), 0 < r → closedBall c r ⊆ (A.param i).source →
    analyticNormalSectionPolarTransportJetsOnChart A domain height i (closedBall c r)

set_option maxHeartbeats 850000 in
/-- Analytic finite-order height jets and one uniform geometric neighborhood
suffice for all polar normal transport jets on that same neighborhood. -/
theorem analyticNormalSectionPolarTransportJetsOnChart_of_heightJets
    (domain : Set Z) (height : domain → SmoothNormalSection A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hHeight : analyticNormalSectionJetsOnChart A domain height i K)
    (hMin : ∀ b : domain, isC2MinimalLinkGraph A (height b).val)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hGap : ∀ (b : domain) (θ : Γ),
      ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection (height b).val)) (linkNormalGraphPoint (height b).val θ)).starProjection‖ < 1) :
    analyticNormalSectionPolarTransportJetsOnChart A domain height i K := by
  classical
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  intro j
  let X := K
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hK
  let W := WithLp 2 (ℝ × Vec l)
  let Frame := W →L[ℝ] Vec d
  let Y (b : Z) (q : Vec l) : Frame × Frame :=
    if hb : b ∈ domain then linkNormalRawFramePair A (height ⟨b, hb⟩).val i q else 0
  let F (b : domain) q := linkPolarNormalTransportAt (height b).val (A.param i q)
  have hYeq (b : Z) (hb : b ∈ domain) :
      Y b = linkNormalRawFramePair A (height ⟨b, hb⟩).val i := by
    funext q
    simp only [Y, dite_eq_left hb]
  have hreps : ∀ n : ℕ, ∀ u : Fin n → Vec l, ∃ B : Z → X →ᵇ (Frame × Frame),
      AnalyticOnNhd ℝ B domain ∧ ∀ b ∈ domain, ∀ p : X,
        B b p = iteratedFDeriv ℝ n (Y b) p.val u := by
    intro n u
    obtain ⟨B, ha, hp⟩ := exists_analytic_rawFrameJets_apply_on_chart domain height i hK hsrc hHeight n u
    exact ⟨B, ha, fun b hb p => (hp ⟨b, hb⟩ p).trans (congrArg (fun f => iteratedFDeriv ℝ n f p.val u) (hYeq b hb).symm)⟩
  choose J hJ hJY using hreps
  let B := J 0 0
  have hBY (b : Z) (hb : b ∈ domain) (p : X) : B b p = Y b p := by
    change J 0 0 b p = Y b p
    rw [hJY 0 0 b hb p, iteratedFDeriv_zero_apply]
  have hY (b : Z) (hb : b ∈ domain) (p : X) : ContDiffAt ℝ ∞ (Y b) p := by
    rw [hYeq b hb]
    exact ((contDiffOn_linkNormalRawFramePair A (height ⟨b, hb⟩) i) p (hsrc p.property)).contDiffAt
      ((A.param i).open_source.mem_nhds (hsrc p.property))
  have hPr (b : Z) (hb : b ∈ domain) (q : Vec l) (hq : q ∈ (A.param i).source) :
      (Y b q).1.rangeᗮ.starProjection = (sphericalNormalFiber Γ (A.param i q)).starProjection := by
    rw [hYeq b hb]
    exact congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection)
      (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A hq).symm
  have hQr (b : Z) (hb : b ∈ domain) (q : Vec l) (hq : q ∈ (A.param i).source) :
      (Y b q).2.rangeᗮ.starProjection = (sphericalNormalFiber (range (linkDirection (height ⟨b, hb⟩).val))
        (linkNormalGraphPoint (height ⟨b, hb⟩).val (A.param i q))).starProjection := by
    rw [hYeq b hb]
    exact congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection)
      (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A _ hq
        (hMin ⟨b, hb⟩)).1.symm
  have hRegL (b : Z) (hb : b ∈ domain) (p : X) : Function.Injective (B b p).1 := by
    rw [hBY b hb p, hYeq b hb]
    exact injective_sphericalChartRadialDifferential _ _ (hsphere (A.param i p))
      (A.regular_param i p (hsrc p.property)) (A.inner_chartDerivative_radial_eq_zero hsphere (hsrc p.property))
  have hRegR (b : Z) (hb : b ∈ domain) (p : X) : Function.Injective (B b p).2 := by
    rw [hBY b hb p, hYeq b hb]
    exact (sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A _ (hsrc p.property)
      (hMin ⟨b, hb⟩)).2
  have hSmall (b : Z) (hb : b ∈ domain) (p : X) :
      ‖(B b p).1.rangeᗮ.starProjection - (B b p).2.rangeᗮ.starProjection‖ < 1 := by
    rw [hBY b hb p, hPr b hb p (hsrc p.property), hQr b hb p (hsrc p.property)]
    exact hGap ⟨b, hb⟩ (A.param i p)
  have hA (b : Z) (hb : b ∈ domain) := analyticAt_boundedFramePolarTransport
    (B b) (hRegL b hb) (hRegR b hb) (hSmall b hb)
  refine (exists_analyticOnNhd_boundedMultilinear_of_basis (X := X) (Z := Z)
    (F := Vec d →L[ℝ] Vec d) (m := l) (j := j) (s := domain) (fun (b : Z) (p : X) =>
      iteratedFDeriv ℝ j (framePolarTransport ∘ Y b) p.val) ?_).imp fun U hU => ?_
  · intro a
    exact exists_analyticOnNhd_boundedComp_jet_apply (X := X) (E := Frame × Frame)
      (F := Vec d →L[ℝ] Vec d) (Z := Z) (T := Vec l) Subtype.val B Y J
      boundedFramePolarTransport framePolarTransport (hJ 0 0) hBY hY hJ hJY (fun b hb => (hA b hb).1)
      (fun b hb p => analyticAt_framePolarTransport (B b p) (hRegL b hb p) (hRegR b hb p) (hSmall b hb p))
      (fun b hb p => (hA b hb).2.mono fun _ hy => hy p) j (fun k => EuclideanSpace.basisFun (Fin l) ℝ (a k))
  · refine ⟨hU.1, fun b p => (hU.2 b b.property p).trans ?_⟩
    have he : framePolarTransport ∘ Y b.val =ᶠ[𝓝 p.val] F b := by
      filter_upwards [(A.param i).open_source.mem_nhds (hsrc p.property)] with q hq
      change projectionPolarTransport (Y b.val q).1.rangeᗮ.starProjection (Y b.val q).2.rangeᗮ.starProjection = _
      rw [hPr b.val b.property q hq, hQr b.val b.property q hq]; rfl
    exact (he.iteratedFDeriv ℝ j).eq_of_nhds


/-- All compact subcharts carry the same-domain polar transport jets. -/
theorem analyticNormalSectionPolarTransportJets_of_heightJets
    (domain : Set Z) (height : domain → SmoothNormalSection A)
    (hHeight : analyticNormalSectionJets A domain height)
    (hMin : ∀ b : domain, isC2MinimalLinkGraph A (height b).val)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hGap : ∀ (b : domain) (θ : Γ),
      ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection (height b).val)) (linkNormalGraphPoint (height b).val θ)).starProjection‖ < 1) :
    analyticNormalSectionPolarTransportJets A domain height :=
  fun i c r hr hsrc => analyticNormalSectionPolarTransportJetsOnChart_of_heightJets
    domain height i (isCompact_closedBall c r) hsrc (hHeight i c r hr hsrc) hMin hsphere hGap

/-- The same-domain normal-transport jet theorem for a normalized link chart. -/
theorem NormalizedLinkChart.analyticLinkPolarTransportJets
    (chart : NormalizedLinkChart A k) (hHeight : analyticLinkJets chart)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hGap : ∀ (b : chart.domain) (θ : Γ),
      ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection (chart.height b).val)) (linkNormalGraphPoint (chart.height b).val θ)).starProjection‖ < 1) :
    analyticNormalSectionPolarTransportJets A chart.domain chart.height :=
  analyticNormalSectionPolarTransportJets_of_heightJets chart.domain chart.height hHeight
    (fun b => isC2MinimalLinkGraph_of_isMinimalLinkGraph A _ (chart.minimal b)) hsphere hGap

end
end Schauder.Analyticity
