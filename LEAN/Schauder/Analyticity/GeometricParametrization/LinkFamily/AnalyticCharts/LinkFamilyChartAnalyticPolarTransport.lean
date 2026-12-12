import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyRawNormalFrame
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGraphPolarNormalTransport
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer

/-! # Analyticity of the geometric normal transport on compact chart cores -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Metric Set
open scoped BoundedContinuousFunction ContDiff InnerProductSpace

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 850000 in
/-- The order-zero frame of ambient polar transport is analytic in the uniform
norm on every compact chart ball, throughout the parameter domain. The gap
hypothesis refers to the actual normal projection on the moving graph. -/
theorem NormalizedLinkChart.exists_analytic_polarTransport_on_chart
    (chart : NormalizedLinkChart A k) (hjets : analyticLinkJets chart)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hGap : ∀ (b : chart.domain) (θ : Γ),
      ‖(sphericalNormalFiber Γ θ).starProjection - (sphericalNormalFiber
        (range (linkDirection (chart.height b).val)) (linkNormalGraphPoint (chart.height b).val θ)).starProjection‖ < 1)
    (i : Fin A.count) (c : Vec l) (r : ℝ) (hr : 0 < r)
    (hsrc : closedBall c r ⊆ (A.param i).source) :
    ∃ U : ↥(linkDegreeOneSubspace A k) → (closedBall c r →ᵇ (Vec d →L[ℝ] Vec d)),
      AnalyticOnNhd ℝ U chart.domain ∧
      ∀ (b : chart.domain) (p : closedBall c r),
        U b.val p = linkPolarNormalTransportAt (chart.height b).val (A.param i p) := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  let X := closedBall c r
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_closedBall c r)
  let W := WithLp 2 (ℝ × Vec l)
  let E := ↥(linkDegreeOneSubspace A k)
  let f (p : Vec l) := (A.param i p).val
  have hf (p : X) : ContDiffAt ℝ 2 f p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsrc p.property))
  let B0 : X →ᵇ (W →L[ℝ] Vec d) := mkOfCompact ⟨
    fun p => sphericalChartRadialDifferential l d (f p, fderiv ℝ f p),
    (sphericalChartRadialDifferential l d).continuous.comp
      ((continuousOn_iff_continuous_domRestrict.mp fun p hp => (hf ⟨p, hp⟩).continuousAt.continuousWithinAt).prodMk
        (continuousOn_iff_continuous_domRestrict.mp fun p hp =>
          ((hf ⟨p, hp⟩).fderiv_right (m := 1) (by decide)).continuousAt.continuousWithinAt))⟩
  have hB0 (p : X) : Function.Injective (B0 p) :=
    injective_sphericalChartRadialDifferential (f p) (fderiv ℝ f p) (hsphere (A.param i p))
      (A.regular_param i p (hsrc p.property)) (A.inner_chartDerivative_radial_eq_zero hsphere (hsrc p.property))
  let P := boundedNormalFrameProjection B0
  have hP (p : X) : P p = (sphericalNormalFiber Γ (A.param i p)).starProjection := by
    rw [boundedNormalFrameProjection_apply B0 (isUnit_boundedNormalFrameGram_of_injective B0 hB0),
      sphericalNormalFiber_eq_orthogonal_radialChartDerivative A (hsrc p.property)]; rfl
  obtain ⟨F0, hF0, h0⟩ := hjets i c r hr hsrc 0
  obtain ⟨F1, hF1, h1⟩ := hjets i c r hr hsrc 1
  let J := W →L[ℝ] Vec d
  let Z0 := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => Vec l) (Vec d)
  let Z1 := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => Vec l) (Vec d)
  let L0 : (X →ᵇ Z0) →L[ℝ] (X →ᵇ J) := ((sphericalChartRadialDifferential l d).comp
    ((ContinuousLinearMap.inl ℝ (Vec d) (Vec l →L[ℝ] Vec d)).comp
      (continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d)).toContinuousLinearMap)).compLeftContinuousBounded X
  let L1 : (X →ᵇ Z1) →L[ℝ] (X →ᵇ J) := ((sphericalChartRadialDifferential l d).comp
    ((ContinuousLinearMap.inr ℝ (Vec d) (Vec l →L[ℝ] Vec d)).comp
      (continuousMultilinearCurryFin1 ℝ (Vec l) (Vec d)).toContinuousLinearMap)).compLeftContinuousBounded X
  let B (b : E) := B0 + L0 (F0 b) + L1 (F1 b)
  have hB : AnalyticOnNhd ℝ B chart.domain := by
    intro b hb
    have hL0 : AnalyticAt ℝ (fun u => L0 u) (F0 b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ Z0) (F := X →ᵇ J) L0 (F0 b)
    have hL1 : AnalyticAt ℝ (fun u => L1 u) (F1 b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ Z1) (F := X →ᵇ J) L1 (F1 b)
    have hA0 : AnalyticAt ℝ (fun u : E => L0 (F0 u)) b := hL0.comp (hF0 b hb)
    have hA1 : AnalyticAt ℝ (fun u : E => L1 (F1 u)) b := hL1.comp (hF1 b hb)
    exact (analyticAt_const.add hA0).add hA1
  have hEval (b : chart.domain) (p : X) :
      let Y := fun q => (A.param i q).val + ((chart.height b).val (A.param i q)).val
      B b.val p = sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p) := by
    intro Y
    let v := fun q => ((chart.height b).val (A.param i q)).val
    have hD : fderiv ℝ Y p = fderiv ℝ f p + fderiv ℝ v p :=
      (((hf p).differentiableAt (by decide)).hasFDerivAt.add
        ((((chart.height b).property i 1).contDiffAt
          ((A.param i).open_source.mem_nhds (hsrc p.property))).differentiableAt
            (by decide)).hasFDerivAt).fderiv
    have hv0 : continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d) (F0 b.val p) = v p := by
      rw [h0 b p, continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply]
    have hv1 : continuousMultilinearCurryFin1 ℝ (Vec l) (Vec d) (F1 b.val p) = fderiv ℝ v p := by
      apply ContinuousLinearMap.ext
      intro a
      rw [h1 b p, continuousMultilinearCurryFin1_apply, iteratedFDeriv_one_apply]; rfl
    have he (z : W) : B b.val p z = sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p) z := by
      simp only [B, L0, L1, add_apply, ContinuousLinearMap.compLeftContinuousBounded_apply]
      change (B0 p + sphericalChartRadialDifferential l d
        (continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d) (F0 b.val p), 0) +
          sphericalChartRadialDifferential l d
            (0, continuousMultilinearCurryFin1 ℝ (Vec l) (Vec d) (F1 b.val p))) z = _
      rw [hv0, hv1, hD]
      change (sphericalChartRadialDifferential l d (f p, fderiv ℝ f p) +
        sphericalChartRadialDifferential l d (v p, 0) +
        sphericalChartRadialDifferential l d (0, fderiv ℝ v p)) z =
        sphericalChartRadialDifferential l d (f p + v p, fderiv ℝ f p + fderiv ℝ v p) z
      simp only [add_apply, sphericalChartRadialDifferential_apply,
        zero_apply, smul_zero, zero_add, add_zero, smul_add]
      abel
    exact ContinuousLinearMap.ext he
  have hgeom (b : chart.domain) (p : X) :=
    sphericalNormalFiber_linkNormalGraphChart_eq_orthogonal_rawFrame A (chart.height b).val
      (hsrc p.property) (isC2MinimalLinkGraph_of_isMinimalLinkGraph A _ (chart.minimal b))
  have hReg (b : E) (hb : b ∈ chart.domain) (p : X) : Function.Injective (B b p) := by
    rw [hEval ⟨b, hb⟩ p]
    exact (hgeom ⟨b, hb⟩ p).2
  let Q (b : E) := boundedNormalFrameProjection (B b)
  have hQ (b : chart.domain) (p : X) : Q b.val p = (sphericalNormalFiber
      (range (linkDirection (chart.height b).val)) (linkNormalGraphPoint (chart.height b).val (A.param i p))).starProjection := by
    rw [boundedNormalFrameProjection_apply _ (isUnit_boundedNormalFrameGram_of_injective _ (hReg b b.property)),
      hEval b p]
    exact congrArg (fun V : Submodule ℝ (Vec d) => V.starProjection) (hgeom b p).1.symm
  have hgap (b : E) (hb : b ∈ chart.domain) : ‖P - Q b‖ < 1 := by
    have hdist : dist P (Q b) < 1 := (BoundedContinuousFunction.dist_lt_iff_of_compact (f := P) (g := Q b) zero_lt_one).mpr
      fun p => by rw [hP p, hQ ⟨b, hb⟩ p, dist_eq_norm]; exact hGap ⟨b, hb⟩ (A.param i p)
    exact (dist_eq_norm P (Q b)) ▸ hdist
  have hA := analyticOnNhd_normalFramePolarTransport B P hB hReg hgap
  let U (b : E) := projectionPolarTransport P (Q b)
  have hU (b : chart.domain) (p : X) : U b.val p =
      linkPolarNormalTransportAt (chart.height b).val (A.param i p) := by
    change projectionPolarTransport P (Q b.val) p = _
    rw [projectionPolarTransport_boundedContinuousFunction_apply _ _ (hgap b b.property), hP p, hQ b p]; rfl
  exact ⟨U, hA, hU⟩

end
end Schauder.Analyticity
