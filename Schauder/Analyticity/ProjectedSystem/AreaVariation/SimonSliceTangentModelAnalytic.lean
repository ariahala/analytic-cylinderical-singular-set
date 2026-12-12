import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonSliceTangentAnalytic
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticPolarTransportJets

/-! # Analytic coefficients of the actual Simon slice tangent formulas -/

namespace Schauder.Analyticity

open BoundedContinuousFunction Filter Set
open scoped Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem analyticAt_sphericalNormalization_of_ne_zero {x : Vec d} (hx : x ≠ 0) :
    AnalyticAt ℝ (fun y : Vec d => ‖y‖⁻¹ • y) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hninv : 0 ≤ ‖x‖⁻¹ := inv_nonneg.mpr (norm_nonneg _)
  have hnorm : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg hninv, inv_mul_cancel₀ hn]
  have hscale : AnalyticAt ℝ (fun y : Vec d => ‖x‖⁻¹ • y) x :=
    (‖x‖⁻¹ • ContinuousLinearMap.id ℝ (Vec d)).analyticAt x
  apply ((analyticAt_sphericalNormalization hnorm).comp hscale).congr
  filter_upwards with y
  change ‖‖x‖⁻¹ • y‖⁻¹ • (‖x‖⁻¹ • y) = ‖y‖⁻¹ • y
  rw [norm_smul, Real.norm_of_nonneg hninv, smul_smul, mul_inv_rev, inv_inv,
    mul_assoc, mul_inv_cancel₀ hn, mul_one]

private theorem analyticAt_evaluatedModelJet {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {K : Set (Vec l)} {x : Vec l} (hx : x ∈ K)
    {β : E} (hβ : β ∈ U) (j : ℕ) (a : Fin j → Vec l) (f : E → Vec l → F)
    (G : E → K →ᵇ (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) F))
    (hG : AnalyticOnNhd ℝ G U)
    (hEq : ∀ (b : U) (p : K), G b.val p = iteratedFDeriv ℝ j (f b.val) p.val) :
    AnalyticAt ℝ (fun b => iteratedFDeriv ℝ j (f b) x a) β := by
  let eval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => Vec l) F a).comp
    (evalCLM ℝ (⟨x,hx⟩ : K))
  apply ((eval.analyticAt (G β)).comp (hG β hβ)).congr
  filter_upwards [hU.mem_nhds hβ] with b hb
  exact congrArg (fun M => M a) (hEq ⟨b,hb⟩ ⟨x,hx⟩)

set_option synthInstance.maxHeartbeats 100000 in
/-- At a fixed point of a link chart, the actual polar transport and its
angular derivative depend analytically on the label. -/
theorem analyticAt_linkPolarNormalTransportAt_chart
    {U : Set E} (hU : IsOpen U) (height : U → SmoothNormalSection A)
    (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (i : Fin A.count) {K : Set (Vec l)}
    (hjets : analyticNormalSectionPolarTransportJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) {β : E} (hβ : β ∈ U) (ξ : Vec l) :
    AnalyticAt ℝ (fun b => linkPolarNormalTransportAt (v b) (A.param i x)) β ∧
      AnalyticAt ℝ (fun b =>
        fderiv ℝ (fun y => linkPolarNormalTransportAt (v b) (A.param i y)) x ξ) β := by
  let P (b : E) (y : Vec l) := linkPolarNormalTransportAt (v b) (A.param i y)
  have aux (j : ℕ) (a : Fin j → Vec l) :
      AnalyticAt ℝ (fun b => iteratedFDeriv ℝ j (P b) x a) β := by
    obtain ⟨G,hG,hEq⟩ := hjets j
    apply analyticAt_evaluatedModelJet hU hx hβ j a P G hG
    intro b y
    rw [hEq b y]
    simp only [P, hv b]
  exact ⟨by simpa only [iteratedFDeriv_zero_apply, P] using aux 0 0,
    by simpa only [iteratedFDeriv_one_apply, P] using aux 1 (fun _ => ξ)⟩

set_option synthInstance.maxHeartbeats 100000 in
/-- At a fixed point of a link chart, the actual spherical direction and its
angular derivative depend analytically on the label. The raw frame supplies
the unnormalized direction and its angular derivative. -/
theorem analyticAt_linkDirection_chart
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set E} (hU : IsOpen U) (height : U → SmoothNormalSection A)
    (v : E → NormalSection Γ) (hv : ∀ b : U, v b.val = (height b).val)
    (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hjets : analyticNormalSectionJetsOnChart A U height i K)
    {x : Vec l} (hx : x ∈ K) {β : E} (hβ : β ∈ U) (ξ : Vec l) :
    AnalyticAt ℝ (fun b => linkDirection (v b) (A.param i x)) β ∧
      AnalyticAt ℝ (fun b => fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x ξ) β := by
  let Frame := WithLp 2 (ℝ × Vec l) →L[ℝ] Vec d
  let raw (b : E) (y : Vec l) := (A.param i y).val + (v b (A.param i y)).val
  let normalize (y : Vec d) := ‖y‖⁻¹ • y
  obtain ⟨G,hG,hEq⟩ := exists_analytic_rawFrameJets_apply_on_chart U height i hK hsrc hjets 0 0
  have hR (u : WithLp 2 (ℝ × Vec l)) :
      AnalyticAt ℝ (fun b => (linkNormalRawFramePair A (v b) i x).2 u) β := by
    let eval := ((ContinuousLinearMap.apply ℝ (Vec d) u).comp
      (ContinuousLinearMap.snd ℝ Frame Frame)).comp
      (evalCLM ℝ (⟨x,hx⟩ : K))
    apply ((eval.analyticAt (G β)).comp (hG β hβ)).congr
    filter_upwards [hU.mem_nhds hβ] with b hb
    have h := hEq ⟨b,hb⟩ ⟨x,hx⟩
    rw [iteratedFDeriv_zero_apply, ← hv ⟨b,hb⟩] at h
    exact congrArg (fun B : Frame × Frame => B.2 u) h
  have hRaw : AnalyticAt ℝ (fun b => raw b x) β := by
    simpa [raw, linkNormalRawFramePair, sphericalChartRadialDifferential_apply] using
      hR (WithLp.toLp 2 (1,0))
  have hDraw : AnalyticAt ℝ (fun b => fderiv ℝ (raw b) x ξ) β := by
    simpa [raw, linkNormalRawFramePair, sphericalChartRadialDifferential_apply] using
      hR (WithLp.toLp 2 (0,ξ))
  have hne (b : E) : raw b x ≠ 0 := by
    intro h
    have hdir := linkDirection_mem_sphere (v b) (A.param i x) (hsphere (A.param i x))
    change ‖raw b x‖⁻¹ • raw b x ∈ Metric.sphere (0 : Vec d) 1 at hdir
    simp [h] at hdir
  have hnormalize : AnalyticAt ℝ normalize (raw β x) :=
    analyticAt_sphericalNormalization_of_ne_zero (hne β)
  refine ⟨AnalyticAt.comp (f := fun b => raw b x) hnormalize hRaw, ?_⟩
  let app := (ContinuousLinearMap.apply ℝ (E' := Vec d) (Vec d)).flip
  have hD := (app.analyticAt_bilinear (fderiv ℝ normalize (raw β x),
    fderiv ℝ (raw β) x ξ)).comp₂ (AnalyticAt.comp (f := fun b => raw b x) hnormalize.fderiv hRaw) hDraw
  apply hD.congr
  filter_upwards [hU.mem_nhds hβ] with b hb
  have hxnear := (A.param i).open_source.mem_nhds (hsrc hx)
  have hRef := ((A.smooth_param i 1).contDiffAt hxnear).differentiableAt (by simp)
  have hHeight := (((height ⟨b,hb⟩).property i 1).contDiffAt hxnear).differentiableAt (by simp)
  have hRawDiff : DifferentiableAt ℝ (raw b) x := by
    unfold raw
    rw [show v b = (height ⟨b,hb⟩).val from hv ⟨b,hb⟩]
    exact hRef.add hHeight
  have hNormDiff : DifferentiableAt ℝ normalize (raw b x) :=
    (analyticAt_sphericalNormalization_of_ne_zero (hne b)).differentiableAt
  exact (congrArg (fun L : Vec l →L[ℝ] Vec d => L ξ)
    (fderiv_comp x hNormDiff hRawDiff)).symm

end

end Schauder.Analyticity
