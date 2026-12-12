import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature

/-!
# Chart jet variation of a spherical normal graph

For `t ↦ linkDirection (t • v)`, the time velocities of the position,
coordinate tangent vectors, and ambient coordinate Hessian at zero height
are the corresponding chart derivatives of `v`.
-/

namespace Schauder.Analyticity

open Filter
open scoped Topology

section MixedDerivative

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem hasDerivAt_timeSlice {f : ℝ × E → F} {t : ℝ} {p : E}
    (h : DifferentiableAt ℝ f (t, p)) :
    HasDerivAt (fun s : ℝ => f (s, p)) (fderiv ℝ f (t, p) (1, 0)) t := by
  have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) t p
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
    using (h.hasFDerivAt.comp t hi).hasDerivAt

private theorem fderiv_spaceSlice_apply {f : ℝ × E → F} {t : ℝ} {p : E}
    (h : DifferentiableAt ℝ f (t, p)) (v : E) :
    fderiv ℝ (fun q => f (t, q)) p v = fderiv ℝ f (t, p) (0, v) := by
  have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) t p
  have hd := (h.hasFDerivAt.comp p hi).fderiv
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
    using DFunLike.congr_fun hd v

omit [NormedSpace ℝ E] in
private theorem tendsTo_timeAxis (t : ℝ) (p : E) :
    Tendsto (fun s : ℝ => (s, p)) (𝓝 t) (𝓝 (t, p)) :=
  (continuous_id.prodMk continuous_const).continuousAt

omit [NormedSpace ℝ E] in
private theorem tendsTo_spaceAxis (t : ℝ) (p : E) :
    Tendsto (fun q : E => (t, q)) (𝓝 p) (𝓝 (t, p)) :=
  (continuous_const.prodMk continuous_id).continuousAt

set_option maxHeartbeats 600000 in
private theorem hasDerivAt_spaceSlice_fderivCLM {f : ℝ × E → F} {p : E} {u : E → F}
    (hf : ContDiffAt ℝ 2 f (0, p))
    (hu : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t : ℝ => f (t, q)) (u q) 0) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun q => f (t, q)) p) (fderiv ℝ u p) 0 := by
  have hdiff : ∀ᶠ z in 𝓝 ((0 : ℝ), p), DifferentiableAt ℝ f z :=
    (hf.eventually (by simp)).mono fun _ hz => hz.differentiableAt (by norm_num)
  let D := fderiv ℝ (fderiv ℝ f) ((0 : ℝ), p)
  have hD : HasFDerivAt (fderiv ℝ f) D ((0 : ℝ), p) :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hEval (w : ℝ × E) : HasFDerivAt (fun z => fderiv ℝ f z w)
      ((ContinuousLinearMap.apply ℝ F w).comp D) ((0 : ℝ), p) :=
    (ContinuousLinearMap.apply ℝ F w).hasFDerivAt.comp ((0 : ℝ), p) hD
  let restrict : ((ℝ × E) →L[ℝ] F) →L[ℝ] (E →L[ℝ] F) :=
    (ContinuousLinearMap.compL ℝ E (ℝ × E) F).flip (ContinuousLinearMap.inr ℝ ℝ E)
  have htime : HasDerivAt (fun t : ℝ => restrict (fderiv ℝ f (t, p)))
      (restrict (D (1, 0))) 0 := by
    have hi := hasFDerivAt_prodMk_left (𝕜 := ℝ) (0 : ℝ) p
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
      using (((restrict.hasFDerivAt.comp ((0 : ℝ), p) hD).comp (0 : ℝ) hi).hasDerivAt)
  have heq : (fun q => fderiv ℝ f (0, q) ((1 : ℝ), 0)) =ᶠ[𝓝 p] u := by
    filter_upwards [(tendsTo_spaceAxis 0 p).eventually hdiff, hu] with q hq huq
    exact (hasDerivAt_timeSlice hq).unique huq
  have hspace : HasFDerivAt u
      (((ContinuousLinearMap.apply ℝ F ((1 : ℝ), 0)).comp D).comp
        (ContinuousLinearMap.inr ℝ ℝ E)) p := by
    have hi := hasFDerivAt_prodMk_right (𝕜 := ℝ) (0 : ℝ) p
    exact ((hEval (1, 0)).comp p hi).congr_of_eventuallyEq heq.symm
  have hsymm : IsSymmSndFDerivAt ℝ f ((0 : ℝ), p) :=
    hf.isSymmSndFDerivAt (by simp)
  have hs : fderiv ℝ u p = restrict (D (1, 0)) := by
    apply ContinuousLinearMap.ext
    intro v
    rw [hspace.fderiv]
    change D (0, v) (1, 0) = D (1, 0) (0, v)
    exact hsymm.eq _ _
  rw [hs]
  apply htime.congr_of_eventuallyEq
  filter_upwards [(tendsTo_timeAxis 0 p).eventually hdiff] with t ht
  apply ContinuousLinearMap.ext
  intro v
  exact fderiv_spaceSlice_apply ht v

private theorem hasDerivAt_spaceSlice_fderiv {f : ℝ × E → F} {p : E} {u : E → F}
    (hf : ContDiffAt ℝ 2 f (0, p))
    (hu : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t : ℝ => f (t, q)) (u q) 0) (v : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun q => f (t, q)) p v) (fderiv ℝ u p v) 0 :=
  (ContinuousLinearMap.apply ℝ F v).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_spaceSlice_fderivCLM hf hu)

set_option maxHeartbeats 600000 in
private theorem hasDerivAt_spaceSlice_secondFDeriv {f : ℝ × E → F} {p : E} {u : E → F}
    (hf : ContDiffAt ℝ 3 f (0, p))
    (hu : ∀ᶠ q in 𝓝 p, HasDerivAt (fun t : ℝ => f (t, q)) (u q) 0) (v w : E) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun q => fderiv ℝ (fun r => f (t, r)) q v) p w)
      (fderiv ℝ (fun q => fderiv ℝ u q v) p w) 0 := by
  let g (z : ℝ × E) := fderiv ℝ (fun q => f (z.1, q)) z.2 v
  have hnear := hf.eventually (by simp)
  have heq : g =ᶠ[𝓝 ((0 : ℝ), p)] fun z => fderiv ℝ f z (0, v) := by
    filter_upwards [hnear] with z hz
    exact fderiv_spaceSlice_apply (hz.differentiableAt (by norm_num)) v
  have hg : ContDiffAt ℝ 2 g ((0 : ℝ), p) :=
    (((hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const)).congr_of_eventuallyEq heq
  have hvel : ∀ᶠ q in 𝓝 p,
      HasDerivAt (fun t : ℝ => g (t, q)) (fderiv ℝ u q v) 0 := by
    filter_upwards [(tendsTo_spaceAxis 0 p).eventually hnear, hu.eventually_nhds] with q hq huq
    exact hasDerivAt_spaceSlice_fderiv (hq.of_le (by norm_num)) huq v
  exact hasDerivAt_spaceSlice_fderiv hg hvel w

end MixedDerivative

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The velocity of the normalized graph in the direction of a normal
section is that section in the ambient Euclidean space. -/
theorem hasDerivAt_linkDirection_smul_zero (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    HasDerivAt (fun t : ℝ => linkDirection (t • v) θ) (v θ).val 0 := by
  have ht : HasDerivAt (fun t : ℝ => t • v θ) (v θ) 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const (v θ)
  have h := (hasFDerivAt_linkDirection_normalHeight θ hθ).comp_hasDerivAt_of_eq 0 ht
    (by rw [zero_smul])
  exact h

/-- The normalized normal deformation is jointly smooth in time and chart
coordinates at each point of the original chart. -/
theorem contDiffAt_linkNormalGraphChart_variation (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (n : ℕ) :
    ContDiffAt ℝ n (fun z : ℝ × Vec l => (linkNormalGraphChart A (z.1 • v.val) i z.2).val)
      (0, p) := by
  let x (q : Vec l) := ((A.param i) q).val
  let u (q : Vec l) := (v.val (A.param i q)).val
  have hx : ContDiffAt ℝ n x p :=
    (A.smooth_param i n).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hu : ContDiffAt ℝ n u p :=
    (v.property i n).contDiffAt ((A.param i).open_source.mem_nhds hp)
  let f (z : ℝ × Vec l) := x z.2 + z.1 • u z.2
  have hfst : ContDiffAt ℝ n (Prod.fst : ℝ × Vec l → ℝ) (0, p) := contDiffAt_fst
  have hsnd : ContDiffAt ℝ n (Prod.snd : ℝ × Vec l → Vec l) (0, p) := contDiffAt_snd
  have hf : ContDiffAt ℝ n f (0, p) := (hx.comp (0, p) hsnd).add (hfst.smul (hu.comp (0, p) hsnd))
  have hzero : f (0, p) = (A.param i p).val := by simp [f, x]
  have hnorm : ContDiffAt ℝ n (fun y : Vec d => ‖y‖⁻¹ • y) (f (0, p)) := by
    rw [hzero]
    exact (analyticAt_sphericalNormalization (hsphere (A.param i p))).contDiffAt
  exact hnorm.comp (0, p) hf

/-- The first chart derivative of the normalized graph has velocity equal
to the ambient chart derivative of the normal section. -/
theorem hasDerivAt_linkNormalGraphChart_fderiv_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
    HasDerivAt (fun t : ℝ => fderiv ℝ (fun q => (linkNormalGraphChart A (t • v.val) i q).val) p)
      (fderiv ℝ (fun q => (v.val (A.param i q)).val) p) 0 := by
  apply hasDerivAt_spaceSlice_fderivCLM (contDiffAt_linkNormalGraphChart_variation A hsphere v i hp 2)
  exact Eventually.of_forall fun q => hasDerivAt_linkDirection_smul_zero v.val (A.param i q)
    (hsphere (A.param i q))

/-- Differentiating the coordinate tangent vectors of the normalized graph
at zero height gives the corresponding ambient derivative of the height. -/
theorem hasDerivAt_linkNormalGraphChart_vector_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l) :
    HasDerivAt (fun t : ℝ => linkChartVector (linkNormalGraphChart A (t • v.val) i) a p)
      (chartPartial a (fun q => (v.val (A.param i q)).val) p) 0 := by
  let e : (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d :=
    ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single a 1)
  have h := e.hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_linkNormalGraphChart_fderiv_zero A hsphere v i hp)
  simpa only [e, Function.comp_def, ContinuousLinearMap.apply_apply, linkChartVector, chartPartial]
    using h

/-- The time variation of the ambient coordinate Hessian at zero height is
the corresponding ambient coordinate Hessian of the normal section. -/
theorem hasDerivAt_linkNormalGraphChart_hessian_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A)
    (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    HasDerivAt (fun t : ℝ =>
      chartPartial a (linkChartVector (linkNormalGraphChart A (t • v.val) i) b) p)
      (chartPartial a (fun q => chartPartial b (fun r => (v.val (A.param i r)).val) q) p) 0 := by
  apply hasDerivAt_spaceSlice_secondFDeriv (contDiffAt_linkNormalGraphChart_variation A hsphere v i hp 3)
  exact Eventually.of_forall fun q => hasDerivAt_linkDirection_smul_zero v.val (A.param i q)
    (hsphere (A.param i q))

end Schauder.Analyticity
