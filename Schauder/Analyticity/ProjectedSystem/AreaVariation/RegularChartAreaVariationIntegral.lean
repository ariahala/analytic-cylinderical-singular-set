import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartJacobianVariation
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Differentiating chart area for independent source velocities -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped Topology

variable {N D : ℕ}
private abbrev Frame (N D : ℕ) := Vec N →L[ℝ] Vec D

/-- Differentiate a linear variation of the frame on a measurable subset of
a compact set. Continuity of both frame fields and full rank of the initial
frame give a uniform neighborhood on which its Jacobian is smooth. -/
private theorem hasDerivAt_integral_frameJacobian
    (T H : Vec N → Frame N D) {B K : Set (Vec N)} (hB : MeasurableSet B)
    (hBK : B ⊆ K) (hK : IsCompact K)
    (hT : ∀ x ∈ K, ContinuousAt T x) (hH : ∀ x ∈ K, ContinuousAt H x)
    (hi : ∀ x ∈ K, Function.Injective (T x)) :
    HasDerivAt (fun t : ℝ => ∫ x in B, regularChartJacobian (T x + t • H x))
      (∫ x in B, fderiv ℝ regularChartJacobian (T x) (H x)) 0 := by
  let Q (z : ℝ × Vec N) := T z.2 + z.1 • H z.2
  let F (t : ℝ) (x : Vec N) := regularChartJacobian (Q (t,x))
  have hQ (z : ℝ × Vec N) (hz : z.2 ∈ K) : ContinuousAt Q z :=
    ((hT _ hz).comp continuousAt_snd).add (continuousAt_fst.smul ((hH _ hz).comp continuousAt_snd))
  have hQ₀ (x : Vec N) : Q (0,x) = T x := by
    apply ContinuousLinearMap.ext
    intro a
    change T x a + (0 : ℝ) • H x a = T x a
    rw [zero_smul, add_zero]
  let O := interior {z : ℝ × Vec N | Function.Injective (Q z)}
  have hzero : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = 0 := ht
    apply mem_interior_iff_mem_nhds.mpr
    change Q ⁻¹' {L : Frame N D | Function.Injective L} ∈ 𝓝 (0,x)
    apply (hQ (0,x) hx).preimage_mem_nhds
    apply ContinuousLinearMap.isOpen_injective.mem_nhds
    exact hQ₀ x ▸ hi x hx
  obtain ⟨U,W,hU,_,h0,hKW,hUW⟩ :=
    generalized_tube_lemma isCompact_singleton hK isOpen_interior hzero
  have h0U : 0 ∈ U := h0 (mem_singleton 0)
  have hreg (z : ℝ × Vec N) (hz : z ∈ U ×ˢ K) : Function.Injective (Q z) :=
    interior_subset (hUW ⟨hz.1,hKW hz.2⟩)
  let dF (z : ℝ × Vec N) := fderiv ℝ regularChartJacobian (Q z) (H z.2)
  have hdF (z : ℝ × Vec N) (hz : z ∈ U ×ˢ K) :
      HasDerivAt (fun t => F t z.2) (dF z) z.1 := by
    have hline : HasDerivAt (fun t : ℝ => Q (t,z.2)) (H z.2) z.1 := by
      simpa [Q] using (hasDerivAt_id z.1).smul_const (H z.2) |>.const_add (T z.2)
    exact (analyticAt_regularChartJacobian (hreg z hz)).differentiableAt.hasFDerivAt.comp_hasDerivAt z.1 hline
  have hc (z : ℝ × Vec N) (hz : z ∈ U ×ˢ K) : ContinuousAt dF z := by
    have hJ : ContDiffAt ℝ 1 regularChartJacobian (Q z) :=
      (analyticAt_regularChartJacobian (hreg z hz)).contDiffAt
    exact ((hJ.continuousAt_fderiv one_ne_zero).comp (hQ z hz.2)).clm_apply ((hH _ hz.2).comp continuousAt_snd)
  have hcont : ContinuousOn (fun z : ℝ × Vec N => fderiv ℝ (fun t => F t z.2) z.1) (U ×ˢ K) := by
    apply ContinuousOn.congr (f := fun z => ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ (dF z))
    · exact fun z hz => ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).continuous.continuousAt.comp
        (hc z hz)).continuousWithinAt
    · exact fun z hz => (hdF z hz).hasFDerivAt.fderiv
  have hInt := hasFDerivAt_integral_of_continuousOn_fderiv (𝕜 := ℝ) (μ := volume) (F := F)
    (hU.mem_nhds h0U) hK hB ((measure_mono hBK).trans_lt hK.measure_lt_top).ne hBK
    (fun z hz => (continuous_regularChartJacobian.continuousAt.comp (hQ z hz.2)).continuousWithinAt)
    (fun x hx t ht => (hdF (t,x) ⟨ht,hx⟩).differentiableAt.differentiableWithinAt) hcont
  let DF (x : Vec N) := fderiv ℝ (fun t => F t x) 0
  have hev : (∫ x in B, DF x) 1 = ∫ x in B, DF x 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm DF).symm
  apply hInt.hasDerivAt.congr_deriv (hev.trans (setIntegral_congr_fun hB ?_))
  intro x hx
  change deriv (fun t => F t x) 0 = _
  simpa only [dF, hQ₀] using (hdF (0,x) ⟨h0U,hBK hx⟩).deriv

/-- A compact subchart's area differentiates along any independent source
velocity, with the Jacobian differential applied to its spatial derivative. -/
theorem hasDerivAt_integral_regularChartJacobian_variation
    (f V : Vec N → Vec D) {B K : Set (Vec N)} (hB : MeasurableSet B)
    (hBK : B ⊆ K) (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    HasDerivAt (fun t : ℝ => ∫ x in B, regularChartJacobian
      (fderiv ℝ (fun y => f y + t • V y) x))
      (∫ x in B, fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) 0 := by
  have h := hasDerivAt_integral_frameJacobian (fderiv ℝ f) (fderiv ℝ V) hB hBK hK
    (fun x hx => (hf x hx).continuousAt_fderiv one_ne_zero)
    (fun x hx => (hV x hx).continuousAt_fderiv one_ne_zero) hi
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => setIntegral_congr_fun hB fun x hx => ?_)
  exact congrArg regularChartJacobian
    (((hf x (hBK hx)).differentiableAt one_ne_zero).hasFDerivAt.add
      (((hV x (hBK hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul t)).fderiv

/-- The pointwise derivative along an independent source velocity is the
differential of the frame Jacobian in the direction of its spatial derivative. -/
theorem hasDerivAt_regularChartJacobian_variation (f V : Vec N → Vec D) {p : Vec N}
    (hf : DifferentiableAt ℝ f p) (hV : DifferentiableAt ℝ V p)
    (hi : Function.Injective (fderiv ℝ f p)) :
    HasDerivAt (fun t : ℝ => regularChartJacobian (fderiv ℝ (fun x => f x + t • V x) p))
      (fderiv ℝ regularChartJacobian (fderiv ℝ f p) (fderiv ℝ V p)) 0 := by
  let T := fderiv ℝ f p
  let H := fderiv ℝ V p
  have hl : HasDerivAt (fun t : ℝ => T + t • H) H 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const H |>.const_add T
  have hJ := (analyticAt_regularChartJacobian hi).differentiableAt.hasFDerivAt
  have heq : T + (0 : ℝ) • H = T := by
    apply ContinuousLinearMap.ext
    intro a
    change T a + (0 : ℝ) • H a = T a
    rw [zero_smul, add_zero]
  have h := hJ.comp_hasDerivAt_of_eq 0 hl heq.symm
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
  exact congrArg regularChartJacobian (hf.hasFDerivAt.add (hV.hasFDerivAt.const_smul t)).fderiv

/-- The derivative of chart area is the integral of the pointwise derivative
of the same varying area density. -/
theorem hasDerivAt_integral_regularChartJacobian_integral_deriv
    (f V : Vec N → Vec D) {B K : Set (Vec N)} (hB : MeasurableSet B)
    (hBK : B ⊆ K) (hK : IsCompact K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    let F := fun (t : ℝ) (x : Vec N) =>
      regularChartJacobian (fderiv ℝ (fun y => f y + t • V y) x)
    HasDerivAt (fun t => ∫ x in B, F t x) (∫ x in B, deriv (fun t => F t x) 0) 0 := by
  intro F
  apply (hasDerivAt_integral_regularChartJacobian_variation f V hB hBK hK hf hV hi).congr_deriv
  apply setIntegral_congr_fun hB
  intro x hx
  exact (hasDerivAt_regularChartJacobian_variation f V ((hf x (hBK hx)).differentiableAt one_ne_zero)
    ((hV x (hBK hx)).differentiableAt one_ne_zero) (hi x (hBK hx))).deriv.symm

/-- Differentiate the chart area along an ambient deformation and integrate
its tangential divergence over an arbitrary measurable subset of a compact subchart. -/
theorem hasDerivAt_integral_regularChartJacobian_chartVariation {S : Set (Vec D)}
    (e : OpenPartialHomeomorph (Vec N) S) {B K : Set (Vec N)} (hB : MeasurableSet B)
    (hBK : B ⊆ K) (hK : IsCompact K) (hKS : K ⊆ e.source)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 (fun y => (e y).val) x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ (fun y => (e y).val) x))
    (X : Vec D → Vec D) (hX : ∀ x ∈ K, ContDiffAt ℝ 1 X (e x).val) :
    let f := fun a => (e a).val
    HasDerivAt (fun t : ℝ => ∫ x in B, regularChartJacobian
      (fderiv ℝ (fun a => f a + t • X (f a)) x))
      (∫ x in B, regularChartJacobian (fderiv ℝ f x) * LinearMap.trace ℝ (Vec D)
        (((fderiv ℝ X (f x)).comp (tangentProjection S (f x))).toLinearMap)) 0 := by
  intro f
  let V := fun x => X (f x)
  have hV (x) (hx : x ∈ K) : ContDiffAt ℝ 1 V x := (hX x hx).comp x (hf x hx)
  apply (hasDerivAt_integral_regularChartJacobian_variation f V hB hBK hK hf hV hi).congr_deriv
  apply setIntegral_congr_fun hB
  intro x hx
  have hxK := hBK hx
  exact (hasDerivAt_regularChartJacobian_variation f V ((hf x hxK).differentiableAt one_ne_zero)
    ((hV x hxK).differentiableAt one_ne_zero) (hi x hxK)).unique
    (hasDerivAt_regularChartJacobian_chartVariation e (hKS hxK) (hf x hxK) (hi x hxK) X
      ((hX x hxK).differentiableAt one_ne_zero))

/-- The area difference over the whole chart can be differentiated when the
velocity has compact support relative to the chart. The initial chart may
have infinite total area. -/
theorem hasDerivAt_integral_regularChartJacobian_difference
    (f V : Vec N → Vec D) {Ω K : Set (Vec N)} (hΩ : MeasurableSet Ω)
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hsupp : tsupport V ∩ Ω ⊆ K)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (hV : ∀ x ∈ K, ContDiffAt ℝ 1 V x)
    (hi : ∀ x ∈ K, Function.Injective (fderiv ℝ f x)) :
    HasDerivAt (fun t : ℝ => ∫ x in Ω,
      regularChartJacobian (fderiv ℝ (fun y => f y + t • V y) x) -
      regularChartJacobian (fderiv ℝ f x))
      (∫ x in Ω, fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)) 0 := by
  let F (t : ℝ) (x : Vec N) := regularChartJacobian (fderiv ℝ (fun y => f y + t • V y) x)
  let J (x : Vec N) := regularChartJacobian (fderiv ℝ f x)
  let v (x : Vec N) := fderiv ℝ regularChartJacobian (fderiv ℝ f x) (fderiv ℝ V x)
  have hFint (t : ℝ) : IntegrableOn (F t) K := by
    apply ContinuousOn.integrableOn_compact hK
    intro x hx
    have h : ContDiffAt ℝ 1 (fun y => f y + t • V y) x :=
      (hf x hx).add ((hV x hx).const_smul t)
    exact (continuous_regularChartJacobian.continuousAt.comp (h.continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hJint : IntegrableOn J K := by
    apply ContinuousOn.integrableOn_compact hK
    exact fun x hx => (continuous_regularChartJacobian.continuousAt.comp
      ((hf x hx).continuousAt_fderiv one_ne_zero)).continuousWithinAt
  have hdeg (t : ℝ) (x : Vec N) (hx : x ∈ Ω \ K) : F t x - J x = 0 := by
    have hne : x ∉ tsupport V := fun h => hx.2 (hsupp ⟨h,hx.1⟩)
    have heq : (fun y => f y + t • V y) =ᶠ[𝓝 x] f := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hne] with y hy
      simp [show V y = 0 from hy]
    exact sub_eq_zero.mpr (congrArg regularChartJacobian heq.fderiv_eq)
  have hdiff (t : ℝ) : (∫ x in Ω, F t x - J x) = (∫ x in K, F t x) - ∫ x in K, J x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hKΩ (hdeg t)]
    exact integral_sub (hFint t) hJint
  have hvel : (∫ x in Ω, v x) = ∫ x in K, v x := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ hKΩ
    intro x hx
    have hne : x ∉ tsupport V := fun h => hx.2 (hsupp ⟨h,hx.1⟩)
    simp only [v, fderiv_of_notMem_tsupport ℝ hne, map_zero]
  have h := hasDerivAt_integral_regularChartJacobian_variation f V hK.measurableSet
    (Subset.rfl : K ⊆ K) hK hf hV hi
  exact ((h.sub_const (∫ x in K, J x)).congr_of_eventuallyEq
    (Eventually.of_forall hdiff)).congr_deriv hvel.symm

end Schauder.Analyticity
