import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolution
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Cylinder derivatives of tangential convolution
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff ENat

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem isOpen_cylinder (n : ℕ) (R : ℝ) : IsOpen (cylinder n R) :=
  isOpen_Ioo.prod Metric.isOpen_ball

private theorem mapsTo_spineShift_ball {ℓ R S : ℝ} (hfit : ℓ + R ≤ S)
    {a : Vec n} (ha : a ∈ Metric.closedBall 0 ℓ) :
    MapsTo (spineRescale a 1) (cylinder n R) (cylinder n S) := by
  have haNorm : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  apply mapsTo_spineRescale_cylinder a zero_lt_one
  rw [one_mul]
  exact (add_le_add haNorm (le_refl R)).trans hfit

private theorem contDiff_spineShift_prod {m : ℕ∞ω} :
    ContDiff ℝ m (fun q : Point n × Vec n => spineRescale q.2 1 q.1) := by
  simp only [spineRescale, one_mul, one_smul]
  fun_prop

private theorem hasFDerivAt_spineShift (a : Vec n) (p : Point n) :
    HasFDerivAt (spineRescale a 1) (ContinuousLinearMap.id ℝ (Point n)) p := by
  have h : spineRescale a 1 = fun x : Point n => (0, a) + x := by
    funext x
    change (1 * x.1, a + (1 : ℝ) • x.2) = (0 + x.1, a + x.2)
    rw [one_mul, one_smul, zero_add]
  rw [h]
  exact (hasFDerivAt_id p).const_add (0, a)

omit [CompleteSpace E] in
/-- Compactly supported tangential averaging preserves the full cylinder
regularity at every finite order shared by the kernel and the field. -/
theorem contDiffOn_tangentialConvolve {m : ℕ∞} (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : ContDiff ℝ m K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ m u (cylinder n S)) :
    ContDiffOn ℝ m (tangentialConvolve ℓ K u) (cylinder n R) := by
  let A := Metric.closedBall (0 : Vec n) ℓ
  let F (p : Point n) (a : Vec n) := K a • u (spineRescale a 1 p)
  have hShift : MapsTo (fun q : Point n × Vec n => spineRescale q.2 1 q.1)
      (cylinder n R ×ˢ A) (cylinder n S) := by
    intro q hq
    exact mapsTo_spineShift_ball hfit hq.2 hq.1
  have hF : ContDiffOn ℝ m (Function.uncurry F) (cylinder n R ×ˢ A) :=
    (hK.comp contDiff_snd).contDiffOn.smul
      (hu.comp contDiff_spineShift_prod.contDiffOn hShift)
  have hA : IsCompact A := isCompact_closedBall _ _
  exact hF.parametric_integral (isOpen_cylinder n R) hA Subset.rfl hA.measure_lt_top.ne

/-- Differentiation in the cylinder variables passes through the tangential
integral. Continuity of the kernel suffices for this identity. -/
theorem hasFDerivAt_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    HasFDerivAt (tangentialConvolve ℓ K u) (tangentialConvolve ℓ K (fderiv ℝ u) p) p := by
  let A := Metric.closedBall (0 : Vec n) ℓ
  let F (x : Point n) (a : Vec n) := K a • u (spineRescale a 1 x)
  have hShift : MapsTo (fun q : Point n × Vec n => spineRescale q.2 1 q.1)
      (cylinder n R ×ˢ A) (cylinder n S) := by
    intro q hq
    exact mapsTo_spineShift_ball hfit hq.2 hq.1
  have hShiftC := (contDiff_spineShift_prod (n := n) (m := 1)).continuous
  have hDer (x : Point n) (hx : x ∈ cylinder n R) (a : Vec n) (ha : a ∈ A) :
      HasFDerivAt (fun y => F y a) (K a • fderiv ℝ u (spineRescale a 1 x)) x := by
    have hxa := mapsTo_spineShift_ball hfit ha hx
    have hd := (hu.contDiffAt ((isOpen_cylinder n S).mem_nhds hxa)).differentiableAt one_ne_zero
    rw [← ContinuousLinearMap.comp_id (fderiv ℝ u (spineRescale a 1 x))]
    exact (hd.hasFDerivAt.comp x (hasFDerivAt_spineShift a x)).const_smul (K a)
  have hF : ContinuousOn (Function.uncurry F) (cylinder n R ×ˢ A) :=
    (hK.comp continuous_snd).continuousOn.smul (hu.continuousOn.comp hShiftC.continuousOn hShift)
  have hu' : ContinuousOn (fderiv ℝ u) (cylinder n S) :=
    (hu.fderiv_of_isOpen (isOpen_cylinder n S) (m := 0) (by norm_num)).continuousOn
  have hF' : ContinuousOn (fun q : Point n × Vec n => fderiv ℝ (fun y => F y q.2) q.1)
      (cylinder n R ×ˢ A) := by
    have hC : ContinuousOn (fun q : Point n × Vec n =>
        K q.2 • fderiv ℝ u (spineRescale q.2 1 q.1)) (cylinder n R ×ˢ A) :=
      (hK.comp continuous_snd).continuousOn.smul (hu'.comp hShiftC.continuousOn hShift)
    exact hC.congr fun q hq => (hDer q.1 hq.1 q.2 hq.2).fderiv
  have hA : IsCompact A := isCompact_closedBall _ _
  have hi := hasFDerivAt_integral_of_continuousOn_fderiv
    (μ := (volume : Measure (Vec n))) (F := F) ((isOpen_cylinder n R).mem_nhds hp)
    hA hA.measurableSet hA.measure_lt_top.ne (Subset.rfl : A ⊆ A) hF
    (fun a ha x hx => (hDer x hx a ha).differentiableAt.differentiableWithinAt) hF'
  have hEq : (∫ a in A, fderiv ℝ (fun y => F y a) p) =
      tangentialConvolve ℓ K (fderiv ℝ u) p :=
    setIntegral_congr_fun hA.measurableSet fun a ha => (hDer p hp a ha).fderiv
  rw [hEq] at hi
  exact hi

/-- First directional derivatives commute with tangential convolution. -/
theorem dirDeriv_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S) (v : Point n)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    dirDeriv v (tangentialConvolve ℓ K u) p = tangentialConvolve ℓ K (dirDeriv v u) p := by
  have hder := hasFDerivAt_tangentialConvolve ℓ K hK hfit hu hp
  have hu' : ContinuousOn (fderiv ℝ u) (cylinder n S) :=
    (hu.fderiv_of_isOpen (isOpen_cylinder n S) (m := 0) (by norm_num)).continuousOn
  have hi := integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu' hp
  change fderiv ℝ (tangentialConvolve ℓ K u) p v = _
  rw [hder.fderiv]
  exact ((ContinuousLinearMap.apply ℝ E v).integral_comp_comm hi).symm

/-- Second directional derivatives commute with tangential convolution. -/
theorem dirDeriv_dirDeriv_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S) (v w : Point n)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    dirDeriv v (dirDeriv w (tangentialConvolve ℓ K u)) p =
      tangentialConvolve ℓ K (dirDeriv v (dirDeriv w u)) p := by
  have hmem : ∀ᶠ q in nhds p, q ∈ cylinder n R := (isOpen_cylinder n R).mem_nhds hp
  have hnear : dirDeriv w (tangentialConvolve ℓ K u) =ᶠ[nhds p]
      tangentialConvolve ℓ K (dirDeriv w u) :=
    hmem.mono fun _ hq =>
      dirDeriv_tangentialConvolve ℓ K hK hfit w (hu.of_le (by norm_num)) hq
  have huw : ContDiffOn ℝ 1 (dirDeriv w u) (cylinder n S) :=
    (hu.fderiv_of_isOpen (isOpen_cylinder n S) (m := 1) (by norm_num)).clm_apply contDiffOn_const
  calc
    _ = dirDeriv v (tangentialConvolve ℓ K (dirDeriv w u)) p :=
      congrArg (fun L : Point n →L[ℝ] E => L v) hnear.fderiv_eq
    _ = _ := dirDeriv_tangentialConvolve ℓ K hK hfit v huw hp

end Schauder.Analyticity
