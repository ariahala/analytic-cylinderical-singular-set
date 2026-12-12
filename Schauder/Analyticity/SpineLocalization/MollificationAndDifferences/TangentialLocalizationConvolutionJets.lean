import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionOperators
import Schauder.LinkWeightedDerivatives

/-!
# Weighted base jets under tangential convolution
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A bounded linear map on the target commutes with the integral over axial shifts. -/
theorem tangentialConvolve_apply_clm (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S) (L : E →L[ℝ] F)
    {u : Point n → E} (hu : ContinuousOn u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    L (tangentialConvolve ℓ K u p) = tangentialConvolve ℓ K (L ∘ u) p := by
  have hi := integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp
  unfold tangentialConvolve
  rw [← L.integral_comp_comm hi]
  simp only [Function.comp_apply, map_smul]

omit [CompleteSpace E] in
private theorem continuousOn_dirDeriv_of_contDiffOn {R : ℝ} {u : Point n → E}
    (hu : ContDiffOn ℝ 1 u (cylinder n R)) (v : Point n) :
    ContinuousOn (dirDeriv v u) (cylinder n R) :=
  (hu.fderiv_of_isOpen (isOpen_Ioo.prod Metric.isOpen_ball) (m := 0) (by norm_num)).continuousOn.clm_apply
    continuousOn_const

private theorem continuousOn_dirDeriv_dirDeriv_of_contDiffOn {R : ℝ} {u : Point n → E}
    (hu : ContDiffOn ℝ 2 u (cylinder n R)) (v w : Point n) :
    ContinuousOn (dirDeriv v (dirDeriv w u)) (cylinder n R) :=
  continuousOn_dirDeriv_of_contDiffOn
    ((hu.fderiv_of_isOpen (isOpen_Ioo.prod Metric.isOpen_ball) (m := 1) (by norm_num)).clm_apply
      contDiffOn_const) v

/-- The first-derivative array is averaged in its Euclidean sum-of-squares carrier. -/
theorem cylGradient_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    cylGradient (tangentialConvolve ℓ K u) p = tangentialConvolve ℓ K (cylGradient u) p := by
  have hg : ContinuousOn (cylGradient u) (cylinder n S) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (n + 1) => E)).symm.continuous.comp_continuousOn
    exact continuousOn_pi.mpr fun i => continuousOn_dirDeriv_of_contDiffOn hu (coordDir n i)
  ext i
  let L : PiLp 2 (fun _ : Fin (n + 1) => E) →L[ℝ] E := PiLp.proj 2 _ i
  change dirDeriv (coordDir n i) (tangentialConvolve ℓ K u) p =
    L (tangentialConvolve ℓ K (cylGradient u) p)
  rw [tangentialConvolve_apply_clm ℓ K hK hfit L hg hp]
  exact dirDeriv_tangentialConvolve ℓ K hK hfit (coordDir n i) hu hp

/-- The factor `r` is constant over the tangential integral for the Hessian array. -/
theorem weightedHessian_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    weightedHessian (tangentialConvolve ℓ K u) p = tangentialConvolve ℓ K (weightedHessian u) p := by
  let J := Fin (n + 1)
  let G := PiLp 2 (fun _ : J => E)
  have hh : ContinuousOn (weightedHessian u) (cylinder n S) := by
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => G)).symm.continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : J => E)).symm.continuous.comp_continuousOn
    exact continuousOn_pi.mpr fun j => continuous_fst.continuousOn.smul
      (continuousOn_dirDeriv_dirDeriv_of_contDiffOn hu (coordDir n i) (coordDir n j))
  ext i j
  let L : PiLp 2 (fun _ : J => G) →L[ℝ] E :=
    (PiLp.proj 2 (fun _ : J => E) j).comp (PiLp.proj 2 (fun _ : J => G) i)
  let h := dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u)
  change p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) (tangentialConvolve ℓ K u)) p =
    L (tangentialConvolve ℓ K (weightedHessian u) p)
  rw [tangentialConvolve_apply_clm ℓ K hK hfit L hh hp]
  change p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) (tangentialConvolve ℓ K u)) p =
    tangentialConvolve ℓ K (fun q => q.1 • h q) p
  exact (congrArg (p.1 • ·) (dirDeriv_dirDeriv_tangentialConvolve ℓ K hK hfit _ _ hu hp)).trans
    (tangentialConvolve_radial_smul ℓ K id h p).symm

/-- The weighted first-derivative array of the degree-one coefficient commutes with convolution. -/
theorem rCylGradient_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 1 u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    rCylGradient (tangentialConvolve ℓ K u) p = tangentialConvolve ℓ K (rCylGradient u) p := by
  unfold rCylGradient
  rw [cylGradient_tangentialConvolve ℓ K hK hfit hu hp]
  exact (tangentialConvolve_radial_smul ℓ K id (cylGradient u) p).symm

/-- The twice-weighted Hessian array of the degree-one coefficient commutes with convolution. -/
theorem rSqCylHessian_tangentialConvolve (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    rSqCylHessian (tangentialConvolve ℓ K u) p = tangentialConvolve ℓ K (rSqCylHessian u) p := by
  unfold rSqCylHessian
  rw [weightedHessian_tangentialConvolve ℓ K hK hfit hu hp]
  exact (tangentialConvolve_radial_smul ℓ K id (weightedHessian u) p).symm

end Schauder.Analyticity
