import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionDerivatives

/-!
# Model equations under tangential convolution
-/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- Tangential convolution commutes with scalar weights that depend only on
the radial coordinate. -/
theorem tangentialConvolve_radial_smul (ℓ : ℝ) (K : Vec n → ℝ)
    (b : ℝ → ℝ) (u : Point n → E) (p : Point n) :
    tangentialConvolve ℓ K (fun q => b q.1 • u q) p =
      b p.1 • tangentialConvolve ℓ K u p := by
  unfold tangentialConvolve
  calc
    _ = ∫ a in Metric.closedBall (0 : Vec n) ℓ, b p.1 • (K a • u (spineRescale a 1 p)) := by
      apply integral_congr_ae (Eventually.of_forall fun a => ?_)
      have hrad : (spineRescale a 1 p).1 = p.1 := one_mul _
      change K a • (b (spineRescale a 1 p).1 • u (spineRescale a 1 p)) = _
      rw [hrad, smul_comm (K a)]
    _ = _ := integral_smul _ _

omit [CompleteSpace E] in
private theorem tangentialConvolve_add (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u v : Point n → E} (hu : ContinuousOn u (cylinder n S))
    (hv : ContinuousOn v (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K (fun q => u q + v q) p =
      tangentialConvolve ℓ K u p + tangentialConvolve ℓ K v p := by
  simp only [tangentialConvolve, smul_add]
  exact integral_add (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp)
    (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hv hp)

omit [CompleteSpace E] in
/-- Tangential convolution is linear on fields continuous in the data cylinder. -/
theorem tangentialConvolve_sub (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u v : Point n → E} (hu : ContinuousOn u (cylinder n S))
    (hv : ContinuousOn v (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K (fun q => u q - v q) p =
      tangentialConvolve ℓ K u p - tangentialConvolve ℓ K v p := by
  simp only [tangentialConvolve, smul_sub]
  exact integral_sub (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hu hp)
    (integrableOn_tangentialConvolve_integrand ℓ K hK hfit hv hp)

omit [CompleteSpace E] in
private theorem tangentialConvolve_sum (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    (u : Fin n → Point n → E) (hu : ∀ i, ContinuousOn (u i) (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K (fun q => ∑ i, u i q) p =
      ∑ i, tangentialConvolve ℓ K (u i) p := by
  simp only [tangentialConvolve, Finset.smul_sum]
  apply integral_finsetSum
  intro i _
  exact integrableOn_tangentialConvolve_integrand ℓ K hK hfit (hu i) hp

private theorem modelOp_tangentialConvolve (b ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    dirDeriv (radialDir n) (dirDeriv (radialDir n) (tangentialConvolve ℓ K u)) p +
        (b / p.1) • dirDeriv (radialDir n) (tangentialConvolve ℓ K u) p +
        ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) (tangentialConvolve ℓ K u)) p =
      tangentialConvolve ℓ K (fun q =>
        dirDeriv (radialDir n) (dirDeriv (radialDir n) u) q +
          (b / q.1) • dirDeriv (radialDir n) u q +
          ∑ i : Fin n, dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u) q) p := by
  have hS : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have h₁ (v : Point n) : ContDiffOn ℝ 1 (dirDeriv v u) (cylinder n S) :=
    (hu.fderiv_of_isOpen hS (m := 1) (by norm_num)).clm_apply contDiffOn_const
  have h₂ (v : Point n) : ContinuousOn (dirDeriv v (dirDeriv v u)) (cylinder n S) :=
    ((h₁ v).fderiv_of_isOpen hS (m := 0) (by norm_num)).continuousOn.clm_apply
      continuousOn_const
  let a (q : Point n) := b / q.1
  let r := dirDeriv (radialDir n) u
  let rr := dirDeriv (radialDir n) r
  let yy (i : Fin n) := dirDeriv (tangentDir i) (dirDeriv (tangentDir i) u)
  have ha : ContinuousOn a (cylinder n S) :=
    continuousOn_const.div continuous_fst.continuousOn fun _ hq => hq.1.1.ne'
  have hrad : ContinuousOn (fun q => a q • r q) (cylinder n S) :=
    ha.smul (h₁ (radialDir n)).continuousOn
  have hr₂ : ContinuousOn rr (cylinder n S) := h₂ (radialDir n)
  have hy₂ (i : Fin n) : ContinuousOn (yy i) (cylinder n S) := h₂ (tangentDir i)
  have hsum : ContinuousOn (fun q => ∑ i, yy i q) (cylinder n S) :=
    continuousOn_finsetSum _ fun i _ => hy₂ i
  simp only [dirDeriv_dirDeriv_tangentialConvolve ℓ K hK hfit _ _ hu hp,
    dirDeriv_tangentialConvolve ℓ K hK hfit _ (hu.of_le (by norm_num)) hp]
  change tangentialConvolve ℓ K rr p + a p • tangentialConvolve ℓ K r p +
      ∑ i, tangentialConvolve ℓ K (yy i) p =
    tangentialConvolve ℓ K (fun q => rr q + a q • r q + ∑ i, yy i q) p
  have hrsum : ContinuousOn (fun q => rr q + a q • r q) (cylinder n S) := hr₂.add hrad
  rw [tangentialConvolve_add ℓ K hK hfit hrsum hsum hp,
    tangentialConvolve_add ℓ K hK hfit hr₂ hrad hp,
    tangentialConvolve_sum ℓ K hK hfit yy hy₂ hp,
    tangentialConvolve_radial_smul ℓ K (fun x => b / x) r p]

/-- The pointwise translation operator commutes with convolution. -/
theorem translationOp_tangentialConvolve (k : ℕ) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    translationOp k (tangentialConvolve ℓ K u) p =
      tangentialConvolve ℓ K (translationOp k u) p :=
  modelOp_tangentialConvolve ((k : ℝ) - 1) ℓ K hK hfit hu hp

/-- The pointwise degree-one operator commutes with convolution. -/
theorem degreeOneOp_tangentialConvolve (k : ℕ) (ℓ : ℝ) (K : Vec n → ℝ)
    (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {u : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    {p : Point n} (hp : p ∈ cylinder n R) :
    degreeOneOp k (tangentialConvolve ℓ K u) p =
      tangentialConvolve ℓ K (degreeOneOp k u) p :=
  modelOp_tangentialConvolve ((k : ℝ) + 1) ℓ K hK hfit hu hp

end Schauder.Analyticity
