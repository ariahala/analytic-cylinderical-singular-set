import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionOperators
import Schauder.Estimates.Translation.TranslationJetLinearity

/-!
# Pointwise low-mode equations for the convolution remainder
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private theorem pointwise_model_equation_remainder
    (op : (Point n → E) → Point n → E) (b : ℝ → ℝ)
    {ℓ R S : ℝ} (hℓ : 0 ≤ ℓ) (hfit : ℓ + R ≤ S) (K : Vec n → ℝ) (hK : ContDiff ℝ 2 K)
    {u f : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, op u p = b p.1 • f p)
    (hSub : ∀ (u v : Point n → E) (p : Point n), ContDiffAt ℝ 2 u p → ContDiffAt ℝ 2 v p →
      op (u - v) p = op u p - op v p)
    (hConv : ∀ p ∈ cylinder n R, op (tangentialConvolve ℓ K u) p =
      tangentialConvolve ℓ K (op u) p) {p : Point n} (hp : p ∈ cylinder n R) :
    op (u - tangentialConvolve ℓ K u) p = b p.1 • (f p - tangentialConvolve ℓ K f p) := by
  have hRS : R ≤ S := (le_add_of_nonneg_left hℓ).trans hfit
  have hpS : p ∈ cylinder n S := ⟨⟨hp.1.1, hp.1.2.trans_le hRS⟩, Metric.ball_subset_ball hRS hp.2⟩
  have hR : IsOpen (cylinder n R) := isOpen_Ioo.prod Metric.isOpen_ball
  have hS : IsOpen (cylinder n S) := isOpen_Ioo.prod Metric.isOpen_ball
  have hc : ContDiffOn ℝ 2 (tangentialConvolve ℓ K u) (cylinder n R) :=
    contDiffOn_tangentialConvolve ℓ K hK hfit hu
  have heq : tangentialConvolve ℓ K (op u) p =
      tangentialConvolve ℓ K (fun q => b q.1 • f q) p := by
    unfold tangentialConvolve
    apply setIntegral_congr_fun measurableSet_closedBall
    intro a ha
    have hn : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
    have haS : spineRescale a 1 p ∈ cylinder n S :=
      mapsTo_spineRescale_cylinder a zero_lt_one (by linarith only [hn, hfit]) hp
    exact congrArg (K a • ·) (hEq _ haS)
  rw [hSub _ _ p (hu.contDiffAt (hS.mem_nhds hpS)) (hc.contDiffAt (hR.mem_nhds hp)),
    hEq p hpS, hConv p hp, heq, tangentialConvolve_radial_smul ℓ K b f p, smul_sub]

/-- Subtracting the tangential average gives the translation equation with
the corresponding remainder of the source. -/
theorem translationOp_tangentialConvolve_remainder (k : ℕ) {ℓ R S : ℝ}
    (hℓ : 0 ≤ ℓ) (hfit : ℓ + R ≤ S) (K : Vec n → ℝ) (hK : ContDiff ℝ 2 K)
    {u f : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, translationOp k u p = p.1⁻¹ • f p)
    {p : Point n} (hp : p ∈ cylinder n R) :
    translationOp k (u - tangentialConvolve ℓ K u) p =
      p.1⁻¹ • (f p - tangentialConvolve ℓ K f p) :=
  pointwise_model_equation_remainder (translationOp k) Inv.inv hℓ hfit K hK hu hEq
    (fun u v _ => translationOp_sub k u v)
    (fun _ hp => translationOp_tangentialConvolve k ℓ K hK.continuous hfit hu hp) hp

private theorem degreeOneOp_eq_translationOp_add_two (k : ℕ) :
    degreeOneOp (n := n) (E := E) k = translationOp (k + 2) := by
  have h : ((k : ℝ) + 1) = ((k + 2 : ℕ) : ℝ) - 1 := by push_cast; ring
  funext u p
  simp only [degreeOneOp, translationOp, h]

/-- Subtracting the tangential average gives the degree-one equation with
the corresponding remainder of the source. -/
theorem degreeOneOp_tangentialConvolve_remainder (k : ℕ) {ℓ R S : ℝ}
    (hℓ : 0 ≤ ℓ) (hfit : ℓ + R ≤ S) (K : Vec n → ℝ) (hK : ContDiff ℝ 2 K)
    {u f : Point n → E} (hu : ContDiffOn ℝ 2 u (cylinder n S))
    (hEq : ∀ p ∈ cylinder n S, degreeOneOp k u p = (p.1 ^ 2)⁻¹ • f p)
    {p : Point n} (hp : p ∈ cylinder n R) :
    degreeOneOp k (u - tangentialConvolve ℓ K u) p =
      (p.1 ^ 2)⁻¹ • (f p - tangentialConvolve ℓ K f p) :=
  pointwise_model_equation_remainder (degreeOneOp k) (fun r => (r ^ 2)⁻¹) hℓ hfit K hK hu hEq
    (fun u v p hu hv => by
      rw [degreeOneOp_eq_translationOp_add_two]
      exact translationOp_sub (k + 2) u v hu hv)
    (fun _ hp => degreeOneOp_tangentialConvolve k ℓ K hK.continuous hfit hu hp) hp

end Schauder.Analyticity
