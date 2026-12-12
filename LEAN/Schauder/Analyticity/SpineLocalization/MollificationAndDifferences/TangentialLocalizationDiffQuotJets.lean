import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators
import Schauder.LinkWeightedDerivatives

/-!
# Weighted base jets under signed tangential differences
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff ENat ENNReal

open private dirDeriv_tangentialDiffQuot dirDeriv_dirDeriv_tangentialDiffQuot
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotOperators

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a cylinder that fits after the axial shift, a signed difference
quotient has the same differentiability order as the original field. -/
theorem contDiffOn_tangentialDiffQuot {m : ℕ∞ω} (t : ℝ) (v : Vec n) {R S : ℝ}
    (hfit : ‖t • v‖ + R ≤ S) {u : Point n → E} (hu : ContDiffOn ℝ m u (cylinder n S)) :
    ContDiffOn ℝ m (tangentialDiffQuot t v u) (cylinder n R) := by
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  let T := spineRescale (t • v) 1
  have hT : ContDiff ℝ m T := by
    change ContDiff ℝ m (fun p : Point n => (1 * p.1, t • v + (1 : ℝ) • p.2))
    fun_prop
  have hMap : MapsTo T (cylinder n R) (cylinder n S) :=
    mapsTo_spineRescale_cylinder (t • v) zero_lt_one (by simpa only [one_mul] using hfit)
  exact ((hu.comp hT.contDiffOn hMap).sub (hu.mono hSub)).const_smul t⁻¹

/-- Every fixed signed step preserves boundedness on the cylinder where
its shifts fit. This bound supplies integrability in the weak identities. -/
theorem cylSup_tangentialDiffQuot_lt_top (t : ℝ) (v : Vec n) {R S : ℝ}
    (hfit : ‖t • v‖ + R ≤ S) {u : Point n → E} (hB : cylSup S u < ⊤) :
    cylSup R (tangentialDiffQuot t v u) < ⊤ := by
  have hRS : R ≤ S := (le_add_of_nonneg_left (norm_nonneg (t • v))).trans hfit
  have hSub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS) (Metric.ball_subset_ball hRS)
  refine lt_of_le_of_lt ?_ (show ENNReal.ofReal (‖t⁻¹‖ * (2 * (cylSup S u).toReal)) < ⊤ from
    ENNReal.ofReal_lt_top)
  refine iSup_le fun p => ENNReal.ofReal_le_ofReal ?_
  have ht := mapsTo_spineRescale_cylinder (t • v) zero_lt_one
    (show ‖t • v‖ + 1 * R ≤ S by simpa only [one_mul] using hfit) p.property
  rw [tangentialDiffQuot, norm_smul, two_mul]
  exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add
    (norm_le_toReal_cylSup hB ht) (norm_le_toReal_cylSup hB (hSub p.property)))) (norm_nonneg _)

/-- First base derivatives commute with signed tangential differences. -/
theorem cylGradient_tangentialDiffQuot (t : ℝ) (v : Vec n) {u : Point n → E} {p : Point n}
    (hp : ContDiffAt ℝ 1 u p) (hTp : ContDiffAt ℝ 1 u (spineRescale (t • v) 1 p)) :
    cylGradient (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (cylGradient u) p := by
  apply PiLp.ext
  intro i
  exact dirDeriv_tangentialDiffQuot t v (coordDir n i)
    (hp.differentiableAt one_ne_zero) (hTp.differentiableAt one_ne_zero)

/-- An arbitrary radial weight remains fixed under the axial shift. -/
theorem tangentialDiffQuot_radial_smul (t : ℝ) (v : Vec n)
    (b : ℝ → ℝ) (u : Point n → E) (p : Point n) :
    tangentialDiffQuot t v (fun q => b q.1 • u q) p =
      b p.1 • tangentialDiffQuot t v u p := by
  have hr : (spineRescale (t • v) 1 p).1 = p.1 := one_mul _
  simp only [tangentialDiffQuot, hr, ← smul_sub, smul_comm t⁻¹ (b p.1)]

/-- The (rD^2) array commutes with the difference quotient. -/
theorem weightedHessian_tangentialDiffQuot (t : ℝ) (v : Vec n) {u : Point n → E} {p : Point n}
    (hp : ContDiffAt ℝ 2 u p) (hTp : ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p)) :
    weightedHessian (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (weightedHessian u) p := by
  apply PiLp.ext
  intro i
  apply PiLp.ext
  intro j
  let w := dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u)
  change p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) (tangentialDiffQuot t v u)) p =
    tangentialDiffQuot t v (fun q => q.1 • w q) p
  exact (congrArg (p.1 • ·)
    (dirDeriv_dirDeriv_tangentialDiffQuot t v (coordDir n j) (coordDir n i) hp hTp)).trans
      (tangentialDiffQuot_radial_smul t v id w p).symm

/-- The degree-one first derivative commutes with the difference quotient. -/
theorem rCylGradient_tangentialDiffQuot (t : ℝ) (v : Vec n) {u : Point n → E} {p : Point n}
    (hp : ContDiffAt ℝ 1 u p) (hTp : ContDiffAt ℝ 1 u (spineRescale (t • v) 1 p)) :
    rCylGradient (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (rCylGradient u) p := by
  unfold rCylGradient
  rw [cylGradient_tangentialDiffQuot t v hp hTp]
  exact (tangentialDiffQuot_radial_smul t v id (cylGradient u) p).symm

/-- The degree-one second derivative commutes with the difference quotient. -/
theorem rSqCylHessian_tangentialDiffQuot (t : ℝ) (v : Vec n) {u : Point n → E} {p : Point n}
    (hp : ContDiffAt ℝ 2 u p) (hTp : ContDiffAt ℝ 2 u (spineRescale (t • v) 1 p)) :
    rSqCylHessian (tangentialDiffQuot t v u) p = tangentialDiffQuot t v (rSqCylHessian u) p := by
  unfold rSqCylHessian
  rw [weightedHessian_tangentialDiffQuot t v hp hTp]
  exact (tangentialDiffQuot_radial_smul t v id (weightedHessian u) p).symm

end Schauder.Analyticity
