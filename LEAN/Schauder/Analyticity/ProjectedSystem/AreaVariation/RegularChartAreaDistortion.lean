import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Local Hausdorff-area distortion of a regular chart -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

variable {N D : ℕ}

/-- A chord inequality between two parametrizations compares the Hausdorff areas
of their images, even for nonmeasurable sets and noninjective parametrizations. -/
theorem hausdorffArea_image_le_of_dist_le {X : Type*} (N : ℕ) (f g : X → Vec D)
    (S : Set X) (L : ℝ≥0)
    (h : ∀ x ∈ S, ∀ y ∈ S, dist (f x) (f y) ≤ L * dist (g x) (g y)) :
    hausdorffArea N (f '' S) ≤ (L : ℝ≥0∞)^N * hausdorffArea N (g '' S) := by
  classical
  let F (z : Vec D) := if hz : z ∈ g '' S then f hz.choose else 0
  have hF (x : X) (hx : x ∈ S) : F (g x) = f x := by
    have hz : g x ∈ g '' S := mem_image_of_mem g hx
    simp only [F, dite_eq_left hz]
    apply dist_eq_zero.mp
    apply le_antisymm _ (dist_nonneg ..)
    simpa only [hz.choose_spec.2, dist_self, mul_zero] using
      h hz.choose hz.choose_spec.1 x hx
  have hLip : LipschitzOnWith L F (g '' S) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    simpa only [hF x hx, hF y hy] using h x hx y hy
  have himage : F '' (g '' S) = f '' S := by
    rw [image_image]
    exact image_congr hF
  have hH := hLip.hausdorffMeasure_image_le (Nat.cast_nonneg N : 0 ≤ (N : ℝ))
  rw [himage, ENNReal.rpow_natCast] at hH
  simp only [hausdorffArea, smul_apply, smul_eq_mul]
  rw [mul_left_comm ((L : ℝ≥0∞)^N)]
  exact mul_le_mul_right hH _

/-- On a source ball about a regular point, both chord distortions between the
chart and its frozen differential are bounded by any prescribed factor above one. -/
theorem exists_ball_dist_image_bounds (f : Vec N → Vec D) {p : Vec N}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    (L : ℝ≥0) (hL : 1 < L) :
    ∃ r > 0, ∀ x ∈ ball p r, ∀ y ∈ ball p r,
      dist (f x) (f y) ≤ L * dist (fderiv ℝ f p x) (fderiv ℝ f p y) ∧
      dist (fderiv ℝ f p x) (fderiv ℝ f p y) ≤ L * dist (f x) (f y) := by
  let T := fderiv ℝ f p
  have hInd : Topology.IsInducing T :=
    (LinearMap.isClosedEmbedding_of_injective (f := T.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hi)).isEmbedding.isInducing
  have hstrict : HasStrictFDerivAt f T p := hf.hasStrictFDerivAt_fderiv one_ne_zero
  have hL' : 1 < (L : ℝ) := hL
  have hLpos : 0 < (L : ℝ) := zero_lt_one.trans hL'
  let η := min ((L : ℝ) - 1) (((L : ℝ) - 1) / L)
  have hη : 0 < η := lt_min (sub_pos.mpr hL') (div_pos (sub_pos.mpr hL') hLpos)
  obtain ⟨U,hU,hpU,hb⟩ :=
    exists_nhds_square ((hstrict.isEquivalent_sub hInd).isLittleO.bound hη)
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hpU)
  refine ⟨r,hr,?_⟩
  intro x hx y hy
  have he := hb (mk_mem_prod (hball hx) (hball hy))
  change ‖f x - f y - T (x-y)‖ ≤ η * ‖T (x-y)‖ at he
  let a := f x - f y
  let b := T x - T y
  rw [map_sub] at he
  change ‖a-b‖ ≤ η * ‖b‖ at he
  change dist (f x) (f y) ≤ L * dist (T x) (T y) ∧ _
  simp only [dist_eq_norm]
  change ‖a‖ ≤ L * ‖b‖ ∧ ‖b‖ ≤ L * ‖a‖
  have hab := norm_sub_norm_le a b
  have hba := norm_sub_norm_le b a
  rw [norm_sub_rev b a] at hba
  constructor
  · have hη' := mul_le_mul_of_nonneg_right (min_le_left _ _ : η ≤ L - 1) (norm_nonneg b)
    linarith
  · have hη' := mul_le_mul_of_nonneg_right
      ((le_div_iff₀ hLpos).mp (min_le_right _ _ : η ≤ ((L : ℝ)-1)/L)) (norm_nonneg b)
    have he' := mul_le_mul_of_nonneg_left (hba.trans he) hLpos.le
    linarith only [hη', he']

/-- On the same ball, the chart image and the image by the frozen derivative
have Hausdorff areas comparable within the factor `L^N`. -/
theorem exists_ball_hausdorffArea_image_comparison (f : Vec N → Vec D) {p : Vec N}
    (hf : ContDiffAt ℝ 1 f p) (hi : Function.Injective (fderiv ℝ f p))
    (L : ℝ≥0) (hL : 1 < L) :
    ∃ r > 0, ∀ S ⊆ ball p r,
      hausdorffArea N (f '' S) ≤ (L : ℝ≥0∞)^N * hausdorffArea N ((fderiv ℝ f p) '' S) ∧
      hausdorffArea N ((fderiv ℝ f p) '' S) ≤ (L : ℝ≥0∞)^N * hausdorffArea N (f '' S) := by
  obtain ⟨r,hr,h⟩ := exists_ball_dist_image_bounds f hf hi L hL
  refine ⟨r,hr,fun S hS => ⟨?_,?_⟩⟩
  · exact hausdorffArea_image_le_of_dist_le N _ _ S L fun x hx y hy => (h x (hS hx) y (hS hy)).1
  · exact hausdorffArea_image_le_of_dist_le N _ _ S L fun x hx y hy => (h x (hS hx) y (hS hy)).2

end Schauder.Analyticity
