import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartAreaDistortion
import Mathlib.Analysis.Calculus.MeanValue

/-! # Quadratic model height above a frozen tangent plane -/

namespace Schauder.Analyticity

open Metric Set
open scoped RealInnerProductSpace

variable {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {d D : ℕ}

/-- A Lipschitz chart differential gives a quadratic error above its frozen
linearization on a convex chart core. -/
theorem norm_frozenChartLinearization_error_le_sq
    {f : X → E} {Dφ : X → X →L[ℝ] E} {s : Set X} (hs : Convex ℝ s)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ s, HasFDerivAt f (Dφ x) x)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ‖Dφ x - Dφ y‖ ≤ L * ‖x - y‖)
    {p q : X} (hp : p ∈ s) (hq : q ∈ s) :
    ‖f q - f p - Dφ p (q - p)‖ ≤ L * ‖q - p‖ ^ 2 := by
  let U := s ∩ closedBall p ‖q - p‖
  have hpU : p ∈ U := ⟨hp, mem_closedBall_self (norm_nonneg _)⟩
  have hqU : q ∈ U := ⟨hq, by rw [mem_closedBall, dist_eq_norm]⟩
  have hBound (x : X) (hx : x ∈ U) : ‖Dφ x - Dφ p‖ ≤ L * ‖q - p‖ := by
    have hxRadius : ‖x - p‖ ≤ ‖q - p‖ := by simpa only [mem_closedBall, dist_eq_norm] using hx.2
    exact (hLip x hx.1 p hp).trans (mul_le_mul_of_nonneg_left hxRadius hL)
  calc
    _ ≤ (L * ‖q - p‖) * ‖q - p‖ :=
      (hs.inter (convex_closedBall p ‖q - p‖)).norm_image_sub_le_of_norm_hasFDerivWithin_le'
        (s := U) (φ := Dφ p) (f' := Dφ) (fun x hx => (hf x hx.1).hasFDerivWithinAt) hBound hpU hqU
    _ = _ := by ring

/-- The height of an ambient point over the frozen tangent plane is bounded
by its distance to a model witness plus the quadratic chart error. -/
theorem norm_frozenChartNormalProjection_le_dist_add_sq
    {f : X → Vec D} {Dφ : X → X →L[ℝ] Vec D} {s : Set X} (hs : Convex ℝ s)
    {L : ℝ} (hL : 0 ≤ L) (hf : ∀ x ∈ s, HasFDerivAt f (Dφ x) x)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ‖Dφ x - Dφ y‖ ≤ L * ‖x - y‖)
    {p q : X} (hp : p ∈ s) (hq : q ∈ s) (x : Vec D) :
    ‖(Dφ p).rangeᗮ.starProjection (x - f p)‖ ≤ dist x (f q) + L * ‖q - p‖ ^ 2 := by
  let T := (Dφ p).range
  let Q := Tᗮ.starProjection
  have hZero : Q (Dφ p (q - p)) = 0 :=
    T.starProjection_orthogonal_apply_eq_zero ⟨q - p, rfl⟩
  have hProjectionError : Q (f q - f p - Dφ p (q - p)) = Q (f q - f p) := by
    rw [map_sub Q (f q - f p) _, hZero, sub_zero]
  have hSplit : Q (x - f p) = Q (x - f q) + Q (f q - f p - Dφ p (q - p)) := by
    rw [hProjectionError]
    simp only [map_sub]
    abel
  calc
    _ = ‖Q (x - f q) + Q (f q - f p - Dφ p (q - p))‖ := congrArg norm hSplit
    _ ≤ ‖Q (x - f q)‖ + ‖Q (f q - f p - Dφ p (q - p))‖ := norm_add_le _ _
    _ ≤ ‖x - f q‖ + ‖f q - f p - Dφ p (q - p)‖ :=
      add_le_add (Tᗮ.norm_starProjection_apply_le _) (Tᗮ.norm_starProjection_apply_le _)
    _ ≤ _ := by
      rw [dist_eq_norm]
      exact add_le_add_right (norm_frozenChartLinearization_error_le_sq hs hL hf hLip hp hq) _

/-- An inverse chord bound converts the model witness's chart separation to
ambient distances from the tested point to the model witness and patch center. -/
theorem norm_frozenChartNormalProjection_le_dist_add_sq_of_inverseChord
    {f : X → Vec D} {Dφ : X → X →L[ℝ] Vec D} {s : Set X} (hs : Convex ℝ s)
    {L B : ℝ} (hL : 0 ≤ L) (hB : 0 ≤ B) (hf : ∀ x ∈ s, HasFDerivAt f (Dφ x) x)
    (hLip : ∀ x ∈ s, ∀ y ∈ s, ‖Dφ x - Dφ y‖ ≤ L * ‖x - y‖)
    {p q : X} (hp : p ∈ s) (hq : q ∈ s)
    (hInv : ‖q - p‖ ≤ B * dist (f q) (f p)) (x : Vec D) :
    ‖(Dφ p).rangeᗮ.starProjection (x - f p)‖ ≤
      dist x (f q) + L * (B * (dist x (f p) + dist x (f q))) ^ 2 := by
  have hDist : dist (f q) (f p) ≤ dist x (f p) + dist x (f q) := by
    simpa only [dist_comm (f q) x, add_comm] using dist_triangle (f q) x (f p)
  have hChart : ‖q - p‖ ≤ B * (dist x (f p) + dist x (f q)) :=
    hInv.trans (mul_le_mul_of_nonneg_left hDist hB)
  exact (norm_frozenChartNormalProjection_le_dist_add_sq hs hL hf hLip hp hq x).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hChart 2) hL) _)

/-- The usual regular-chart distortion bound supplies a local inverse chord
constant for the height comparison. -/
theorem exists_ball_inverseChord_of_regularChart (f : Vec d → Vec D) {p : Vec d}
    (hf : ContDiffAt ℝ 1 f p) (hInjective : Function.Injective (fderiv ℝ f p)) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ q ∈ ball p r, ‖q - p‖ ≤ B * dist (f q) (f p) := by
  let T := fderiv ℝ f p
  obtain ⟨K, hK, hAnti⟩ := T.toLinearMap.injective_iff_antilipschitz.mp hInjective
  obtain ⟨r, hr, hChart⟩ := exists_ball_dist_image_bounds f hf hInjective 2 (by norm_num)
  refine ⟨r, (K : ℝ) * 2, hr, mul_pos (by exact_mod_cast hK) (by norm_num), fun q hq => ?_⟩
  calc
    ‖q - p‖ = dist q p := (dist_eq_norm q p).symm
    _ ≤ (K : ℝ) * dist (T q) (T p) := hAnti.le_mul_dist q p
    _ ≤ (K : ℝ) * (2 * dist (f q) (f p)) :=
      mul_le_mul_of_nonneg_left (hChart q hq p (mem_ball_self hr)).2 K.coe_nonneg
    _ = _ := (mul_assoc _ _ _).symm

end Schauder.Analyticity
