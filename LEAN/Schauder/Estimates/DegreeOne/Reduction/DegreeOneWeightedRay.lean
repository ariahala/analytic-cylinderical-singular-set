import Schauder.Estimates.DegreeOne.Reduction.DegreeOneRayQuotient
import Schauder.Estimates.DegreeOne.Reduction.DegreeOneRayGradientTrace
import Schauder.PDE.Radial.Coordinates.FlatRadialRayGradient
import Schauder.PDE.Radial.Coordinates.FlatRadialRayWeightedHessian
import Schauder.Estimates.Translation.TranslationWeightedHessianSpine

namespace Schauder

open Filter Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

/-- The two flat interior bounds give all three weighted Hölder norms and
the two vanishing derivative traces on the half-cylinder. -/
theorem exists_degree_one_weighted_ray_estimate (n : ℕ) :
    ∃ C : ℝ≥0, ∀ {k d : ℕ} (i : Fin k) (α A H : ℝ≥0) (hα : 0 < α)
      (z : Point n → Vec d) (W Q : Vec (k + n) → Vec d),
      ContDiffOn ℝ 2 z (cylinder n (1 / 2)) →
      ContDiffOn ℝ 1 W (Metric.ball 0 (3 / 4)) →
      ContDiffOn ℝ 2 Q (Metric.ball 0 (23 / 32)) →
      (∀ x ∈ Metric.ball 0 (3 / 4), ‖fderiv ℝ W x‖ ≤ (A : ℝ)) →
      HolderOnWith A α (fderiv ℝ W) (Metric.ball 0 (3 / 4)) →
      (∀ x ∈ Metric.ball 0 (23 / 32), ‖fderiv ℝ (fderiv ℝ Q) x‖ ≤ (H : ℝ)) →
      HolderOnWith H α (fderiv ℝ (fderiv ℝ Q)) (Metric.ball 0 (23 / 32)) →
      (∀ y ∈ Metric.ball 0 (1 / 2), W (flatRadialRay i (0, y)) = 0) →
      EqOn (fun p : Point n => p.1 • z p) (W ∘ flatRadialRay i) (cylinder n (1 / 2)) →
      EqOn (fun p : Point n => p.1 • p.1 • z p) (Q ∘ flatRadialRay i) (cylinder n (1 / 2)) →
      let R : ℝ := 1 / 2
      let rDz := fun p : Point n => p.1 • cylGradient z p
      let rSqHess := fun p : Point n => p.1 • weightedHessian z p
      (cylHolder α R z + cylHolder α R rDz + cylHolder α R rSqHess ≤
        ((C * (A + H) : ℝ≥0) : ℝ≥0∞)) ∧
      (∀ y ∈ Metric.ball 0 R, has_spine_value R rDz y 0) ∧
      (∀ y ∈ Metric.ball 0 R, has_spine_value R rSqHess y 0) := by
  let N : ℝ≥0 := (n + 1 : ℕ)
  let A₁ (a : ℝ≥0) := 8 * N * a
  let A₂ (a h : ℝ≥0) := 4 * N * N * (h + 2 * a + A₁ a)
  let C := 2 + A₁ 1 + A₂ 1 1
  refine ⟨C, ?_⟩
  intro k d i α A H hα z W Q hz hW hQ hWA hWH hQA hQH hZero hWEq hQEq R rDz rSqHess
  let D := cylinder n R
  let v (p : Point n) := p.1 • z p
  let L₁ := degreeOneGradientCorrection n d
  let L₂ := degreeOneHessianCorrection n d
  have hD : IsOpen D := isOpen_Ioo.prod Metric.isOpen_ball
  have hv : ContDiffOn ℝ 2 v D := contDiff_fst.contDiffOn.smul hz
  have hJO' : MapsTo (flatRadialRay i) D (Metric.ball 0 (23 / 32)) :=
    fun _ hp => flatRadialRay_halfCylinder_mem_ball i hp
  have hJO : MapsTo (flatRadialRay i) D (Metric.ball 0 (3 / 4)) :=
    fun p hp => Metric.ball_subset_ball (by norm_num : (23 / 32 : ℝ) ≤ 3 / 4) (hJO' hp)
  obtain ⟨hzH, hzTrace⟩ := degree_one_ray_quotient_bounds i α A hα z W hW hWA hWH hZero hWEq
  have hG : cylHolder α R (cylGradient v) ≤ ((2 * N * A : ℝ≥0) : ℝ≥0∞) := by
    have h := cylHolder_cylGradient_le_of_flatRadialRay i α A v W hW hWA hWH hWEq
    convert h using 1
    congr 1
    simp only [N, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hH : cylHolder α R (weightedHessian v) ≤
      ((2 * N * N * (H + 2 * A) : ℝ≥0) : ℝ≥0∞) := by
    have h := cylHolder_weightedHessian_le_of_flatRadialRay i α A H v W Q
      Metric.isOpen_ball Metric.isOpen_ball hJO hJO' hv hW hQ hWA hQA hWH hQH hWEq hQEq
    convert h using 1
    congr 1
    simp only [N, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hG'_eq : EqOn rDz (fun p => cylGradient v p - L₁ (z p)) D := by
    intro p hp
    exact degree_one_weighted_gradient_eq z p
      ((hz.contDiffAt (hD.mem_nhds hp)).differentiableAt (by decide))
  have hH'_eq : EqOn rSqHess (fun p => weightedHessian v p - L₂ (rDz p)) D := by
    intro p hp
    exact degree_one_weighted_hessian_eq z p (hz.contDiffAt (hD.mem_nhds hp))
  have hL₁ : ‖L₁‖ ≤ (N : ℝ) := by
    simpa [N, L₁] using norm_degreeOneGradientCorrection_le n d
  have hL₂ : ‖L₂‖ ≤ ((2 * N * N : ℝ≥0) : ℝ) := by
    simpa [N, L₂] using norm_degreeOneHessianCorrection_le n d
  have hG' : cylHolder α R rDz ≤ (A₁ A : ℝ≥0∞) := by
    have h := degree_one_cylHolder_sub_correction L₁ hL₁ hG hzH hG'_eq
    convert h using 1
    congr 1
    unfold A₁
    ring
  have hH' : cylHolder α R rSqHess ≤ (A₂ A H : ℝ≥0∞) := by
    have h := degree_one_cylHolder_sub_correction L₂ hL₂ hH hG' hH'_eq
    convert h using 1
    congr 1
    unfold A₂
    ring
  have hGTrace := degree_one_ray_gradient_trace i z W hW hZero hWEq
  have hGZero (y : Vec n) (hy : y ∈ Metric.ball 0 R) : has_spine_value R rDz y 0 := by
    let b := fderiv ℝ W (flatRadialRay i (0, y)) (flatRadialRay i (radialDir n))
    have ht : Tendsto z (𝓝[D] (0, y)) (𝓝 b) := hzTrace y hy
    have hL := (L₁.continuous.continuousAt (x := b)).tendsto.comp ht
    have hV : Tendsto (cylGradient v) (𝓝[D] (0, y)) (𝓝 (L₁ b)) := hGTrace y hy
    have hDiff := hV.sub hL
    rw [sub_self] at hDiff
    refine hDiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := D) (a := (0, y))] with p hp
    exact (hG'_eq hp).symm
  have hHTrace := weightedHessian_spine_zero_of_cylHolder hα (by norm_num : 0 < R) hv
    (hG.trans_lt ENNReal.coe_lt_top) (hH.trans_lt ENNReal.coe_lt_top)
  refine ⟨?_, hGZero, ?_⟩
  · have h := add_le_add (add_le_add hzH hG') hH'
    simp only [← ENNReal.coe_add] at h
    apply h.trans
    apply ENNReal.coe_le_coe.mpr
    calc
      A + A + A₁ A + A₂ A H ≤ (A + H) + (A + H) + A₁ (A + H) + A₂ (A + H) (A + H) := by
        have ha : A ≤ A + H := le_add_of_nonneg_right zero_le
        have hh : H ≤ A + H := le_add_of_nonneg_left zero_le
        unfold A₂ A₁
        gcongr
      _ = C * (A + H) := by dsimp [C, A₁, A₂]; ring
  · intro y hy
    have ht : Tendsto rDz (𝓝[D] (0, y)) (𝓝 0) := hGZero y hy
    have hL := (L₂.continuous.continuousAt (x := 0)).tendsto.comp ht
    have hV : Tendsto (weightedHessian v) (𝓝[D] (0, y)) (𝓝 0) := hHTrace y hy
    have hDiff := hV.sub hL
    rw [map_zero, sub_zero] at hDiff
    refine hDiff.congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := D) (a := (0, y))] with p hp
    exact (hH'_eq hp).symm

end Schauder
