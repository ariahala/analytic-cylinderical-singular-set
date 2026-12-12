import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneAxialSliceWeak
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneSmoothed

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

noncomputable section

variable {n d : ℕ} {α K : ℝ≥0}
variable {F : Ioo (0 : ℝ) 1 → Vec n → Vec d}

private theorem degree_one_flux_one_axial_weak (hα : 0 < α) (hα₁ : α < 1)
    (hsize : ∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ))
    (hdiff : ∀ t s y w, ‖F t y - F s w‖ ≤
      (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcomp : HasCompactSupport φ)
    (hsup : tsupport φ ⊆ (doubledUnit n : Set (Point n))) :
    (∫ p in (doubledUnit n : Set (Point n)), φ p • (p.1⁻¹ •
      (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2))) =
    -(∫ p in (doubledUnit n : Set (Point n)), ∑ j : Fin n,
      fderiv ℝ φ p (tangentDir j) • degreeOneFluxOneAxial F j p) := by
  let D : Set (Point n) := (doubledUnit n : Set (Point n))
  let X := Ioo (-1 : ℝ) 1
  let Y := Metric.ball (0 : Vec n) 1
  let μ : Measure ℝ := volume.restrict X
  let ν : Measure (Vec n) := volume.restrict Y
  let Q (p : Point n) : Vec d :=
    p.1⁻¹ • (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2)
  let G (p : Point n) : Vec d := φ p • Q p
  let V (j : Fin n) (p : Point n) : Vec d :=
    fderiv ℝ φ p (tangentDir j) • degreeOneFluxOneAxial F j p
  let H (p : Point n) : Vec d := ∑ j : Fin n, V j p
  have hvol : μ.prod ν = volume.restrict D := by
    rw [Measure.volume_eq_prod]
    exact Measure.prod_restrict (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Vec n))) X Y
  have hG0 {p : Point n} (hp : p ∉ tsupport φ) : G p = 0 := by
    simp [G, image_eq_zero_of_notMem_tsupport hp]
  have hV0 (j : Fin n) {p : Point n} (hp : p ∉ tsupport φ) : V j p = 0 := by
    simp [V, fderiv_of_notMem_tsupport ℝ hp]
  have hGi : IntegrableOn G D := by
    obtain ⟨C, hC⟩ := IsCompact.exists_bound_of_continuousOn
      (s := tsupport φ) hcomp hφ.continuous.continuousOn
    have hQ : IntegrableOn Q D :=
      degree_one_forcing_smoothed_difference_integrable hα hα₁ hsize hdiff
    refine hQ.bdd_smul (max C 0) hφ.continuous.aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    by_cases hp : p ∈ tsupport φ
    · exact (hC p hp).trans (le_max_left _ _)
    · simp only [image_eq_zero_of_notMem_tsupport hp, norm_zero, le_max_right]
  have hVi (j : Fin n) : IntegrableOn (V j) D := by
    have hcont : ContinuousOn (V j) D :=
      ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn.smul
        ((degreeOneFluxOneAxial_holder_bound hα hα₁ F hsize hdiff j).1.continuousOn hα)
    apply IntegrableOn.of_inter_support (doubledUnit n).isOpen.measurableSet
    refine ((hcont.mono hsup).integrableOn_compact hcomp).mono_set fun p hp => ?_
    by_contra h
    exact (Function.mem_support.mp hp.2) (hV0 j h)
  have hHi : IntegrableOn H D := integrable_finsetSum _ (fun j _ => hVi j)
  have hGi' : Integrable G (μ.prod ν) := by rwa [hvol]
  have hHi' : Integrable H (μ.prod ν) := by rwa [hvol]
  have hslices (x : ℝ) (hx : x ∈ X) :
      (∫ y in Y, G (x, y)) = -(∫ y in Y, H (x, y)) := by
    by_cases hx0 : x = 0
    · subst x
      simp [G, Q, H, V]
    let χ (y : Vec n) := φ (x, y)
    have hnot {y : Vec n} (hy : y ∉ Y) : (x, y) ∉ tsupport φ :=
      fun h => hy (hsup h).2
    have hpath : ContDiff ℝ 1 (fun y : Vec n => (x, y)) := by fun_prop
    have hχ : ContDiff ℝ 1 χ :=
      (hφ.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).comp hpath
    have hχcompact : HasCompactSupport χ := by
      apply (isCompact_closedBall (0 : Vec n) 1).of_isClosed_subset (isClosed_tsupport _)
      apply closure_minimal _ Metric.isClosed_closedBall
      intro y hy
      apply Metric.ball_subset_closedBall
      by_contra hy'
      have hz : φ (x, y) = 0 := image_eq_zero_of_notMem_tsupport (hnot hy')
      exact (Function.mem_support.mp hy) hz
    have hχderiv (y : Vec n) (j : Fin n) :
        fderiv ℝ χ y (EuclideanSpace.single j 1) =
          fderiv ℝ φ (x, y) (tangentDir j) := by
      have hh := ((hφ.differentiable (by simp) (x, y)).hasFDerivAt).comp y
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
      change fderiv ℝ (φ ∘ (fun z : Vec n => (x, z))) y (EuclideanSpace.single j 1) = _
      rw [hh.fderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, tangentDir]
    let r := |x|
    have hr : r ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hx0, abs_lt.mpr hx⟩
    let t : Ioo (0 : ℝ) 1 := ⟨r, hr⟩
    let S (y : Vec n) := traceMollify (standardTraceBump n) (F t) (r, y)
    let L (y : Vec n) := ∑ j : Fin n, fderiv ℝ χ y (EuclideanSpace.single j 1) •
      degreeOneFluxOneAxialColumn (F t) r j y
    let M (y : Vec n) := χ y • (F t y - S y)
    have hF := continuous_degreeOneFluxOneAxial_forcing_slice hα F hdiff t
    have hweak : (∫ y : Vec n, L y) = r⁻¹ • ∫ y : Vec n, -M y := by
      refine (degree_one_flux_one_axial_slice_weak hF r hr.1 hχ hχcompact).trans ?_
      apply congrArg (fun v : Vec d => r⁻¹ • v)
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by simp only [M, S, ← smul_neg, neg_sub]
    have heqF : degreeOneForcingSlice F r = F t := by
      funext y
      simp [degreeOneForcingSlice, t, hr]
    have hGfun : (fun y : Vec n => G (x, y)) = fun y => x⁻¹ • M y := by
      funext y
      change χ y • (x⁻¹ • (degreeOneForcingSlice F r y - degreeOneSmoothedSlice F r y)) = _
      rw [degreeOneSmoothedSlice, heqF]
      exact smul_comm (χ y) x⁻¹ (F t y - S y)
    have hHfun : (fun y : Vec n => H (x, y)) = fun y => (x / r) • L y := by
      funext y
      change (∑ j : Fin n, V j (x, y)) = _
      dsimp only [L]
      rw [Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro j _
      change fderiv ℝ φ (x, y) (tangentDir j) • degreeOneFluxOneAxial F j (x, y) = _
      rw [degreeOneFluxOneAxial_apply_pos_radius F j (x, y) hr, ← hχderiv y j]
      exact smul_comm _ _ _
    have hsign : x / r * r⁻¹ = x⁻¹ := by
      rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
      · rw [show r = -x from abs_of_neg hxneg, div_neg, inv_neg,
          div_self hx0, neg_mul_neg, one_mul]
      · rw [show r = x from abs_of_pos hxpos, div_self hx0, one_mul]
    have hGy : ∀ y ∉ Y, G (x, y) = 0 := fun _ hy => hG0 (hnot hy)
    have hHy : ∀ y ∉ Y, H (x, y) = 0 := by
      intro y hy
      simp only [H, hV0 _ (hnot hy), Finset.sum_const_zero]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hGy,
      setIntegral_eq_integral_of_forall_compl_eq_zero hHy, hGfun, hHfun,
      integral_smul, integral_smul, hweak, smul_smul, hsign,
      integral_neg, smul_neg, neg_neg]
  change (∫ p, G p ∂(volume.restrict D)) = -(∫ p, H p ∂(volume.restrict D))
  rw [← hvol, integral_prod G hGi', integral_prod H hHi', ← integral_neg]
  exact setIntegral_congr_fun measurableSet_Ioo hslices

theorem exists_degree_one_flux_one_axial
    (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (F : Ioo (0 : ℝ) 1 → Vec n → Vec d),
      (∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ)) →
      (∀ t s y w, ‖F t y - F s w‖ ≤
        (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) →
      ∃ Cj : Fin n → Point n → Vec d,
        (∀ j, HolderOnWith (C * K) α (Cj j) (doubledUnit n : Set (Point n)) ∧
          (∀ p ∈ (doubledUnit n : Set (Point n)), ‖Cj j p‖ ≤ ((C * K : ℝ≥0) : ℝ))) ∧
        ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
          (∫ p in (doubledUnit n : Set (Point n)), φ p • (p.1⁻¹ •
            (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2))) =
          -(∫ p in (doubledUnit n : Set (Point n)), ∑ j : Fin n,
            fderiv ℝ φ p (tangentDir j) • Cj j p) := by
  refine ⟨12, fun d K F hsize hdiff => ⟨degreeOneFluxOneAxial F, ?_, ?_⟩⟩
  · exact degreeOneFluxOneAxial_holder_bound hα hα₁ F hsize hdiff
  · exact degree_one_flux_one_axial_weak hα hα₁ hsize hdiff

end

end Schauder
