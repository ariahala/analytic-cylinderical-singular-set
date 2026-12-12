import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialHolder
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneSmoothed
import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightOneData

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff Interval NNReal

private theorem one_radial_norm_inv_smul_le {d : ℕ} {v : Vec d} {t A β : ℝ}
    (ht : 0 < t) (hv : ‖v‖ ≤ A * t ^ β) :
    ‖t⁻¹ • v‖ ≤ A * t ^ (β - 1) := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr ht.le),
    Real.rpow_sub ht, Real.rpow_one]
  exact (mul_le_mul_of_nonneg_left hv (inv_nonneg.mpr ht.le)).trans_eq (by ring)

private theorem degreeOneSmoothedSlice_eq_zero_of_not_mem {n d : ℕ}
    (F : Ioo (0 : ℝ) 1 → Vec n → Vec d) {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) (y : Vec n) :
    degreeOneSmoothedSlice F t y = 0 := by
  simp [degreeOneSmoothedSlice, degreeOneForcingSlice, ht, traceMollify]

private theorem one_radial_columns {n d : ℕ} {K α L : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    (F : Ioo (0 : ℝ) 1 → Vec n → Vec d)
    (hsize : ∀ t : Ioo (0 : ℝ) 1, ∀ y, ‖degreeOneSmoothedSlice F t.1 y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ))
    (hcont : ContinuousOn (fun p : Point n => degreeOneSmoothedSlice F p.1 p.2)
      (Ioo (0 : ℝ) 1 ×ˢ (univ : Set (Vec n))))
    (hinc : ∀ (t : Ioo (0 : ℝ) 1), ∀ y ∈ Metric.ball (0 : Vec n) 1,
      ∀ w ∈ Metric.ball (0 : Vec n) 1,
      ‖degreeOneSmoothedSlice F t.1 y - degreeOneSmoothedSlice F t.1 w‖ ≤
        (L : ℝ) * (K : ℝ) * t.1 ^ ((α : ℝ) - 1) * ‖y - w‖)
    (C : ℝ≥0) (hC : (C : ℝ) = 3 / (α : ℝ) + (L : ℝ) / (1 - (α : ℝ))) :
    ∃ B : Point n → Vec d, HolderOnWith (C * K) α B (doubledUnit n : Set (Point n)) ∧
      (∀ p ∈ (doubledUnit n : Set (Point n)), ‖B p‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
      ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
        (∫ p in (doubledUnit n : Set (Point n)), φ p • (p.1⁻¹ • degreeOneSmoothedSlice F |p.1| p.2)) =
          -(∫ p in (doubledUnit n : Set (Point n)), fderiv ℝ φ p (radialDir n) • B p) := by
  classical
  let M (p : Point n) := degreeOneSmoothedSlice F p.1 p.2
  let G (t : ℝ) (y : Vec n) := t⁻¹ • M (t, y)
  let D (p : Point n) := p.1⁻¹ • M (|p.1|, p.2)
  let U : Set (Point n) := Ioo (0 : ℝ) 1 ×ˢ univ
  have hm : Measurable M := by
    have h : Measurable (U.piecewise M (fun _ => (0 : Vec d))) :=
      ContinuousOn.measurable_piecewise hcont continuous_const.continuousOn
        (measurableSet_Ioo.prod MeasurableSet.univ)
    convert h using 1
    funext p
    by_cases hp : p ∈ U
    · simp only [piecewise_eq_of_mem U M _ hp]
    · rw [piecewise_eq_of_notMem U M _ hp]
      exact degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun ht => hp ⟨ht, mem_univ _⟩) _
  have hmG (y : Vec n) : AEStronglyMeasurable (fun t => G t y) volume := by
    exact (measurable_id.inv.smul (hm.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
  have hcG (y : Vec n) : ContinuousOn (fun t => G t y) (Ioo (0 : ℝ) 1) := by
    have hi : ContinuousOn (fun t : ℝ => t) (Ioo (0 : ℝ) 1) := continuousOn_id
    exact (hi.inv₀ fun t ht => ht.1.ne').smul
      (hcont.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht => ⟨ht, mem_univ _⟩))
  have hgsize (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : Vec n) :
      ‖G t y‖ ≤ (K : ℝ) * t ^ ((α : ℝ) - 1) := by
    by_cases ht1 : t < 1
    · exact one_radial_norm_inv_smul_le ht.1 (hsize ⟨t, ht.1, ht1⟩ y)
    · have hz := degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun h => ht1 h.2) y
      simp only [G, M, hz, smul_zero, norm_zero]
      exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg ht.1.le _)
  have hginc (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (y : Vec n) (hy : y ∈ Metric.ball (0 : Vec n) 1)
      (w : Vec n) (hw : w ∈ Metric.ball (0 : Vec n) 1) :
      ‖G t y - G t w‖ ≤ ((L : ℝ) * (K : ℝ) * ‖y - w‖) * t ^ ((α : ℝ) - 2) := by
    by_cases ht1 : t < 1
    · simp only [G, ← smul_sub]
      have h := hinc ⟨t, ht.1, ht1⟩ y hy w hw
      refine (one_radial_norm_inv_smul_le ht.1 (A := (L : ℝ) * (K : ℝ) * ‖y - w‖)
        (β := (α : ℝ) - 1) ?_).trans_eq ?_
      · change ‖degreeOneSmoothedSlice F t y - degreeOneSmoothedSlice F t w‖ ≤ _
        exact h.trans_eq (by ring)
      · rw [show (α : ℝ) - 1 - 1 = (α : ℝ) - 2 by ring]
    · simp only [G, M, degreeOneSmoothedSlice_eq_zero_of_not_mem F (fun h => ht1 h.2),
        smul_zero, sub_zero, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg ht.1.le _)
  have hGi (y : Vec n) : IntervalIntegrable (fun t => G t y) volume 0 1 :=
    one_radial_intervalIntegrable_density (show 0 < (α : ℝ) from hα) (hmG y)
      (fun t ht => hgsize t ht y)
  have hcoef : 3 * (K : ℝ) / (α : ℝ) + ((L : ℝ) * (K : ℝ)) / (1 - (α : ℝ)) ≤
      ((C * K : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_mul, hC]
    apply le_of_eq
    ring
  obtain ⟨hBH, hBsize⟩ := one_radial_primitive_bounds hα hα₁ K.coe_nonneg
    (mul_nonneg L.coe_nonneg K.coe_nonneg) hcoef hGi hgsize hginc
  refine ⟨degreeOneRadialPrimitive G, hBH, hBsize, ?_⟩
  intro φ hφ hφk hφsupp
  have hDi : IntegrableOn D (doubledUnit n : Set (Point n)) :=
    (degree_one_height_one_integrable_data hα hα₁ 0 K (fun _ => 0) M
      continuous_const.continuousOn (hcont.mono (fun p hp => ⟨hp.1, mem_univ _⟩))
      (by simp) (fun p hp => hsize ⟨p.1, hp.1⟩ p.2)).2.1
  have hφD : IntegrableOn (fun p => φ p • D p) (doubledUnit n : Set (Point n)) := by
    obtain ⟨A, hA⟩ := hφ.continuous.bounded_above_of_compact_support hφk
    exact hDi.bdd_smul A hφ.continuous.aestronglyMeasurable (Eventually.of_forall hA)
  have hφ' : Continuous (fun p => fderiv ℝ φ p (radialDir n)) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hφ'k : HasCompactSupport (fun p => fderiv ℝ φ p (radialDir n)) :=
    hφk.fderiv_apply ℝ (radialDir n)
  have hφBi : IntegrableOn (fun p => fderiv ℝ φ p (radialDir n) • degreeOneRadialPrimitive G p)
      (doubledUnit n : Set (Point n)) := by
    have hφ'i := (hφ'.integrable_of_hasCompactSupport (μ := volume) hφ'k).integrableOn
      (s := (doubledUnit n : Set (Point n)))
    exact hφ'i.smul_bdd ((C * K : ℝ≥0) : ℝ)
      ((hBH.continuousOn hα).aestronglyMeasurable (doubledUnit n).isOpen.measurableSet)
      ((ae_restrict_mem (doubledUnit n).isOpen.measurableSet).mono hBsize)
  exact one_radial_weak_identity hφ hφsupp hGi hmG hcG
    (fun x hx y => by simp only [G, M, abs_of_pos hx])
    (fun x hx y => by simp only [G, M, abs_of_neg hx, inv_neg, neg_smul, neg_neg]) hφD hφBi

/-- The even radial column of the one-homogeneous divergence field in codimension one. -/
theorem exists_degree_one_flux_one_radial (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (F : Ioo (0 : ℝ) 1 → Vec n → Vec d),
      (∀ t y, ‖F t y‖ ≤ (K : ℝ) * t.1 ^ (α : ℝ)) →
      (∀ t s y w, ‖F t y - F s w‖ ≤ (K : ℝ) * (|t.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) →
      ∃ B : Point n → Vec d, HolderOnWith (C * K) α B (doubledUnit n : Set (Point n)) ∧
        (∀ p ∈ (doubledUnit n : Set (Point n)), ‖B p‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        ∀ φ : Point n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
          tsupport φ ⊆ (doubledUnit n : Set (Point n)) →
          (∫ p in (doubledUnit n : Set (Point n)),
              φ p • (p.1⁻¹ • degreeOneSmoothedSlice F |p.1| p.2)) =
            -(∫ p in (doubledUnit n : Set (Point n)), fderiv ℝ φ p (radialDir n) • B p) := by
  obtain ⟨L, hL⟩ := exists_degree_one_smoothed_slice_lipschitz n α hα
  have ha₁ : (α : ℝ) < 1 := hα₁
  let C : ℝ≥0 := ⟨3 / (α : ℝ) + (L : ℝ) / (1 - (α : ℝ)),
    add_nonneg (by positivity) (div_nonneg L.coe_nonneg (sub_nonneg.mpr ha₁.le))⟩
  refine ⟨C, fun d K F hsize hinc => ?_⟩
  exact one_radial_columns hα hα₁ F (norm_degreeOneSmoothedSlice_le hsize)
    (continuousOn_degreeOneSmoothedSlice hα hα₁ hinc) (hL d K F hsize hinc) C rfl

end Schauder
