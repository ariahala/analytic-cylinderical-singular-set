import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadialWeak
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff Interval

noncomputable section

/-- Half-line primitive with a constant multiplier on the negative side. -/
def reflectedRadialPrimitive {n d : ℕ} (c : ℝ) (G : ℝ → Vec n → Vec d)
    (p : Point n) : Vec d :=
  (if p.1 < 0 then c else 1) • degreeOneRadialPrimitive G p

private theorem one_radial_reflected_primitive_derivative {n d : ℕ} (c : ℝ)
    {G : ℝ → Vec n → Vec d} {D : Point n → Vec d} {y : Vec n} {x : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0)
    (hG : IntervalIntegrable (fun t => G t y) volume 0 1)
    (hm : AEStronglyMeasurable (fun t => G t y) volume)
    (hc : ContinuousOn (fun t => G t y) (Ioo (0 : ℝ) 1))
    (hpos : ∀ s > 0, D (s, y) = G s y)
    (hneg : ∀ s < 0, D (s, y) = (-c) • G (-s) y) :
    HasDerivAt (fun s => reflectedRadialPrimitive c G (s, y)) (D (x, y)) x := by
  have habs : |x| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hne, abs_lt.mpr hx⟩
  have hi : IntervalIntegrable (fun t => G t y) volume 0 |x| := by
    apply hG.mono_set'
    rw [uIoc_of_le (abs_nonneg x), uIoc_of_le zero_le_one]
    exact Ioc_subset_Ioc le_rfl habs.2.le
  have hprim := intervalIntegral.integral_hasDerivAt_right hi hm.stronglyMeasurableAtFilter
    (hc.continuousAt (isOpen_Ioo.mem_nhds habs))
  rcases lt_or_gt_of_ne hne with hxneg | hxpos
  · have h₁ : HasDerivAt (fun s => degreeOneRadialPrimitive G (s, y)) (-G (-x) y) x := by
      simpa only [Function.comp_def, degreeOneRadialPrimitive, abs_of_neg hxneg,
        neg_smul, one_smul] using hprim.scomp x (hasDerivAt_abs_neg hxneg)
    have h₂ : (fun s => c • degreeOneRadialPrimitive G (s, y)) =ᶠ[nhds x]
        fun s => reflectedRadialPrimitive c G (s, y) := by
      filter_upwards [isOpen_Iio.mem_nhds (show x ∈ Iio (0 : ℝ) from hxneg)] with s hs
      have hs' : s < 0 := hs
      rw [reflectedRadialPrimitive, ite_eq_left hs']
    rw [hneg x hxneg]
    simpa only [smul_neg, neg_smul] using (h₁.const_smul c).congr_of_eventuallyEq h₂.symm
  · have h₁ : HasDerivAt (fun s => degreeOneRadialPrimitive G (s, y)) (G x y) x := by
      simpa only [Function.comp_def, degreeOneRadialPrimitive, abs_of_pos hxpos,
        one_smul] using hprim.scomp x (hasDerivAt_abs_pos hxpos)
    have h₂ : (fun s => degreeOneRadialPrimitive G (s, y)) =ᶠ[nhds x]
        fun s => reflectedRadialPrimitive c G (s, y) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show x ∈ Ioi (0 : ℝ) from hxpos)] with s hs
      have hs' : 0 < s := hs
      rw [reflectedRadialPrimitive, ite_eq_right (not_lt.mpr hs'.le), one_smul]
    rw [hpos x hxpos]
    exact h₁.congr_of_eventuallyEq h₂.symm

theorem one_radial_reflected_weak_identity {n d : ℕ} (c : ℝ)
    {G : ℝ → Vec n → Vec d} {D : Point n → Vec d} {φ : Point n → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφsupp : tsupport φ ⊆ (doubledUnit n : Set (Point n)))
    (hG : ∀ y, IntervalIntegrable (fun t => G t y) volume 0 1)
    (hm : ∀ y, AEStronglyMeasurable (fun t => G t y) volume)
    (hc : ∀ y, ContinuousOn (fun t => G t y) (Ioo (0 : ℝ) 1))
    (hpos : ∀ x > 0, ∀ y, D (x, y) = G x y)
    (hneg : ∀ x < 0, ∀ y, D (x, y) = (-c) • G (-x) y)
    (hφD : IntegrableOn (fun p => φ p • D p) (doubledUnit n : Set (Point n)))
    (hφB : IntegrableOn (fun p => fderiv ℝ φ p (radialDir n) • reflectedRadialPrimitive c G p)
      (doubledUnit n : Set (Point n))) :
    (∫ p in (doubledUnit n : Set (Point n)), φ p • D p) =
      -(∫ p in (doubledUnit n : Set (Point n)),
        fderiv ℝ φ p (radialDir n) • reflectedRadialPrimitive c G p) := by
  let μ : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
  let ν : Measure (Vec n) := volume.restrict (Metric.ball 0 1)
  let R (p : Point n) : Vec d :=
    φ p • D p + fderiv ℝ φ p (radialDir n) • reflectedRadialPrimitive c G p
  have hiD : Integrable R (μ.prod ν) := by
    rw [show μ.prod ν = volume.restrict (doubledUnit n : Set (Point n)) by
      rw [Measure.volume_eq_prod]
      exact (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Vec n))) (Ioo (-1 : ℝ) 1) (Metric.ball 0 1))]
    exact hφD.add hφB
  have hline : ∀ᵐ y ∂ν, (∫ x, R (x, y) ∂μ) = 0 := by
    filter_upwards [hiD.prod_left_ae] with y hy
    let H (x : ℝ) := φ (x, y) • reflectedRadialPrimitive c G (x, y)
    have hb₀ : ContinuousOn (fun x => degreeOneRadialPrimitive G (x, y)) (Icc (-1 : ℝ) 1) := by
      have hp := intervalIntegral.continuousOn_primitive_interval' (hG y) (left_mem_uIcc : (0 : ℝ) ∈ uIcc 0 1)
      rw [uIcc_of_le zero_le_one] at hp
      exact hp.comp continuous_abs.continuousOn (fun x hx => ⟨abs_nonneg x, abs_le.mpr hx⟩)
    have hb : ContinuousOn (fun x => reflectedRadialPrimitive c G (x, y)) (Icc (-1 : ℝ) 1) := by
      rw [← Icc_union_Icc_eq_Icc (by norm_num : (-1 : ℝ) ≤ 0) (by norm_num : (0 : ℝ) ≤ 1)]
      apply (continuousOn_union_iff_of_isClosed isClosed_Icc isClosed_Icc).2
      constructor
      · refine ((hb₀.const_smul c).mono (Icc_subset_Icc le_rfl zero_le_one)).congr ?_
        intro x hx
        rcases hx.2.lt_or_eq with hx | hx
        · simp only [reflectedRadialPrimitive, ite_eq_left hx, Pi.smul_apply]
        · subst x
          simp [reflectedRadialPrimitive, degreeOneRadialPrimitive]
      · refine (hb₀.mono (Icc_subset_Icc (by norm_num) le_rfl)).congr ?_
        intro x hx
        simp only [reflectedRadialPrimitive, ite_eq_right (not_lt.mpr hx.1), one_smul]
    have hH : ContinuousOn H (Icc (-1 : ℝ) 1) :=
      (hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn.smul hb
    have hderiv (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) (hne : x ≠ 0) :
        HasDerivAt H (R (x, y)) x := by
      have hpath : HasDerivAt (fun s : ℝ => (s, y)) (radialDir n) x := by
        simpa only [radialDir, id_eq] using (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
      have ht := ((hφ.differentiable (by norm_num) (x, y)).hasFDerivAt).comp_hasDerivAt x hpath
      have hB := one_radial_reflected_primitive_derivative c hx hne (hG y) (hm y) (hc y)
        (fun s hs => hpos s hs y) (fun s hs => hneg s hs y)
      change HasDerivAt ((fun t : ℝ => φ (t, y)) •
        (fun t : ℝ => reflectedRadialPrimitive c G (t, y))) (R (x, y)) x
      simpa only [R, Function.comp_def, add_comm] using ht.smul hB
    have hR : IntervalIntegrable (fun x => R (x, y)) volume (-1) 1 :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)).mpr hy
    have hRneg : IntervalIntegrable (fun x => R (x, y)) volume (-1) 0 := by
      apply hR.mono_set'
      rw [uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 0), uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Ioc_subset_Ioc le_rfl zero_le_one
    have hRpos : IntervalIntegrable (fun x => R (x, y)) volume 0 1 := by
      apply hR.mono_set'
      rw [uIoc_of_le zero_le_one, uIoc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Ioc_subset_Ioc (by norm_num) le_rfl
    have hn : (∫ x in (-1 : ℝ)..0, R (x, y)) = H 0 - H (-1) := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
        (hH.mono (Icc_subset_Icc le_rfl zero_le_one)) _ hRneg
      intro x hx
      exact hderiv x ⟨hx.1, hx.2.trans zero_lt_one⟩ hx.2.ne
    have hp : (∫ x in (0 : ℝ)..1, R (x, y)) = H 1 - H 0 := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
        (hH.mono (Icc_subset_Icc (by norm_num) le_rfl)) _ hRpos
      intro x hx
      exact hderiv x ⟨(by norm_num : (-1 : ℝ) < 0).trans hx.1, hx.2⟩ hx.1.ne'
    have hzneg : H (-1) = 0 := by
      have hzero : φ (-1, y) = 0 := by
        by_contra! hne
        exact (lt_irrefl (-1 : ℝ)) (hφsupp (subset_tsupport φ hne)).1.1
      simp [H, hzero]
    have hzpos : H 1 = 0 := by
      have hzero : φ (1, y) = 0 := by
        by_contra! hne
        exact (lt_irrefl (1 : ℝ)) (hφsupp (subset_tsupport φ hne)).1.2
      simp [H, hzero]
    change (∫ x in Ioo (-1 : ℝ) 1, R (x, y)) = 0
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← intervalIntegral.integral_add_adjacent_intervals hRneg hRpos, hn, hp, hzneg, hzpos,
      sub_zero, zero_sub, add_neg_cancel]
  have hzero : (∫ p, R p ∂(μ.prod ν)) = 0 := by
    rw [integral_prod_symm _ hiD]
    exact (integral_congr_ae hline).trans (integral_zero _ _)
  rw [show μ.prod ν = volume.restrict (doubledUnit n : Set (Point n)) by
    rw [Measure.volume_eq_prod]
    exact (Measure.prod_restrict (μ := (volume : Measure ℝ))
        (ν := (volume : Measure (Vec n))) (Ioo (-1 : ℝ) 1) (Metric.ball 0 1))] at hzero
  change (∫ p in (doubledUnit n : Set (Point n)),
    φ p • D p + fderiv ℝ φ p (radialDir n) • reflectedRadialPrimitive c G p) = 0 at hzero
  rw [integral_add hφD hφB] at hzero
  exact eq_neg_of_add_eq_zero_left hzero

end

end Schauder
