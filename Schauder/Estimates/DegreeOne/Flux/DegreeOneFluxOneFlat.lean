import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneAxial
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneRadial
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneChart
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxForcingExtension

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal

private theorem degree_one_test_smul_integrable {n d : ℕ} {D : Set (Point n)}
    {f : Point n → Vec d} (hf : IntegrableOn f D) {φ : Point n → ℝ}
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    IntegrableOn (fun p => φ p • f p) D := by
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hφ.continuousOn
  refine hf.bdd_smul (max M 0) hφ.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  by_cases hp : p ∈ tsupport φ
  · exact (hM p hp).trans (le_max_left _ _)
  · simp only [image_eq_zero_of_notMem_tsupport hp, norm_zero, le_max_right]

private theorem degree_one_test_derivative_smul_integrable {n d : ℕ}
    {a : Point n → Vec d} (ha : ContinuousOn a (doubledUnit n : Set (Point n)))
    {φ : Point n → ℝ} (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hsub : tsupport φ ⊆ (doubledUnit n : Set (Point n))) (w : Point n) :
    IntegrableOn (fun p => fderiv ℝ φ p w • a p) (doubledUnit n : Set (Point n)) := by
  have hcont := ((hφ.continuous_fderiv (by simp)).clm_apply
    (continuous_const (y := w))).continuousOn.smul ha
  apply IntegrableOn.of_inter_support (doubledUnit n).isOpen.measurableSet
  refine ((hcont.mono hsub).integrableOn_compact hc).mono_set ?_
  intro p hp
  by_contra hn
  exact (Function.mem_support.mp hp.2) (by simp [fderiv_of_notMem_tsupport ℝ hn])

/-- In one normal dimension the even radial primitive and the odd tangential
correction together represent the signed forcing as a Hölder divergence. -/
theorem exists_degree_one_flux_one_flat (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (f : Point n → Vec d),
      cylHolder α 1 f ≤ (K : ℝ≥0∞) →
      (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
      let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
      let O : Set (Vec (1 + n)) := Metric.ball 0 1
      ∃ J : Fin (1 + n) → Vec (1 + n) → Vec d,
        (∀ j, HolderOnWith (C * K) α (J j) O ∧ ∀ x ∈ O, ‖J j x‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        ∀ φ : Vec (1 + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          (∫ x in O, φ x • ((L x).1 0 / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2)) =
            -(∫ x in O, ∑ j : Fin (1 + n),
              fderiv ℝ φ x (EuclideanSpace.single j 1) • J j x) := by
  obtain ⟨Cr, hr⟩ := exists_degree_one_flux_one_radial n α hα hα₁
  obtain ⟨Ca, ha⟩ := exists_degree_one_flux_one_axial n α hα hα₁
  refine ⟨max Cr Ca, ?_⟩
  intro d K f hf hDecay L O
  obtain ⟨F, hEq, hSize, hInc⟩ := degree_one_flux_extend_forcing_slices hα f hf hDecay
  obtain ⟨B, hBH, hBS, hBW⟩ := hr d K F hSize hInc
  obtain ⟨A, hAB, hAW⟩ := ha d K F hSize hInc
  let D : Set (Point n) := doubledUnit n
  let Q (p : Point n) := p.1⁻¹ • f (|p.1|, p.2)
  let S (p : Point n) := p.1⁻¹ • degreeOneSmoothedSlice F |p.1| p.2
  let R (p : Point n) := p.1⁻¹ •
    (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2)
  have hEqQ : EqOn Q (S + R) D := by
    intro p hp
    by_cases hp₀ : p.1 = 0
    · simp [Q, S, R, hp₀]
    have hpr : |p.1| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hp₀, abs_lt.mpr hp.1⟩
    have hsp : degreeOneForcingSlice F |p.1| p.2 = f (|p.1|, p.2) := by
      simpa only [degreeOneForcingSlice, dite_eq_left hpr] using hEq ⟨|p.1|, hpr⟩ p.2 hp.2
    change p.1⁻¹ • f (|p.1|, p.2) = S p + R p
    simp only [S, R, hsp, smul_sub, add_sub_cancel]
  have hSmooth : IntegrableOn S D := by
    let G (p : Point n) := degreeOneSmoothedSlice F p.1 p.2
    have hGc : ContinuousOn G (cylinder n 1) :=
      (continuousOn_degreeOneSmoothedSlice hα hα₁ hInc).mono (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hGb (p : Point n) (hp : p ∈ cylinder n 1) : ‖G p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) :=
      norm_degreeOneSmoothedSlice_le hSize ⟨p.1, hp.1⟩ p.2
    exact (degree_one_height_one_integrable_data hα hα₁ 0 K
      (fun _ => 0) G continuous_const.continuousOn hGc (by simp) hGb).2.1
  have hR : IntegrableOn R D := degree_one_forcing_smoothed_difference_integrable hα hα₁ hSize hInc
  have hRad : Cr * K ≤ max Cr Ca * K := mul_le_mul_of_nonneg_right (le_max_left _ _) zero_le
  have hTan : Ca * K ≤ max Cr Ca * K := mul_le_mul_of_nonneg_right (le_max_right _ _) zero_le
  obtain ⟨J, hJ, hW⟩ := degree_one_flux_one_chart (K := max Cr Ca * K) (α := α) Q B A
    ⟨hBH.mono_const hRad, fun p hp => (hBS p hp).trans (NNReal.coe_le_coe.mpr hRad)⟩
    (fun j => ⟨(hAB j).1.mono_const hTan,
      fun p hp => ((hAB j).2 p hp).trans (NNReal.coe_le_coe.mpr hTan)⟩) (by
      intro ψ hψ hc hψD
      let U (p : Point n) := fderiv ℝ ψ p (radialDir n) • B p
      let V (p : Point n) := ∑ j : Fin n, fderiv ℝ ψ p (tangentDir j) • A j p
      have hU : IntegrableOn U D := degree_one_test_derivative_smul_integrable
        (hBH.continuousOn hα) hψ hc hψD _
      have hV : IntegrableOn V D := integrable_finsetSum _ fun j _ =>
        degree_one_test_derivative_smul_integrable ((hAB j).1.continuousOn hα) hψ hc hψD _
      rw [setIntegral_congr_fun (doubledUnit n).isOpen.measurableSet
        (f := fun p => ψ p • Q p) (g := fun p => ψ p • S p + ψ p • R p)
        (fun p hp => by
          change ψ p • Q p = ψ p • S p + ψ p • R p
          rw [hEqQ hp]
          change ψ p • (S p + R p) = ψ p • S p + ψ p • R p
          exact smul_add _ _ _)]
      rw [integral_add (degree_one_test_smul_integrable hSmooth hψ.continuous hc)
        (degree_one_test_smul_integrable hR hψ.continuous hc), hBW ψ hψ hc hψD, hAW ψ hψ hc hψD]
      change -(∫ p in D, U p) + -(∫ p in D, V p) = -(∫ p in D, U p + V p)
      rw [integral_add hU hV, neg_add])
  refine ⟨J, hJ, ?_⟩
  intro φ hφ hc hφO
  obtain ⟨_, hA, hNorm, _, _, _⟩ := degree_one_flatChart_properties n
  have hscalar (t : ℝ) : t / |t| ^ 2 = t⁻¹ := by
    rw [sq_abs]
    by_cases ht : t = 0
    · simp [ht]
    · apply (div_eq_iff (pow_ne_zero 2 ht)).2
      rw [pow_two, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
  refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x _ => ?_)).trans
    (hW φ hφ hc hφO)
  rw [show (L x).1 0 = _ from (congrArg Prod.fst (hA x)).symm,
    ← hNorm x, ← congrArg Prod.snd (hA x), hscalar]

end Schauder
