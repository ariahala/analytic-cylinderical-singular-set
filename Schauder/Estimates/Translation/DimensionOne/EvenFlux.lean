import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneFlat
import Schauder.Estimates.Translation.DimensionOne.EvenAxialFlux
import Schauder.Estimates.Translation.DimensionOne.EvenRadialFlux

/-! The radial and tangential columns of the even forcing lift. -/

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal

private theorem even_radius_integrable_of_signed {g : Point n → Vec d}
    (h : IntegrableOn (fun p => p.1⁻¹ • g p) (doubledUnit n : Set (Point n))) :
    IntegrableOn (fun p => |p.1|⁻¹ • g p) (doubledUnit n : Set (Point n)) := by
  let s (p : Point n) := p.1 / |p.1|
  have hs : Measurable s := measurable_fst.div measurable_fst.abs
  have hb (p : Point n) : ‖s p‖ ≤ 1 := by
    rw [Real.norm_eq_abs, show s p = p.1 / |p.1| from rfl, abs_div, abs_abs]
    exact div_self_le_one _
  refine (h.bdd_smul 1 hs.aestronglyMeasurable (Eventually.of_forall hb)).congr ?_
  apply Eventually.of_forall
  intro p
  change s p • (p.1⁻¹ • g p) = _
  by_cases hp : p.1 = 0
  · simp [s, hp]
  rw [smul_smul]
  congr 1
  change p.1 / |p.1| * p.1⁻¹ = |p.1|⁻¹
  rw [div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hp, one_mul]

open private degree_one_test_smul_integrable degree_one_test_derivative_smul_integrable
  from Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneFlat

/-- In effective radial dimension one, an even source divided by its radius
is the weak divergence of Hölder columns, with a constant uniform in the target. -/
theorem exists_translation_flux_one_flat (n : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (K : ℝ≥0) (f : Point n → Vec d),
      cylHolder α 1 f ≤ (K : ℝ≥0∞) →
      (∀ p ∈ cylinder n 1, ‖f p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ)) →
      let L : Vec (1 + n) ≃L[ℝ] Vec 1 × Vec n := EuclideanSpace.finAddEquivProd
      let O : Set (Vec (1 + n)) := Metric.ball 0 1
      ∃ J : Fin (1 + n) → Vec (1 + n) → Vec d,
        (∀ j, HolderOnWith (C * K) α (J j) O ∧ ∀ x ∈ O, ‖J j x‖ ≤ ((C * K : ℝ≥0) : ℝ)) ∧
        ∀ φ : Vec (1 + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ O →
          (∫ x in O, φ x • ‖(L x).1‖⁻¹ • f (‖(L x).1‖, (L x).2)) =
            -(∫ x in O, ∑ j : Fin (1 + n),
              fderiv ℝ φ x (EuclideanSpace.single j 1) • J j x) := by
  obtain ⟨Cr, hr⟩ := exists_translation_flux_one_radial n α hα hα₁
  obtain ⟨Ca, ha⟩ := exists_translation_flux_one_axial n α hα hα₁
  refine ⟨max Cr Ca, ?_⟩
  intro d K f hf hDecay L O
  obtain ⟨F, hEq, hSize, hInc⟩ := degree_one_flux_extend_forcing_slices hα f hf hDecay
  obtain ⟨B, hBH, hBS, hBW⟩ := hr d K F hSize hInc
  obtain ⟨A, hAB, hAW⟩ := ha d K F hSize hInc
  let D : Set (Point n) := doubledUnit n
  let Q (p : Point n) := |p.1|⁻¹ • f (|p.1|, p.2)
  let S (p : Point n) := |p.1|⁻¹ • degreeOneSmoothedSlice F |p.1| p.2
  let R (p : Point n) := |p.1|⁻¹ •
    (degreeOneForcingSlice F |p.1| p.2 - degreeOneSmoothedSlice F |p.1| p.2)
  have hEqQ : EqOn Q (S + R) D := by
    intro p hp
    by_cases hp₀ : p.1 = 0
    · simp [Q, S, R, hp₀]
    have hpr : |p.1| ∈ Ioo (0 : ℝ) 1 := ⟨abs_pos.mpr hp₀, abs_lt.mpr hp.1⟩
    have hsp : degreeOneForcingSlice F |p.1| p.2 = f (|p.1|, p.2) := by
      simpa only [degreeOneForcingSlice, dite_eq_left hpr] using hEq ⟨|p.1|, hpr⟩ p.2 hp.2
    change |p.1|⁻¹ • f (|p.1|, p.2) = S p + R p
    simp only [S, R, hsp, smul_sub, add_sub_cancel]
  have hSmooth : IntegrableOn S D := by
    let G (p : Point n) := degreeOneSmoothedSlice F p.1 p.2
    have hGc : ContinuousOn G (cylinder n 1) :=
      (continuousOn_degreeOneSmoothedSlice hα hα₁ hInc).mono (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hGb (p : Point n) (hp : p ∈ cylinder n 1) : ‖G p‖ ≤ (K : ℝ) * p.1 ^ (α : ℝ) :=
      norm_degreeOneSmoothedSlice_le hSize ⟨p.1, hp.1⟩ p.2
    exact even_radius_integrable_of_signed (degree_one_height_one_integrable_data hα hα₁ 0 K
      (fun _ => 0) G continuous_const.continuousOn hGc (by simp) hGb).2.1
  have hR : IntegrableOn R D := even_radius_integrable_of_signed
    (degree_one_forcing_smoothed_difference_integrable hα hα₁ hSize hInc)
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
  refine (setIntegral_congr_fun Metric.isOpen_ball.measurableSet (fun x _ => ?_)).trans
    (hW φ hφ hc hφO)
  let P : Vec 1 ≃L[ℝ] ℝ := PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)
  let T : Vec (1 + n) ≃L[ℝ] Point n :=
    L.trans (P.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n)))
  change φ x • ‖(L x).1‖⁻¹ • f (‖(L x).1‖, (L x).2) =
    φ x • |(T x).1|⁻¹ • f (|(T x).1|, (T x).2)
  rw [hNorm x, congrArg Prod.snd (hA x)]

end Schauder
