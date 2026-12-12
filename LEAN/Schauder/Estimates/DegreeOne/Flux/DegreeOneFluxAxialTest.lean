import Schauder.PDE.Interior.Poisson.InteriorPoissonPrimitiveWeakIdentity
import Schauder.PDE.Radial.Coordinates.WeightedRadialGreenSlice

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Interval NNReal Topology RealInnerProductSpace

theorem degree_one_flux_axial_direction_test_identity :
∀ {n d : ℕ} (r : ℝ) (hr : 0 < r) (ζ : Vec n)
    (F : Vec n → Vec d) (φ : Vec n → ℝ), ContDiff ℝ 1 φ →
    let I := Set.Ioc (0 : ℝ) 1
    let μ := volume.restrict I
    let D (y : Vec n) := fderiv ℝ φ y ζ
    let A (p : ℝ × Vec n) := D p.2 • F (p.2 - (r * p.1) • ζ)
    let B (p : ℝ × Vec n) := D (p.2 + (r * p.1) • ζ) • F p.2
    Integrable A (μ.prod volume) → Integrable B (μ.prod volume) →
      (∫ y : Vec n, D y • (∫ s in I, F (y - (r * s) • ζ))) =
      r⁻¹ • ∫ y : Vec n, (φ (y + r • ζ) - φ y) • F y := by
  intro n d r hr ζ F φ hφ I μ D A B hA hB
  have htranslate (s : ℝ) :
      (∫ y : Vec n, A (s, y)) = ∫ y : Vec n, B (s, y) := by
    let v : Vec n := (r * s) • ζ
    have hcancel (y : Vec n) : A (s, y + v) = B (s, y) := by
      change D (y + v) • F (y + v - v) = D (y + v) • F y
      rw [add_sub_cancel_right]
    calc
      (∫ y : Vec n, A (s, y)) = ∫ y : Vec n, A (s, y + v) :=
        (integral_add_right_eq_self (fun y : Vec n => A (s, y)) v).symm
      _ = ∫ y : Vec n, B (s, y) :=
        integral_congr_ae (Eventually.of_forall hcancel)

  have hD : Continuous D :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hFTC (y : Vec n) :
      (∫ s, D (y + (r * s) • ζ) ∂μ) = r⁻¹ * (φ (y + r • ζ) - φ y) := by
    let path (s : ℝ) : Vec n := y + (r * s) • ζ
    let L (s : ℝ) : ℝ := D (path s)
    have hpath : Continuous path :=
      continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)
    have hL : Continuous L := hD.comp hpath
    have hderiv (s : ℝ) : HasDerivAt (φ ∘ path) (r * L s) s := by
      have hmul : HasDerivAt (fun t : ℝ => r * t) r s := by
        simpa only [id_eq, mul_one] using (hasDerivAt_id s).const_mul r
      have hp : HasDerivAt path (r • ζ) s :=
        (hmul.smul_const ζ).const_add y
      have h := ((hφ.differentiable (by norm_num) (path s)).hasFDerivAt).comp_hasDerivAt s hp
      simpa only [L, D, map_smul, smul_eq_mul] using h
    have h01 : (0 : ℝ) ≤ 1 := zero_le_one
    have hi : IntervalIntegrable (fun s => r * L s) volume 0 1 :=
      (continuous_const.mul hL).intervalIntegrable 0 1
    have hscaled :
        (∫ s, r * L s ∂μ) = φ (y + r • ζ) - φ y := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h01
        (hφ.continuous.comp hpath).continuousOn (fun s _ => hderiv s) hi
      rw [intervalIntegral.integral_of_le h01] at h
      simpa only [Function.comp_def, path, mul_one, mul_zero, zero_smul, add_zero] using h
    have hpull : (∫ s, r * L s ∂μ) = r * (∫ s, L s ∂μ) := by
      change (∫ s, r • L s ∂μ) = r • (∫ s, L s ∂μ)
      exact integral_smul r L
    change (∫ s, L s ∂μ) = _
    calc
      (∫ s, L s ∂μ) = r⁻¹ * (r * (∫ s, L s ∂μ)) := by
        rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hr), one_mul]
      _ = r⁻¹ * (φ (y + r • ζ) - φ y) := by rw [← hpull, hscaled]

  calc
    (∫ y : Vec n, D y • (∫ s in I, F (y - (r * s) • ζ))) =
        ∫ y : Vec n, ∫ s, A (s, y) ∂μ := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      exact (integral_smul (D y) (fun s : ℝ => F (y - (r * s) • ζ))).symm
    _ = ∫ p, A p ∂(μ.prod volume) := (integral_prod_symm A hA).symm
    _ = ∫ s, (∫ y : Vec n, A (s, y)) ∂μ := integral_prod A hA
    _ = ∫ s, (∫ y : Vec n, B (s, y)) ∂μ :=
      integral_congr_ae (Eventually.of_forall htranslate)
    _ = ∫ p, B p ∂(μ.prod volume) := (integral_prod B hB).symm
    _ = ∫ y : Vec n, ∫ s, B (s, y) ∂μ := integral_prod_symm B hB
    _ = ∫ y : Vec n, r⁻¹ • ((φ (y + r • ζ) - φ y) • F y) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro y
      change (∫ s, D (y + (r * s) • ζ) • F y ∂μ) = _
      rw [integral_smul_const, hFTC y, mul_smul]
    _ = r⁻¹ • ∫ y : Vec n, (φ (y + r • ζ) - φ y) • F y :=
      integral_smul r⁻¹ (fun y : Vec n => (φ (y + r • ζ) - φ y) • F y)

end Schauder
