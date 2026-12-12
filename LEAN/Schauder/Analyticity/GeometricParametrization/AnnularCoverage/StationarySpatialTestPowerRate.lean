import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySpatialTestScaling
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # Power convergence rates from positive-scale derivative bounds -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped Topology

private theorem limit_le_of_hasDerivAt_nonneg_on_Ioo {f d : ℝ → ℝ} {a R r : ℝ}
    (hLimit : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hDerivative : ∀ s ∈ Ioo (0 : ℝ) R, HasDerivAt f (d s) s)
    (hNonneg : ∀ s ∈ Ioo (0 : ℝ) R, 0 ≤ d s) (hr : r ∈ Ioo (0 : ℝ) R) : a ≤ f r := by
  have hMono : MonotoneOn f (Ioo (0 : ℝ) R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
    · exact fun s hs => (hDerivative s hs).continuousAt.continuousWithinAt
    · rw [isOpen_Ioo.interior_eq]
      exact fun s hs => (hDerivative s hs).differentiableAt.differentiableWithinAt
    · rw [isOpen_Ioo.interior_eq]
      intro s hs
      rw [(hDerivative s hs).deriv]
      exact hNonneg s hs
  apply le_of_tendsto hLimit
  filter_upwards [Ioo_mem_nhdsGT hr.1] with s hs
  exact hMono ⟨hs.1, hs.2.trans hr.2⟩ hr hs.2.le

/-- A power bound on a scale derivative gives the sharp power convergence
bound to the positive-side limit, with constants shared by any family. -/
theorem abs_sub_le_rpow_of_hasDerivAt_of_tendsto_nhdsGT {f d : ℝ → ℝ} {a C α R r : ℝ}
    (hα : 0 < α) (hLimit : Tendsto f (𝓝[>] 0) (𝓝 a))
    (hDerivative : ∀ s ∈ Ioo (0 : ℝ) R, HasDerivAt f (d s) s)
    (hBound : ∀ s ∈ Ioo (0 : ℝ) R, |d s| ≤ C * s ^ (α - 1))
    (hr : r ∈ Ioo (0 : ℝ) R) : |f r - a| ≤ (C / α) * r ^ α := by
  let P (s : ℝ) := (C / α) * s ^ α
  have hPower (s : ℝ) (hs : 0 < s) : HasDerivAt P (C * s ^ (α - 1)) s := by
    have h := (Real.hasDerivAt_rpow_const (x := s) (p := α) (Or.inl hs.ne')).const_mul (C / α)
    rwa [← mul_assoc, div_mul_cancel₀ _ hα.ne'] at h
  have hPow₀ : Tendsto (fun s : ℝ => s ^ α) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_right nhdsWithin_le_nhds
    exact h.rpow_const_nhds_zero hα
  have hP₀ : Tendsto P (𝓝[>] 0) (𝓝 0) := by
    simpa only [P, mul_zero] using hPow₀.const_mul (C / α)
  have hPlus₀ : Tendsto (fun s => P s + f s) (𝓝[>] 0) (𝓝 a) := by
    simpa only [zero_add] using hP₀.add hLimit
  have hMinus₀ : Tendsto (fun s => P s - f s) (𝓝[>] 0) (𝓝 (-a)) := by
    simpa only [zero_sub] using hP₀.sub hLimit
  have hPlus : a ≤ P r + f r :=
    limit_le_of_hasDerivAt_nonneg_on_Ioo (f := fun s => P s + f s)
      (d := fun s => C * s ^ (α - 1) + d s) hPlus₀
      (fun s hs => (hPower s hs.1).add (hDerivative s hs))
      (fun s hs => by linarith only [(abs_le.mp (hBound s hs)).1]) hr
  have hMinus : -a ≤ P r - f r :=
    limit_le_of_hasDerivAt_nonneg_on_Ioo (f := fun s => P s - f s)
      (d := fun s => C * s ^ (α - 1) - d s) hMinus₀
      (fun s hs => (hPower s hs.1).sub (hDerivative s hs))
      (fun s hs => sub_nonneg.mpr (abs_le.mp (hBound s hs)).2) hr
  exact abs_le.mpr ⟨by linarith only [hPlus], by linarith only [hMinus]⟩

variable {D N : ℕ} {M : VarifoldMeasure D}

/-- A positive power bound on the perpendicular radial test integral gives a
power rate for the spatial tests of the actual stationary blow-ups. -/
theorem IsMultiplicityOneStationary.abs_spatialTest_blowup_sub_le_of_integral_radial_bound
    (hM : IsMultiplicityOneStationary N M) (c : Vec D) {φ : Vec D → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hCompact : HasCompactSupport φ)
    {a C α R r : ℝ} (hα : 0 < α)
    (hLimit : Tendsto (fun ρ => ∫ x, φ x ∂(weight (blowup N M c ρ))) (𝓝[>] 0) (𝓝 a))
    (hBound : ∀ ρ ∈ Ioo (0 : ℝ) R,
      |∫ x, fderiv ℝ φ (ρ⁻¹ • (x-c))
        (ρ⁻¹ • (x-c) - tangentProjection (weight M).support x (ρ⁻¹ • (x-c))) ∂(weight M)| ≤
        C * ρ ^ ((N : ℝ) + α))
    (hr : r ∈ Ioo (0 : ℝ) R) :
    |(∫ x, φ x ∂(weight (blowup N M c r))) - a| ≤ (C / α) * r ^ α := by
  let G (ρ : ℝ) := ∫ x, fderiv ℝ φ (ρ⁻¹ • (x-c))
    (ρ⁻¹ • (x-c) - tangentProjection (weight M).support x (ρ⁻¹ • (x-c))) ∂(weight M)
  let d (ρ : ℝ) := -(ρ ^ (-(N : ℤ) - 1)) * G ρ
  apply abs_sub_le_rpow_of_hasDerivAt_of_tendsto_nhdsGT (d := d) hα hLimit
    (fun ρ hρ => hM.hasDerivAt_integral_weight_blowup_spatialTest c hφ hCompact hρ.1) ?_ hr
  intro ρ hρ
  have hPow : 0 ≤ ρ ^ (-(N : ℤ) - 1) := zpow_nonneg hρ.1.le _
  have hExponent : ((-(N : ℤ) - 1 : ℤ) : ℝ) + ((N : ℝ) + α) = α - 1 := by
    push_cast
    ring
  calc
    |d ρ| = ρ ^ (-(N : ℤ) - 1) * |G ρ| := by
      change |-(ρ ^ (-(N : ℤ) - 1)) * G ρ| = _
      rw [abs_mul, abs_neg, abs_of_nonneg hPow]
    _ ≤ ρ ^ (-(N : ℤ) - 1) * (C * ρ ^ ((N : ℝ) + α)) :=
      mul_le_mul_of_nonneg_left (hBound ρ hρ) hPow
    _ = _ := by
      rw [mul_left_comm, ← Real.rpow_intCast, ← Real.rpow_add hρ.1, hExponent]

end Schauder.Analyticity
