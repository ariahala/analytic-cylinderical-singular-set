import Schauder.PDE.Heat.Convolution.HeatUnitTimeEndpointGradient
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffPotentialDerivative

namespace Schauder

open MeasureTheory
open scoped NNReal ENNReal Interval

/-- The time-one endpoint minus the square-time scalar potential has a
gradient bound on the interior ball, independent of the target dimension. -/
theorem exists_heatEndpoint_sub_scalarPotential_gradient_bound
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ Ce Cs : ℝ≥0, ∀ (m : ℕ) (w s : Vec n → Vec m) (W S : ℝ≥0),
      Integrable w volume → Integrable s volume →
      (∀ᵐ z ∂volume, ‖w z‖ ≤ (W : ℝ)) →
      (∀ᵐ z ∂volume, ‖s z‖ ≤ (S : ℝ)) →
      ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x ∈ Metric.ball (0 : Vec n) (3 / 4 : ℝ),
          HasFDerivAt
            (fun p => (∫ z, heatKernel 1 (p - z) • w z) -
              ∫ t in (0 : ℝ)..1, (2 * t) • (∫ z, heatKernel (t ^ 2) (p - z) • s z))
            (G x) x) ∧
        (∀ x ∈ Metric.ball (0 : Vec n) (3 / 4 : ℝ),
          ‖G x‖ ≤ (↑(Ce * W + Cs * S) : ℝ)) ∧
        HolderOnWith (Ce * W + Cs * S) α G (Metric.ball 0 (3 / 4 : ℝ)) := by
  obtain ⟨Ce, he⟩ := exists_heatConvolution_unitTime_gradient_bound n hn α hα₀ hα₁
  obtain ⟨Cs, hs⟩ := hasFDerivAt_heatScalarCutoff_squareTime_potential n hn α hα₀ hα₁
  refine ⟨Ce, Cs, ?_⟩
  intro m w s W S hw hsInt hW hS
  obtain ⟨De, hDe, hDeNorm, hDeHolder⟩ := he m w W hw hW
  obtain ⟨Ds, hDs, _, hDsNorm, hDsHolder⟩ := hs m s S hsInt hS
  refine ⟨fun x => De x - Ds x, ?_, ?_, ?_⟩
  · intro x _
    exact (hDe x).sub (hDs x)
  · intro x _
    rw [NNReal.coe_add]
    exact (norm_sub_le _ _).trans (add_le_add (hDeNorm x) (hDsNorm x))
  · intro x hx y hy
    have hinc (K : ℝ≥0) (D : Vec n → (Vec n →L[ℝ] Vec m))
        (hD : HolderOnWith K α D (Metric.ball 0 (3 / 4 : ℝ))) :
        ‖D x - D y‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
      have h := hD x hx y hy
      simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
      have h' := NNReal.coe_le_coe.mpr h
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist,
        dist_eq_norm] using h'
    have hsum :
        ‖(De x - Ds x) - (De y - Ds y)‖ ≤
          (↑(Ce * W + Cs * S) : ℝ) * dist x y ^ (α : ℝ) := by
      have hrearrange :
          (De x - Ds x) - (De y - Ds y) = (De x - De y) - (Ds x - Ds y) := by
        abel
      rw [hrearrange, NNReal.coe_add, add_mul]
      exact (norm_sub_le _ _).trans
        (add_le_add (hinc _ De hDeHolder) (hinc _ Ds hDsHolder))
    simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist,
      dist_eq_norm] using hsum

end Schauder
