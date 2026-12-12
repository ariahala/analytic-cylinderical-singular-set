import Schauder.PDE.Heat.Divergence.HeatDivergencePotentialSegment
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeHolder

namespace Schauder

open MeasureTheory
open scoped NNReal

/-- Directional time integrals define continuous linear maps with pointwise
and Hölder bounds in operator norm. -/
theorem exists_bounded_linearMap_of_directional_time_integrals
    {n m : ℕ} (μ : Measure ℝ) (α c₀ cα : ℝ≥0)
    (H : Vec n → ℝ → Vec n → Vec m)
    (hint : ∀ x d, Integrable (fun s => H x s d) μ)
    (hadd : ∀ x d e, (fun s => H x s (d + e)) =ᵐ[μ]
      (fun s => H x s d + H x s e))
    (hsmul : ∀ x (a : ℝ) d, (fun s => H x s (a • d)) =ᵐ[μ]
      (fun s => a • H x s d))
    (hpoint : ∀ x d, (∫ s, ‖H x s d‖ ∂μ) ≤ (c₀ : ℝ) * ‖d‖)
    (hpair : ∀ x y d, (∫ s, ‖H x s d - H y s d‖ ∂μ) ≤
      ((cα : ℝ) * ‖x - y‖ ^ (α : ℝ)) * ‖d‖) :
    ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
      (∀ x d, G x d = ∫ s, H x s d ∂μ) ∧
      (∀ x, ‖G x‖ ≤ (c₀ : ℝ)) ∧
      (∀ x y, ‖G x - G y‖ ≤ (cα : ℝ) * ‖x - y‖ ^ (α : ℝ)) := by
  let L (x : Vec n) : Vec n →ₗ[ℝ] Vec m :=
    { toFun := fun d => ∫ s, H x s d ∂μ
      map_add' := by
        intro d e
        calc
          (∫ s, H x s (d + e) ∂μ) = ∫ s, (H x s d + H x s e) ∂μ :=
            integral_congr_ae (hadd x d e)
          _ = _ := integral_add (hint x d) (hint x e)
      map_smul' := by
        intro a d
        change (∫ s, H x s (a • d) ∂μ) = a • (∫ s, H x s d ∂μ)
        calc
          _ = ∫ s, a • H x s d ∂μ := integral_congr_ae (hsmul x a d)
          _ = _ := by rw [integral_smul] }
  have hbound (x d : Vec n) : ‖L x d‖ ≤ (c₀ : ℝ) * ‖d‖ :=
    (norm_integral_le_integral_norm (fun s => H x s d)).trans (hpoint x d)
  let G (x : Vec n) : Vec n →L[ℝ] Vec m :=
    (L x).mkContinuous (c₀ : ℝ) (hbound x)
  have hG (x d : Vec n) : G x d = ∫ s, H x s d ∂μ := rfl
  refine ⟨G, hG, ?_, ?_⟩
  · intro x
    exact (G x).opNorm_le_bound c₀.coe_nonneg (hbound x)
  · intro x y
    have hnonneg : 0 ≤ (cα : ℝ) * ‖x - y‖ ^ (α : ℝ) :=
      mul_nonneg cα.coe_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    apply (G x - G y).opNorm_le_bound hnonneg
    intro d
    change ‖G x d - G y d‖ ≤ _
    rw [hG x d, hG y d, ← integral_sub (hint x d) (hint y d)]
    exact (norm_integral_le_integral_norm (fun s => H x s d - H y s d)).trans
      (hpair x y d)

end Schauder
