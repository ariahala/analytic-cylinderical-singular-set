import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonStability

/-! # Ordinary base jets of the normalized gauge parameters -/

namespace Schauder.Analyticity

open Set Filter Metric ContinuousLinearMap
open scoped Topology ContDiff

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The equation of a single normalized gauge zero gives all its positive
ordinary jets with a constant fixed before the residual and the zero. -/
theorem exists_gaugeRoot_ordinaryJetBound (m : ℕ) (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ (M : E × X → Y) (g : E → X) (L : E → X ≃L[ℝ] Y)
      {S : Set E}, IsOpen S → ContDiffOn ℝ ∞ g S →
      (∀ e ∈ S, M (e,g e) = 0 ∧ ContDiffAt ℝ ∞ M (e,g e) ∧ ‖(L e).symm.toContinuousLinearMap‖ ≤ K ∧
        ‖(L e).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => M (e,x)) (g e)) -
            ContinuousLinearMap.id ℝ X‖ ≤ 1/2 ∧
        ∀ j ≤ m+1, ‖iteratedFDeriv ℝ j M (e,g e)‖ ≤ H) →
      ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ m+1 → ‖iteratedFDeriv ℝ j g e‖ ≤ D := by
  obtain ⟨D,_,hD⟩ := exists_implicitGraph_jetBound (E := E) (X := X) (Y := Y) (m+1) H (2*K) hH
    (by positivity)
  refine ⟨max 1 D,le_max_left _ _,?_⟩
  intro M g L S hS hg h e he j hj hj'
  obtain ⟨_,hM,hL,hnear,hJ⟩ := h e he
  have hzero : ∀ᶠ q in 𝓝 e, M (q,g q) = 0 := by
    filter_upwards [hS.mem_nhds he] with q hq
    exact (h q hq).1
  have hDV : fderiv ℝ (fun x => M (e,x)) (g e) =
      (fderiv ℝ M (e,g e)).comp (inr ℝ E X) :=
    ((hM.differentiableAt (by simp)).hasFDerivAt.comp (g e) (hasFDerivAt_prodMk_right e (g e))).fderiv
  have hlow (v : X) : ‖v‖ ≤ 2*K*‖fderiv ℝ M (e,g e) (0,v)‖ := by
    have h' := norm_le_of_preconditioned_gaugeJacobian (L e) _ hL hnear v
    simpa only [hDV,comp_apply,inr_apply] using h'
  exact (hD M g e hM (hg.contDiffAt (hS.mem_nhds he)) hzero
    (by simpa only [norm_iteratedFDeriv_one] using hJ 1 (by omega)) hlow
    (fun k _ hk => hJ k hk) j hj hj').trans (le_max_right _ _)

end Schauder.Analyticity
