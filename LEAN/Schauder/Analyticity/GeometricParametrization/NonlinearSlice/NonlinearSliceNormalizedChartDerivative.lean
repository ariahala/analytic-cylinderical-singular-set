import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeImplicitDerivativeEstimate
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeInverseBound

/-! # First derivatives of an intersection chart after gauge substitution -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

/-- Substituting the solved gauge into an intersection chart adds the product
of the trial derivative bound and the gauge derivative bound to the error of
the fixed-trial chart derivative. -/
theorem norm_fderiv_gaugeSubstitution_sub_id_le
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : G × E → E} {g : E → G} {x : E} {D : G × E →L[ℝ] E} {Dg : E →L[ℝ] G}
    {α K β : ℝ} (hf : HasFDerivAt f D (g x, x)) (hg : HasFDerivAt g Dg x)
    (hFixed : ‖D.comp (inr ℝ G E) - ContinuousLinearMap.id ℝ E‖ ≤ α)
    (hTrial : ‖D.comp (inl ℝ G E)‖ ≤ K) (hGauge : ‖Dg‖ ≤ β) :
    ‖fderiv ℝ (fun y => f (g y, y)) x - ContinuousLinearMap.id ℝ E‖ ≤ α + K * β := by
  let I := ContinuousLinearMap.id ℝ E
  have hGraph : HasFDerivAt (fun y => (g y, y)) (Dg.prod I) x := hg.prodMk (hasFDerivAt_id x)
  have hSplit : D.comp (Dg.prod I) - I = (D.comp (inr ℝ G E) - I) + (D.comp (inl ℝ G E)).comp Dg := by
    ext y
    change D (Dg y, y) - y = (D.comp (inr ℝ G E) y - y) + D.comp (inl ℝ G E) (Dg y)
    rw [add_comm (D.comp (inr ℝ G E) y - y), ← add_sub_assoc]
    exact congrArg (fun z : E => z - y) (D.comp_inl_add_comp_inr (Dg y, y)).symm
  have hK : 0 ≤ K := (norm_nonneg _).trans hTrial
  have hCompose : HasFDerivAt (fun y => f (g y, y)) (D.comp (Dg.prod I)) x :=
    HasFDerivAt.comp (f := fun y => (g y, y)) x hf hGraph
  rw [hCompose.fderiv, hSplit]
  calc
    _ ≤ ‖D.comp (inr ℝ G E) - I‖ + ‖(D.comp (inl ℝ G E)).comp Dg‖ := norm_add_le _ _
    _ ≤ α + K * β := add_le_add hFixed
      ((opNorm_comp_le _ _).trans (mul_le_mul hTrial hGauge (norm_nonneg _) hK))

/-- The derivative of a zero gauge is controlled by the base derivative of
its moments and the inverse bound for their trial derivative. -/
theorem norm_gaugeDerivative_le_of_preconditioned_sub_id_le_half
    {E G F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {M : G × E → F} {g : E → G} {x : E} {D : G × E →L[ℝ] F} {Dg : E →L[ℝ] G}
    (L : G ≃L[ℝ] F) (hM : HasFDerivAt M D (g x, x)) (hg : HasFDerivAt g Dg x)
    (hzero : ∀ᶠ y in 𝓝 x, M (g y, y) = 0)
    (hclose : ‖L.symm.toContinuousLinearMap.comp (D.comp (inl ℝ G E)) -
      ContinuousLinearMap.id ℝ G‖ ≤ (1 / 2 : ℝ)) :
    ‖Dg‖ ≤ (2 * ‖L.symm.toContinuousLinearMap‖) * ‖D.comp (inr ℝ G E)‖ := by
  let swap := (snd ℝ E G).prod (fst ℝ E G)
  have hMswap : HasFDerivAt (fun p : E × G => M (p.2, p.1)) (D.comp swap) (x, g x) :=
    HasFDerivAt.comp (f := swap) (x, g x) hM swap.hasFDerivAt
  have hdiff : (D.comp (inl ℝ G E)).comp Dg = -(D.comp (inr ℝ G E)) :=
    implicitGraph_fderiv_right_comp_eq_neg_left hMswap hg hzero
  obtain ⟨J, hJ, hJinv⟩ :=
    exists_continuousLinearEquiv_of_preconditioned_sub_id_le_half (D.comp (inl ℝ G E)) L hclose
  have hGauge : Dg = J.symm.toContinuousLinearMap.comp (-(D.comp (inr ℝ G E))) := by
    ext y
    have hy := congrArg (fun T : E →L[ℝ] F => T y) hdiff
    change (D.comp (inl ℝ G E)) (Dg y) = (-(D.comp (inr ℝ G E))) y at hy
    rw [← hJ] at hy
    change Dg y = J.symm ((-(D.comp (inr ℝ G E))) y)
    rw [← hy]
    exact (J.symm_apply_apply (Dg y)).symm
  calc
    ‖Dg‖ ≤ ‖J.symm.toContinuousLinearMap‖ * ‖-(D.comp (inr ℝ G E))‖ := by
      rw [hGauge]
      exact opNorm_comp_le _ _
    _ ≤ (2 * ‖L.symm.toContinuousLinearMap‖) * ‖D.comp (inr ℝ G E)‖ := by
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right hJinv (norm_nonneg _)

end Schauder.Analyticity
