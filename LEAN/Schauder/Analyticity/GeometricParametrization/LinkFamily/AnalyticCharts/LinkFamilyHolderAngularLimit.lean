import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

/-! # Angular convergence from uniform convergence of compatible fields -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

open private cellWeight memLp_cellWeight curvatureCellField memLp_curvatureCellField curvatureCellL from
  Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The order-zero angular jet is controlled by the supremum of the actual
compatible field, with a constant depending only on the fixed integration
cells. -/
theorem exists_norm_holderCurvatureJetL_le_of_uniform_bound (C : AnnularChartCover A) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (f : linkNormalHolderCurvatureSpace C α) {M : ℝ},
      0 ≤ M → (∀ θ, ‖holderCurvatureEvalL C α θ f‖ ≤ M) →
      ‖holderCurvatureJetL C α f‖ ≤ B * M := by
  let w (i : Fin A.count) := (memLp_cellWeight A i).toLp (cellWeight A i)
  let W : ℝ := ∑ i : Fin A.count, ‖w i‖
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => norm_nonneg _
  let P := ContinuousLinearMap.pi fun t : LinkJetIndex A 0 => curvatureCellL C α t.2.1
  let I := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : LinkJetIndex A 0 =>
    Lp (Vec d) 2 (volume : Measure (Vec l)))).symm.toContinuousLinearMap
  refine ⟨‖I‖ * W, mul_nonneg (norm_nonneg _) hW, ?_⟩
  intro f M hM hf
  have hcell (i : Fin A.count) : ‖curvatureCellL C α i f‖ ≤ M * ‖w i‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(memLp_curvatureCellField C i f).coeFn_toLp,
      (memLp_cellWeight A i).coeFn_toLp] with q hq hω
    change curvatureCellL C α i f q = _ at hq
    change w i q = _ at hω
    rw [hq, hω, curvatureCellField, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hf (A.param i q)) (norm_nonneg _)
  have hP : ‖P f‖ ≤ M * W := by
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM hW)).mpr
    intro j
    change ‖curvatureCellL C α j.2.1 f‖ ≤ _
    exact (hcell _).trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ j.2.1)) hM)
  change ‖I (P f)‖ ≤ (‖I‖ * W) * M
  calc
    _ ≤ ‖I‖ * (M * W) := I.le_opNorm_of_le hP
    _ = _ := by ring

/-- Uniform convergence of represented Hölder values on the link implies
convergence of their angular order-zero jets. -/
theorem tendsto_holderCurvatureJetL_of_tendstoUniformly (C : AnnularChartCover A)
    {f : ℕ → linkNormalHolderCurvatureSpace C α} {g : linkNormalHolderCurvatureSpace C α}
    (h : TendstoUniformly (fun n θ => holderCurvatureEvalL C α θ (f n))
      (fun θ => holderCurvatureEvalL C α θ g) atTop) :
    Tendsto (fun n => holderCurvatureJetL C α (f n)) atTop (𝓝 (holderCurvatureJetL C α g)) := by
  obtain ⟨B, hB, hbound⟩ := exists_norm_holderCurvatureJetL_le_of_uniform_bound (α := α) C
  rw [Metric.tendsto_nhds]
  intro ε hε
  let δ := ε / (B + 1)
  have hdenom : 0 < B + 1 := by positivity
  have hδ : 0 < δ := div_pos hε hdenom
  have hBδ : B * δ < ε := by
    dsimp only [δ]
    rw [← mul_div_assoc]
    apply (div_lt_iff₀ hdenom).mpr
    calc
      B * ε < (B + 1) * ε := mul_lt_mul_of_pos_right (lt_add_one B) hε
      _ = ε * (B + 1) := mul_comm _ _
  filter_upwards [Metric.tendstoUniformly_iff.mp h δ hδ] with n hn
  rw [dist_eq_norm, ← map_sub]
  exact (hbound (f n - g) hδ.le fun θ => by
    rw [map_sub, ← dist_eq_norm, dist_comm]
    exact (hn θ).le).trans_lt hBδ

end Schauder.Analyticity
