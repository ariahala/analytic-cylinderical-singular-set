import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureChartRestriction
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Holder

/-! # Cutoff products of compatible Hölder curvature fields -/

namespace Schauder.Analyticity

open Set
open scoped NNReal ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- A fixed compactly supported chart cutoff turns a global compatible
curvature field into a bounded Hölder field on the whole coordinate space.
The two constants depend on the chart and cutoff and precede the field. -/
theorem exists_holderWith_and_norm_cutoff_holderCurvatureEvalL
    (C : AnnularChartCover A) (i : Fin A.count) (hα : α ≤ 1) (χ : Vec l → ℝ)
    (hχ : ContDiff ℝ 1 χ) (hcompact : HasCompactSupport χ)
    (hsource : tsupport χ ⊆ (A.param i).source) :
    ∃ B L : ℝ≥0, ∀ F : linkNormalHolderCurvatureSpace C α,
      let u := fun p => χ p • holderCurvatureEvalL C α (A.param i p) F
      tsupport u ⊆ tsupport χ ∧ (∀ p, ‖u p‖ ≤ (B : ℝ) * ‖F‖) ∧
        HolderWith (L * ‖F‖₊) α u := by
  obtain ⟨M, hχH, hχM⟩ := hχ.exists_holderWith_and_norm_le_of_hasCompactSupport hcompact hα
  obtain ⟨T, hT⟩ := exists_holderOnWith_holderCurvatureEvalL_on_compact_chart
    (α := α) C i hcompact hsource
  refine ⟨M, M * (T + 1), fun F => ?_⟩
  let U (p : Vec l) := holderCurvatureEvalL C α (A.param i p) F
  have hU (p : Vec l) : ‖U p‖ ≤ ‖F‖ := norm_holderCurvatureEvalL_apply_le C F (A.param i p)
  refine ⟨tsupport_smul_subset_left χ U, fun p => ?_, ?_⟩
  · change ‖χ p • U p‖ ≤ _
    rw [norm_smul]
    exact mul_le_mul (hχM p) (hU p) (norm_nonneg _) M.coe_nonneg
  · have hField : HolderOnWith (T * ‖F‖₊) α U (tsupport χ) := hT F
    have hProd := hχH.smul_of_eq_zero (Mf := ‖F‖₊) hField hχM
      (fun p _ => by simpa only [coe_nnNorm] using hU p)
      (fun p hp => image_eq_zero_of_notMem_tsupport hp)
    have hConst : M * (T * ‖F‖₊) + ‖F‖₊ * M = M * (T + 1) * ‖F‖₊ := by ring
    rw [hConst] at hProd
    exact hProd

end Schauder.Analyticity
