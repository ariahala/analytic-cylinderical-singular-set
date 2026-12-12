import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection

/-! # From the pointwise Jacobi equation to the Hölder curvature derivative -/

namespace Schauder.Analyticity

open Metric TauCeti
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

/-- The pointwise shifted Jacobi equation on the covering cores is an
identity for the Fréchet derivative in the global Hölder curvature space. -/
theorem fderiv_projectedMeanCurvature_eq_of_projectedJacobi_chart
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (V : linkNormalHolderHeightSpace C α) (f : linkNormalHolderCurvatureSpace C α)
    (hChart : ∀ (j : Fin C.count) (p : C.curvatureChartCore j),
      let hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
        (C.good j).2 (closedBall_subset_closedBall
          (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
      projectedNormalGraphCurvatureLinearizationOfJet A (holderHeightSection C V)
        (C.index j) ⟨p.val, hp⟩ = f.val j p) :
    fderiv ℝ M 0 V = f := by
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro p
  exact (fderiv_projectedMeanCurvature_on_normalHolderSections_apply A C hsphere M hε hM hGeo
    V (holderHeightSection C V) (holderHeightSection_apply C V) j p).trans (hChart j p)

/-- A pointwise Jacobi solution on the complementary height space maps to
its datum under the complementary curvature derivative. -/
theorem holderComplementaryCurvatureDerivative_apply_eq_of_projectedJacobi_chart
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) (k : ℕ)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (V : (holderHeightDegreeOneL C hα k).ker) (f : (holderCurvatureDegreeOneL C α k).ker)
    (hChart : ∀ (j : Fin C.count) (p : C.curvatureChartCore j),
      let hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
        (C.good j).2 (closedBall_subset_closedBall
          (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
      projectedNormalGraphCurvatureLinearizationOfJet A (holderHeightSection C V.val)
        (C.index j) ⟨p.val, hp⟩ = f.val.val j p) :
    holderComplementaryCurvatureDerivative C hsphere hα k M V = f := by
  change holderCurvatureComplementL C hsphere hα k (fderiv ℝ M 0 V.val) = f
  rw [fderiv_projectedMeanCurvature_eq_of_projectedJacobi_chart C hsphere M hε hM hGeo
    V.val f.val hChart]
  exact holderCurvatureComplementL_apply_ker C hsphere hα k f

end Schauder.Analyticity
