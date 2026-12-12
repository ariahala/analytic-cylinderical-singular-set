import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyC2MinimalHolderHeight
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightSection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphBootstrap

/-! # The uniform Hölder estimate for C² minimal competitors -/

namespace Schauder.Analyticity

open Metric
open scoped NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

attribute [local irreducible] holderHeightDegreeOneL holderCurvatureDegreeOneL
  linkDegreeOneHolderInclusion holderCurvatureComplementL

set_option cleanup.letToHave false in
/-- Under complementary invertibility, every sufficiently C²-small minimal
competitor has a compatible Hölder representative of norm at most `B * η`.
The estimate is uniform over the competitors on the doubled chart balls. -/
theorem exists_c2MinimalLinkGraph_uniform_holder_estimate
    (C : AnnularChartCover A) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα₀ : 0 < α) (hα₁ : α < 1)
    {k : ℕ} (hk : k = l + 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0) (hM₀ : M 0 = 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M)
    (hbij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M)) :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧ ∀ (v : NormalSection Γ) (η : ℝ),
      isC2MinimalLinkGraph A v → 0 < η → η < δ →
      (∀ (j : Fin C.count) (m : Fin 3), ∀ p ∈ closedBall (C.center j) (2 * C.radius j),
        ‖iteratedFDeriv ℝ (m : ℕ) (fun q => (v (A.param (C.index j) q)).val) p‖ < η) →
      ∃ W : linkNormalHolderHeightSpace C α, holderHeightSection C W = v ∧ ‖W‖ ≤ B * η := by
  have rep := exists_c2MinimalLinkGraph_holderHeight C hmin
  have bound := exists_represented_minimalGraph_holder_bound_of_complementary_bijective
    C hsphere hα₁.le hα₀ hk M hε hM hM₀ hGeo hbij
  let B := bound.choose
  have radius := bound.choose_spec
  let s := radius.choose
  let t := rep.choose
  refine ⟨B, min s t, radius.choose_spec.1, lt_min radius.choose_spec.2.1 rep.choose_spec.1, ?_⟩
  intro v η hv hη hsmall hjets
  have witness := rep.choose_spec.2 v hv η hη (hsmall.trans_le (min_le_right _ _)) hjets hα₀ hα₁
  let W := witness.choose
  have hW := witness.choose_spec
  exact ⟨W, holderHeightSection_eq_of_represents C W v (fun j p => (hW j p).symm),
    radius.choose_spec.2.2 v W η hv hW hη (hsmall.trans_le (min_le_left _ _)) hjets⟩

end Schauder.Analyticity
