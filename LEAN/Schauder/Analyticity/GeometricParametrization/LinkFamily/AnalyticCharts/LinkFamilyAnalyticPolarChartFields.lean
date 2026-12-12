import Schauder.Analyticity.Foundations.SharedAnalysis.AnalyticCkHolderJetAssembly
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderPolarTransportJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces

/-! # Analytic chart fields of polar normal transports -/

namespace Schauder.Analyticity

open Set Metric TauCeti TopologicalSpace
open scoped ContDiff NNReal

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 650000 in
/-- The spatial polar jets on a chart core of a normalized minimal-link
family assemble into an analytic Hölder field on any open subset of that
core. The joint smoothness and the jet equalities refer to the same actual
polar transport. -/
theorem exists_analytic_holderPolarTransportField_on_core (C : AnnularChartCover A)
    (j : Fin C.count) (Ω : Opens (Vec l)) (hΩ : (Ω : Set (Vec l)) ⊆ C.curvatureChartCore j)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {U : Set Z} (hU : IsOpen U)
    (v : Z → NormalSection Γ) {k : ℕ}
    (hSpatial : ContDiffOn ℝ ∞
      (fun z : Z × Vec l => linkPolarNormalTransportAt (v z.1) (A.param (C.index j) z.2))
      (U ×ˢ (A.param (C.index j)).source))
    (J : Z → ∀ i : Fin (k + 1), HolderSpace α (C.curvatureChartCore j)
      (ContinuousMultilinearMap ℝ (fun _ : Fin i.val => Vec l) (Vec d →L[ℝ] Vec d)))
    (hJ : AnalyticOnNhd ℝ J U)
    (hRep : ∀ (b : U) (p : C.curvatureChartCore j) (i : Fin (k + 1)), J b.val i p =
      iteratedFDeriv ℝ i.val (fun q => linkPolarNormalTransportAt (v b.val) (A.param (C.index j) q)) p.val) :
    ∃ V : Z → CkHolderSpaceOn k α Ω (Vec d →L[ℝ] Vec d),
      AnalyticOnNhd ℝ V U ∧ ∀ (b : U) (p : Ω),
        V b.val p = linkPolarNormalTransportAt (v b.val) (A.param (C.index j) p.val) := by
  have hCore : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  let G (z : Z × Vec l) : Vec d →L[ℝ] Vec d :=
    linkPolarNormalTransportAt (v z.1) (A.param (C.index j) z.2)
  let g (b : U) (p : Vec l) := G (b.val,p)
  have hSpatialK : ContDiffOn ℝ k G (U ×ˢ (A.param (C.index j)).source) := hSpatial.of_le (by simp)
  have hg (b : U) : ContDiffOn ℝ k (g b) Ω := by
    have hPair : ContDiff ℝ k (fun p : Vec l => (b.val,p)) := contDiff_const.prodMk contDiff_id
    have hMap : MapsTo (fun p : Vec l => (b.val,p)) Ω (U ×ˢ (A.param (C.index j)).source) :=
      fun p hp => ⟨b.property,hCore (hΩ hp)⟩
    exact hSpatialK.comp hPair.contDiffOn hMap
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  exact exists_analytic_holderChartField_of_jets (F := Vec d →L[ℝ] Vec d) Ω hΩ hU g hg J hJ hRep

end Schauder.Analyticity
