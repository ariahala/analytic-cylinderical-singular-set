import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticHigherFamily
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticHigherJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticHigherPosition
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderPolarTransportJets
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyJointRawFrame
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyJointSpatialSmoothness

/-! # Lemma 3.1: the analytic family of minimal links -/

namespace Schauder.Analyticity

open Set Metric TauCeti
open scoped NNReal ContDiff Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem holderHeightSection_zero (C : AnnularChartCover A) :
    holderHeightSection C (0 : linkNormalHolderHeightSpace C α) = 0 := by
  apply holderHeightSection_eq_of_represents
  intro j q
  change (0 : Vec d) = (0 : LinkHolderChartHeights C α) j q
  simp

set_option cleanup.letToHave false in
set_option maxHeartbeats 4200000 in
/-- The normalized analytic minimal-link family of Lemma 3.1, on one
parameter ball for all orders. Higher norms use a fixed finite chart
cover, and normal transport is represented by its ambient linear operator. -/
theorem exists_analytic_minimalLinkFamily
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    let E := ↥(linkDegreeOneSubspace A k)
    ∃ (V : E → linkNormalHolderHeightSpace C α)
      (ρ : ℝ) (K : Fin A.count → Set (Vec l)) (η : ℝ),
    let U : Set E := ball 0 ρ
    let v := fun b => holderHeightSection C (V b)
    let T := fun b θ => linkPolarNormalTransportAt (v b) θ
    0 < ρ ∧ 0 < η ∧ v 0 = 0 ∧
    HasFDerivAt V (linkDegreeOneHolderInclusion C hsphere k hα₁.le) 0 ∧
    (∀ b ∈ U, holderHeightDegreeOneL C hα₁.le k (V b) = b ∧
      isC2MinimalLinkGraph A (v b) ∧
      (∃ w : SmoothNormalSection A, w.val = v b ∧ normalizedLinkParameter A k w b) ∧
      ∃ B : LinkAtlas l (range (linkDirection (v b))), is_minimal_spherical_link B) ∧
    (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
    (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
    (∀ w : NormalSection Γ, isC2MinimalLinkGraph A w →
      (∀ i m, m ≤ 2 → ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ m (fun q => (w (A.param i q)).val) p‖ < η) →
      ∃! b : U, v b.val = w) ∧
    (∀ n : ℕ, ∃ W : E → linkNormalChartHolderSpace C (2 + n) α,
      AnalyticOnNhd ℝ W U ∧ ∀ b ∈ U, linkHigherHolderHeightInclusionL C hα₁.le n (W b) = V b) ∧
    (∀ (n : ℕ) (j : Fin C.count), ∃ P : E → CkHolderSpaceOn (2 + n) α (C.heightChartOpens j) (Vec d),
      AnalyticOnNhd ℝ P U ∧ ∀ b ∈ U, ∀ q : C.heightChartOpens j,
        P b q = (linkNormalGraphChart A (v b) (C.index j) q).val) ∧
    (∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : E × Vec l => (linkNormalGraphChart A (v z.1) i z.2).val)
        (U ×ˢ (A.param i).source) ∧
      ContDiffOn ℝ ∞ (fun z : E × Vec l => T z.1 (A.param i z.2))
        (U ×ˢ (A.param i).source)) ∧
    (∀ θ : Γ, T 0 θ = 1) ∧
    (∀ (b : U) (θ : Γ), ∃ L : sphericalNormalFiber Γ θ ≃ₗᵢ[ℝ]
        sphericalNormalFiber (range (linkDirection (v b.val))) (linkNormalGraphPoint (v b.val) θ),
      ∀ x : sphericalNormalFiber Γ θ, (L x).val = T b.val θ x.val) ∧
    (∀ (j : Fin C.count) (n : ℕ),
      let _ : NormedAddCommGroup (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.toNormedAddCommGroup
      let _ (m : Fin (n + 1)) : NormedAddCommGroup
          (ContinuousMultilinearMap ℝ (fun _ : Fin m.val => Vec l) (Vec d →L[ℝ] Vec d)) :=
        ContinuousMultilinearMap.normedAddCommGroup'
      ∃ H : E → ∀ m : Fin (n + 1), HolderSpace α (C.curvatureChartCore j)
        (ContinuousMultilinearMap ℝ (fun _ : Fin m.val => Vec l) (Vec d →L[ℝ] Vec d)),
      AnalyticOnNhd ℝ H U ∧ ∀ (b : U) (p : C.curvatureChartCore j) (m : Fin (n + 1)),
        H b.val m p =
          iteratedFDeriv ℝ m (fun q => T b.val (A.param (C.index j) q)) p.val) := by
  obtain ⟨V, ρ, K, η, hρ, hη, hV0, hVd, hNorm, hFamily, hHigher, hK, hCover, hExhaust⟩ :=
    exists_normalized_minimalLinkFamily_analytic_higher C hsphere hk hmin hα hα₁ hint
  let E := ↥(linkDegreeOneSubspace A k)
  let U : Set E := ball 0 ρ
  let v (b : E) := holderHeightSection C (V b)
  let T (b : E) (θ : Γ) := linkPolarNormalTransportAt (v b) θ
  let height (b : U) : SmoothNormalSection A :=
    ⟨v b.val, fun i m => ((hFamily b.val b.property).2.1 i).1.of_le (by simp)⟩
  have hMin (b : E) (hb : b ∈ U) : isC2MinimalLinkGraph A (v b) := (hFamily b hb).1
  have hGap (b : U) (θ : Γ) := (hFamily b.val b.property).2.2 θ
  choose W hW hRep using hHigher
  have hJoint (i : Fin A.count) := contDiffOn_holderHeightSection_joint C hα₁.le
    isOpen_ball V W hW hRep i
  have hHeightJets (j : Fin C.count) :
      analyticNormalSectionJetsOnChart A U height (C.index j) (C.curvatureChartCore j) := by
    intro m
    obtain ⟨F, hF, hval⟩ := exists_analytic_heightJets_on_fixed_chart C hα₁.le V
      (n := m) (m := m) (by omega) (W m) (hW m) (hRep m) j (K := C.curvatureChartCore j)
      (closedBall_subset_ball (by linarith only [(C.good j).1]))
    exact ⟨F, hF, fun b p => hval b.val b.property p⟩
  have hCoreSource (j : Fin C.count) : C.curvatureChartCore j ⊆ (A.param (C.index j)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  refine ⟨V, ρ, K, η, hρ, hη, ?_, hVd, ?_, hK, hCover, hExhaust,
    fun n => ⟨W n, hW n, hRep n⟩, ?_, ?_, ?_, ?_, ?_⟩
  · change holderHeightSection C (V 0) = 0
    rw [hV0]
    exact holderHeightSection_zero C
  · intro b hb
    let w := height ⟨b, hb⟩
    refine ⟨hNorm b, hMin b hb, ⟨w, rfl, ?_⟩,
      exists_is_minimal_spherical_link_of_isC2MinimalLinkGraph A hmin.1 w (hMin b hb)⟩
    exact (normalizedLinkParameter_iff_holderHeightDegreeOneL C hsphere hα₁.le (V b) w
      (holderHeightSection_apply C (V b)) b).mpr (hNorm b)
  · intro n j
    exact exists_analytic_higherHolder_graphChart C hsphere hα₁.le isOpen_ball V n
      (W n) (hW n) (hRep n)
      (fun b hb k => ((hFamily b hb).2.1 (C.index k)).1)
      (fun b hb k => ((hFamily b hb).2.1 (C.index k)).2) j
  · intro i
    exact ⟨contDiffOn_linkNormalGraphChart_joint C hsphere hα₁.le isOpen_ball V W hW hRep i,
      contDiffOn_linkPolarNormalTransportAt_of_joint_height v isOpen_ball i hsphere hMin
        (fun b hb θ => hGap ⟨b, hb⟩ θ) (hJoint i)⟩
  · intro θ
    change linkPolarNormalTransportAt (holderHeightSection C (V 0)) θ = 1
    rw [hV0, holderHeightSection_zero, linkPolarNormalTransportAt_zero hsphere]
  · intro b θ
    exact exists_linkPolarNormalTransportAt_isometry (v b.val) θ (hGap b θ)
  · intro j n
    have hJets (m : Fin (n + 1)) := exists_analytic_holderPolarTransportJets_on_chart
      isOpen_ball height (C.index j) (K := C.curvatureChartCore j) (isCompact_closedBall _ _) (convex_closedBall _ _)
      (hCoreSource j) (hHeightJets j) (fun b => hMin b.val b.property) hsphere hGap hα₁.le m.val
    choose J hJ hJet using hJets
    exact ⟨fun b m => J m b, AnalyticOnNhd.pi hJ,
      fun b p m => hJet m b p⟩

end Schauder.Analyticity
