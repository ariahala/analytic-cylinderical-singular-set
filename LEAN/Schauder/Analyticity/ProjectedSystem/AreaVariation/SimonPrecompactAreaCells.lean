import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaCells
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-! # Disjoint angular integration cells in precompact physical charts -/

namespace Schauder.Analyticity

open Metric Set MeasureTheory
open scoped ENNReal ContDiff

open private LinkAtlas.iUnion_image_integrationCell LinkAtlas.pairwiseDisjoint_image_integrationCell
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

open private momentCoverAtlas from Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments

/-- Coordinate cells using the atlas restricted to the precompact covering balls. -/
noncomputable def simonPrecompactIntegrationCell (D : AnnularChartCover A) (hk : k = l+1)
    (B : Set (Point n)) (i : Fin D.count) : Set (Vec (k+n)) :=
  simonChartIntegrationCell (momentCoverAtlas D) hk B i

omit [CompactSpace Γ] in
theorem measurableSet_simonPrecompactIntegrationCell (D : AnnularChartCover A) (hk : k = l+1)
    {B : Set (Point n)} (hB : MeasurableSet B) (i : Fin D.count) :
    MeasurableSet (simonPrecompactIntegrationCell D hk B i) :=
  measurableSet_simonChartIntegrationCell (momentCoverAtlas D) hk hB i

omit [CompactSpace Γ] in
/-- Over a relatively compact base, the entire angular cell lies in a compact
subset of the original chart source, including points near the restricted chart boundary. -/
theorem exists_compact_simonPrecompactIntegrationCell_subset (D : AnnularChartCover A) (hk : k = l+1)
    {B K : Set (Point n)} (hBK : B ⊆ K) (hK : IsCompact K)
    (hsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (i : Fin D.count) :
    ∃ T : Set (Vec (k+n)), IsCompact T ∧ simonPrecompactIntegrationCell D hk B i ⊆ T ∧
      T ⊆ simonEuclideanChartSource A n τ hk (D.index i) := by
  let c := simonEuclideanChartCoords n hk
  let T := c ⁻¹' (K ×ˢ closedBall (D.center i) (D.radius i))
  refine ⟨T,c.toHomeomorph.isCompact_preimage.mpr (hK.prod (isCompact_closedBall _ _)),?_,?_⟩
  · exact fun z hz => ⟨hBK hz.1,ball_subset_closedBall hz.2.1.2⟩
  · exact fun z hz => ⟨hsub hz.1,(D.good i).2 (closedBall_subset_closedBall (by linarith only [(D.good i).1]) hz.2)⟩

namespace SimonPhysicalSlice

private theorem image_precompactIntegrationCell
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hk : k = l+1) {B : Set (Point n)}
    (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (i : Fin D.count) :
    P.euclideanLinkChart hk (D.index i) '' simonPrecompactIntegrationCell D hk B i =
      P.ambientParametrization '' ((Subtype.val ⁻¹' B : Set (SimonAnnularCenter n τ)) ×ˢ
        ((momentCoverAtlas D).param i '' (momentCoverAtlas D).integrationCell i)) := by
  let T := simonEuclideanChartCoords n hk
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(⟨(T u).1,hB hu.1⟩,A.param (D.index i) (T u).2),⟨hu.1,⟨_,hu.2,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨p,θ⟩,⟨hp,x,hx,rfl⟩,rfl⟩
    refine ⟨T.symm (p.val,x),?_,?_⟩
    · change T (T.symm (p.val,x)) ∈ B ×ˢ (momentCoverAtlas D).integrationCell i
      rw [T.apply_symm_apply]
      exact ⟨hp,hx⟩
    · change P.ambientLinkChart (D.index i) (T (T.symm (p.val,x))) = _
      rw [T.apply_symm_apply]
      rfl

theorem iUnion_image_precompactIntegrationCell
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hk : k = l+1) {B : Set (Point n)}
    (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    (⋃ i, P.euclideanLinkChart hk (D.index i) '' simonPrecompactIntegrationCell D hk B i) = P.ambientPatch B := by
  simp_rw [P.image_precompactIntegrationCell D hk hB]
  rw [← image_iUnion,← prod_iUnion]
  exact congrArg (fun Z : Set Γ => P.ambientParametrization '' ((Subtype.val ⁻¹' B) ×ˢ Z))
    (LinkAtlas.iUnion_image_integrationCell (momentCoverAtlas D))

theorem EmbeddedRegularSlice.pairwiseDisjoint_image_precompactIntegrationCell
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {B : Set (Point n)} (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    Pairwise (Function.onFun Disjoint (fun i =>
      P.euclideanLinkChart hk (D.index i) '' simonPrecompactIntegrationCell D hk B i)) := by
  have hinj : Function.Injective P.ambientParametrization := (splitCoords d n).symm.injective.comp E.embedding.injective
  intro i j hij
  rw [Function.onFun,P.image_precompactIntegrationCell D hk hB,P.image_precompactIntegrationCell D hk hB]
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨w,hw,he⟩
  have hw' := hinj he
  subst w
  exact Set.disjoint_left.mp (LinkAtlas.pairwiseDisjoint_image_integrationCell (momentCoverAtlas D) hij) hp.2 hw.2

end SimonPhysicalSlice
end Schauder.Analyticity
