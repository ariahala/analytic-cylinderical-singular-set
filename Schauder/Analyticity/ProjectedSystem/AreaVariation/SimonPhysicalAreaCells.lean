import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonStationaryChart
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy

/-! # Area and integration across all angular charts of a Simon slice -/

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

/-- The Euclidean preimage of a base set times a disjoint link integration cell. -/
noncomputable def simonChartIntegrationCell (A : LinkAtlas l Γ) (hk : k = l+1) (B : Set (Point n)) (i : Fin A.count) :
    Set (Vec (k+n)) := (simonEuclideanChartCoords n hk) ⁻¹' (B ×ˢ A.integrationCell i)

omit [CompactSpace Γ] in
theorem measurableSet_simonChartIntegrationCell (A : LinkAtlas l Γ) (hk : k = l+1)
    {B : Set (Point n)} (hB : MeasurableSet B) (i : Fin A.count) :
    MeasurableSet (simonChartIntegrationCell A hk B i) :=
  (hB.prod (A.measurableSet_integrationCell i)).preimage (simonEuclideanChartCoords n hk).continuous.measurable

omit [CompactSpace Γ] in
theorem simonChartIntegrationCell_subset_source (A : LinkAtlas l Γ) (hk : k = l+1)
    {B : Set (Point n)} (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (i : Fin A.count) :
    simonChartIntegrationCell A hk B i ⊆ simonEuclideanChartSource A n τ hk i :=
  fun _ hx => ⟨hB hx.1, hx.2.1⟩

namespace SimonPhysicalSlice

/-- The entire angular image over a physical base set. -/
noncomputable def ambientPatch (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (B : Set (Point n)) :
    Set (Vec (d+n)) := P.ambientParametrization ''
      ((Subtype.val ⁻¹' B : Set (SimonAnnularCenter n τ)) ×ˢ (univ : Set Γ))

theorem image_chartIntegrationCell
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) {B : Set (Point n)} (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (i : Fin A.count) :
    P.euclideanLinkChart hk i '' simonChartIntegrationCell A hk B i =
      P.ambientParametrization '' ((Subtype.val ⁻¹' B : Set (SimonAnnularCenter n τ)) ×ˢ
        ((A.param i) '' A.integrationCell i)) := by
  let T := simonEuclideanChartCoords n hk
  ext z
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨(⟨(T u).1,hB hu.1⟩,A.param i (T u).2),⟨hu.1,⟨_,hu.2,rfl⟩⟩,rfl⟩
  · rintro ⟨⟨p,θ⟩,⟨hp,x,hx,rfl⟩,rfl⟩
    refine ⟨T.symm (p.val,x),?_,?_⟩
    · change T (T.symm (p.val,x)) ∈ B ×ˢ A.integrationCell i
      rw [T.apply_symm_apply]
      exact ⟨hp,hx⟩
    · change P.ambientLinkChart i (T (T.symm (p.val,x))) = _
      rw [T.apply_symm_apply]
      rfl

theorem iUnion_image_chartIntegrationCell
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hk : k = l+1) {B : Set (Point n)} (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    (⋃ i, P.euclideanLinkChart hk i '' simonChartIntegrationCell A hk B i) = P.ambientPatch B := by
  simp_rw [P.image_chartIntegrationCell hk hB]
  rw [← image_iUnion,← prod_iUnion,LinkAtlas.iUnion_image_integrationCell A]
  rfl

namespace EmbeddedRegularSlice

theorem pairwiseDisjoint_image_chartIntegrationCell (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) {B : Set (Point n)} (hB : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    Pairwise (Function.onFun Disjoint (fun i => P.euclideanLinkChart hk i '' simonChartIntegrationCell A hk B i)) := by
  have hinj : Function.Injective P.ambientParametrization := (splitCoords d n).symm.injective.comp E.embedding.injective
  intro i j hij
  rw [Function.onFun,P.image_chartIntegrationCell hk hB,P.image_chartIntegrationCell hk hB]
  apply Set.disjoint_left.mpr
  rintro z ⟨p,hp,rfl⟩ ⟨w,hw,he⟩
  have hw' := hinj he
  subst w
  exact Set.disjoint_left.mp (LinkAtlas.pairwiseDisjoint_image_integrationCell A hij) hp.2 hw.2

theorem measurableSet_image_chartIntegrationCell (E : P.EmbeddedRegularSlice D smallness distortion)
    (hk : k = l+1) (p₀ : SimonAnnularCenter n τ) {B : Set (Point n)}
    (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) (i : Fin A.count) :
    MeasurableSet (P.euclideanLinkChart hk i '' simonChartIntegrationCell A hk B i) := by
  obtain ⟨_,_,_,hi,hsm,_⟩ := E.euclideanSupportChart_properties hk p₀ i
  have hs := simonChartIntegrationCell_subset_source A hk hsub i
  exact (measurableSet_simonChartIntegrationCell A hk hB i).image_of_continuousOn_injOn
    (hsm.continuousOn.mono hs) (hi.mono hs)

/-- The mass of the entire angular patch over a measurable base is the sum
of its Euclidean chart Jacobian integrals over disjoint cells. -/
theorem weight_ambientPatch_eq_sum (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B : Set (Point n)} (hB : MeasurableSet B) (hsub : B ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ) :
    weight M (P.ambientPatch B) = ∑ i, ∫⁻ x in simonChartIntegrationCell A hk B i,
      ENNReal.ofReal (regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) x)) := by
  rw [← P.iUnion_image_chartIntegrationCell hk hsub, measure_iUnion
    (E.pairwiseDisjoint_image_chartIntegrationCell hk hsub)
    (E.measurableSet_image_chartIntegrationCell hk p₀ hB hsub), tsum_fintype]
  exact Finset.sum_congr rfl fun i _ => E.weight_euclideanLinkChart hM hk p₀ i
    (measurableSet_simonChartIntegrationCell A hk hB i) (simonChartIntegrationCell_subset_source A hk hsub i)

end EmbeddedRegularSlice
end SimonPhysicalSlice
end Schauder.Analyticity
