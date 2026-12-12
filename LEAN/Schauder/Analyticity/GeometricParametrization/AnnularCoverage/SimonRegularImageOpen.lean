import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalSliceImmersion
import Schauder.Analyticity.Foundations.ModelCone.RegularImageOpen

/-! # Local openness of the physical Simon parametrization in the support -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- A physical link chart in the original Euclidean coordinates of the varifold. -/
noncomputable def ambientLinkChart (i : Fin A.count) (z : Point n × Vec l) : Vec (d+n) :=
  (splitCoords d n).symm (simonSlicePoint v P.height P.gauge z.1 (A.param i z.2))

/-- The reconstructed physical parametrization in the original Euclidean coordinates. -/
noncomputable def ambientParametrization (z : SimonAnnularCenter n τ × Γ) : Vec (d+n) :=
  (splitCoords d n).symm (P.parametrization z)

theorem ambientParametrization_mem_regular (z : SimonAnnularCenter n τ × Γ) :
    P.ambientParametrization z ∈ regularSet (k+n) (weight M).support := by
  obtain ⟨w,hw,he⟩ := P.range_parametrization_subset_regular (mem_range_self z)
  change (splitCoords d n).symm (P.parametrization z) ∈ _
  rwa [← he, ContinuousLinearEquiv.symm_apply_apply]

set_option cleanup.letToHave false in
/-- The physical angular chart has a relatively open image germ in the full
ambient support at every point of the smooth immersion. -/
theorem map_nhds_ambientLinkChart (hk : k = l+1) (i : Fin A.count)
    (p : SimonAnnularCenter n τ) {x : Vec l}
    (hImm :
      let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
      ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x))) :
    map (P.ambientLinkChart i) (𝓝 (p.val,x)) =
      𝓝[(weight M).support] (P.ambientLinkChart i (p.val,x)) := by
  let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
  let Ξ := (splitCoords d n).symm
  change ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x)) at hImm
  have hd : fderiv ℝ (Ξ ∘ F) (p.val,x) = Ξ.toContinuousLinearMap.comp (fderiv ℝ F (p.val,x)) :=
    Ξ.comp_fderiv
  have hdim : Module.finrank ℝ (Point n × Vec l) = k+n := by
    simp only [Point,Vec,Module.finrank_prod,Module.finrank_self,finrank_euclideanSpace_fin]
    omega
  have hreg := P.ambientParametrization_mem_regular (p, A.param i x)
  apply map_nhds_eq_nhdsWithin_of_fullRank hdim
  · exact Ξ.contDiff.contDiffAt.comp (p.val,x) (hImm.1.of_le (by simp))
  · change Function.Injective (fderiv ℝ (Ξ ∘ F) (p.val,x))
    rw [hd]
    exact Ξ.injective.comp hImm.2
  · have hbase : Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ ∈ 𝓝 p.val :=
      (isOpen_Ioo.prod isOpen_ball).mem_nhds p.property
    filter_upwards [(continuous_fst.tendsto (p.val,x)) hbase] with z hz
    let c : SimonAnnularCenter n τ := ⟨z.1,hz⟩
    have h := P.ambientParametrization_mem_regular (c, A.param i z.2)
    exact h.choose
  · exact hreg

/-- The complete parametric image is relatively open in the support, using
the smooth immersion in each angular chart. -/
theorem isOpen_preimage_range_ambientParametrization_of_immersion (hk : k = l+1)
    (hImm : ∀ i : Fin A.count, ∀ p : SimonAnnularCenter n τ, ∀ x ∈ (A.param i).source,
      let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
      ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x))) :
    IsOpen ((Subtype.val : (weight M).support → Vec (d+n)) ⁻¹' range P.ambientParametrization) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  obtain ⟨⟨p,θ⟩,he⟩ := hz
  obtain ⟨i,hi⟩ := A.covers θ
  let x := (A.param i).symm θ
  have hx : x ∈ (A.param i).source := (A.param i).map_target hi
  have hθ : A.param i x = θ := (A.param i).right_inv hi
  have htarget : P.ambientLinkChart i (p.val,x) = z.val := by
    change (splitCoords d n).symm (simonSlicePoint v P.height P.gauge p.val (A.param i x)) = _
    rw [hθ]
    exact he
  have hmap := P.map_nhds_ambientLinkChart hk i p (hImm i p x hx)
  rw [htarget] at hmap
  change range P.ambientParametrization ∈ map Subtype.val (𝓝 z)
  rw [map_nhds_subtype_val, ← hmap]
  have hbase : Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ ∈ 𝓝 p.val :=
    (isOpen_Ioo.prod isOpen_ball).mem_nhds p.property
  change ∀ᶠ w in 𝓝 (p.val,x), P.ambientLinkChart i w ∈ range P.ambientParametrization
  filter_upwards [(continuous_fst.tendsto (p.val,x)) hbase] with w hw
  exact ⟨(⟨w.1,hw⟩, A.param i w.2),rfl⟩

/-- The reconstructed parametrization as a map to the support. -/
noncomputable def supportParametrization : SimonAnnularCenter n τ × Γ → (weight M).support :=
  (weight M).support.codRestrict P.ambientParametrization
    (fun z => (P.ambientParametrization_mem_regular z).choose)

/-- A smooth embedded physical slice is an open embedding into the underlying
support, in the original Euclidean coordinates. -/
theorem isOpenEmbedding_supportParametrization_of_immersion (hk : k = l+1)
    (hemb : Topology.IsEmbedding P.parametrization)
    (hImm : ∀ i : Fin A.count, ∀ p : SimonAnnularCenter n τ, ∀ x ∈ (A.param i).source,
      let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
      ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x))) :
    Topology.IsOpenEmbedding P.supportParametrization := by
  constructor
  · apply Topology.IsEmbedding.subtypeVal.of_comp_iff.mp
    exact (splitCoords d n).symm.toHomeomorph.isEmbedding.comp hemb
  · change IsOpen (range ((weight M).support.codRestrict _ _))
    rw [range_codRestrict]
    exact P.isOpen_preimage_range_ambientParametrization_of_immersion hk hImm

end SimonPhysicalSlice

end Schauder.Analyticity
