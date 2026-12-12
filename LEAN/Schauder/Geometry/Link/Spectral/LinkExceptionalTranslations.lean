import Schauder.ExceptionalEstimate
import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization
import Schauder.Geometry.Link.Jets.LinkJetInnerProduct

/-! Representation of the translation space by smooth normal fields. -/

namespace Schauder

open MeasureTheory
open scoped ContDiff InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The normal part along the link of a constant ambient vector. -/
noncomputable def linkTranslationSection (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) : SmoothNormalSection A :=
  ⟨fun θ => (sphericalNormalFiber Γ θ).orthogonalProjectionOnto c, by
    intro i m p hp
    change ContDiffWithinAt ℝ m
      (fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection c)
      (A.param i).source p
    exact ((A.contDiffAt_sphericalNormalProjection hsphere hp m).clm_apply
      contDiffAt_const).contDiffWithinAt⟩

/-- The order-zero jets of translation fields form the image of a linear map
from the ambient Euclidean space. -/
noncomputable def linkTranslationJetLinear (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) : Vec d →ₗ[ℝ] LinkJetL2 A 0 where
  toFun c := (smoothLinkSobolev A hsphere 0 (linkTranslationSection A hsphere c)).val
  map_add' c e := by
    have hcomb := smoothLinkSobolev_linear_combination A hsphere 0
      (linkTranslationSection A hsphere c) (linkTranslationSection A hsphere e)
      (linkTranslationSection A hsphere (c + e)) 1 1 (by
        intro θ
        simp only [one_smul]
        exact map_add ((sphericalNormalFiber Γ θ).orthogonalProjectionOnto) c e)
    simpa only [one_smul, Submodule.coe_add] using congrArg Subtype.val hcomb
  map_smul' a c := by
    have hcomb := smoothLinkSobolev_linear_combination A hsphere 0
      (linkTranslationSection A hsphere c) (linkTranslationSection A hsphere c)
      (linkTranslationSection A hsphere (a • c)) a 0 (by
        intro θ
        simp only [zero_smul, add_zero]
        exact map_smul ((sphericalNormalFiber Γ θ).orthogonalProjectionOnto) a c)
    simpa only [zero_smul, add_zero, Submodule.coe_smul, RingHom.id_apply] using
      congrArg Subtype.val hcomb

private theorem ae_linkTranslationJetLinear (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) (t : LinkJetIndex A 0) :
    ∀ᵐ p ∂(volume : Measure (Vec l)),
      (linkTranslationJetLinear A hsphere c t) p =
        weightedJetComponent A (linkTranslationSection A hsphere c) t p :=
  ae_smoothLinkSobolev A hsphere (linkTranslationSection A hsphere c) t

private theorem weightedJetComponent_linkTranslation_zero (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Vec d) (t : LinkJetIndex A 0) :
    weightedJetComponent A (linkTranslationSection A hsphere c) t =
      (A.integrationCell t.2.1).indicator (fun x =>
        let chart := A.param t.2.1
        let normal := (sphericalNormalFiber Γ (chart x)).orthogonalProjectionOnto c
        Real.sqrt (Real.sqrt (linkChartMetric chart x).det) • normal.val) := by
  obtain ⟨j, i, a⟩ := t
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [weightedJetComponent, linkFrameJet, linkChartJet, linkTranslationSection]

theorem linkTranslationJets_eq_range (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    linkTranslationJets A = (LinearMap.range (linkTranslationJetLinear A hsphere) :
      Set (LinkJetL2 A 0)) := by
  ext v
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    ext t
    filter_upwards [ae_linkTranslationJetLinear A hsphere c t, hc t]
      with p hp hv
    exact hp.trans ((congrFun (weightedJetComponent_linkTranslation_zero A hsphere c t) p).trans
      hv.symm)
  · rintro ⟨c, rfl⟩
    exact ⟨c, fun t => by
      rw [← weightedJetComponent_linkTranslation_zero A hsphere c t]
      exact ae_linkTranslationJetLinear A hsphere c t⟩

/-- Orthogonality to translations for smooth sections is an intrinsic
volume-integral condition. -/
theorem linkTranslationJets_orthogonal_iff (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) {v : LinkJetL2 A 0}
    (hrep : ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    (∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0) ↔
      ∀ c : Vec d, (∫ θ : Γ, ⟪(u.val θ).val,
        ((sphericalNormalFiber Γ θ).orthogonalProjectionOnto c).val⟫_ℝ
        ∂A.riemannianVolume) = 0 := by
  rw [linkTranslationJets_eq_range A hsphere]
  have hpair (c : Vec d) : ⟪v, linkTranslationJetLinear A hsphere c⟫_ℝ =
      ∫ θ : Γ, ⟪(u.val θ).val,
        ((sphericalNormalFiber Γ θ).orthogonalProjectionOnto c).val⟫_ℝ
        ∂A.riemannianVolume :=
    inner_smoothLinkJet_zero A u (linkTranslationSection A hsphere c) v
      (linkTranslationJetLinear A hsphere c) hrep (ae_linkTranslationJetLinear A hsphere c)
  exact ⟨fun h c => (hpair c).symm.trans (h _ ⟨c, rfl⟩),
    fun h _ ⟨c, hc⟩ => hc ▸ (hpair c).trans (h c)⟩


/-- Recharting the same smooth field preserves orthogonality to translations. -/
theorem LinkAtlas.linkTranslationJets_orthogonal_iff_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) :
    (∀ w ∈ linkTranslationJets A, ⟪(smoothLinkSobolev A hsphere 0 u).val, w⟫_ℝ = 0) ↔
      (∀ w ∈ linkTranslationJets B,
        ⟪(smoothLinkSobolev B hsphere 0 (A.rechartSmoothNormalSection B u)).val, w⟫_ℝ = 0) := by
  rw [linkTranslationJets_orthogonal_iff A hsphere u (ae_smoothLinkSobolev A hsphere u),
    linkTranslationJets_orthogonal_iff B hsphere (A.rechartSmoothNormalSection B u)
      (ae_smoothLinkSobolev B hsphere (A.rechartSmoothNormalSection B u)),
    A.rechartSmoothNormalSection_val, A.riemannianVolume_eq_for_other_atlas B]

end Schauder
