import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedAllOrders
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonMatching
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeAngularSection

/-! # Normalized physical charts at the two moving moment zeros -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- A physical angular representative over one radius and axial point, with
the zeroth and first order margins for its moment map. -/
def IsPhysicalGaugeComparisonField (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (R η : ℝ)
    (e : Point n) (f : Vec d × ↥(linkDegreeOneSubspace A k) → C(Γ,Vec d)) : Prop :=
  let X := Vec d × ↥(linkDegreeOneSubspace A k)
  let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
  let model (r : ℝ) := unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) r) htr
    ((by norm_num : 0 < (3/4:ℝ)).trans_le (le_max_left _ _))
  (∀ t ∈ ball (0:X) (2*R), ∀ θ : Γ,
    let x : UnitAnnulusPhysicalBase Γ n := (e.1,θ,e.2)
    (∃ z ∈ ball (unitAnnulusPhysicalModel x) η, UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
    (∀ z ∈ ball (unitAnnulusPhysicalModel x) η, UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z → f t θ=z.2.2)) ∧
  ‖(model e.1).symm (J (f 0))‖ ≤ R/16 ∧ ∀ t ∈ closedBall (0:X) R,
    ‖(model e.1).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => J (f x)) t) -
      ContinuousLinearMap.id ℝ X‖ ≤ 1/16

/-- The lower moment solve applied to one given horizontal height. Values
are identified on the larger open ball and the two quantitative margins
are measured on the smaller closed ball. -/
def HasPhysicalGaugeComparisonData (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (u : UnitAnnulusPhysicalBase Γ n → Vec d) (R η : ℝ) : Prop :=
  ∀ e ∈ unitAnnulusNormalizedBase n, ∃ f,
    IsPhysicalGaugeComparisonField A hsphere k hl hcone Θ T u R η e f

/-- Smooth physical normalizations of two given heights, with all-order
estimates on the differences and ordinary gauge derivatives. -/
def IsNormalizedAngularSlicePair (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ) (Cg Ch : ℕ → ℝ) (R : ℝ)
    (g₀ g₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (v₀ v₁ : Point n → C(Γ,Vec d)) : Prop :=
  let S := unitAnnulusNormalizedBase n
  ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
  ContDiffOn ℝ ∞ v₀ S ∧ ContDiffOn ℝ ∞ v₁ S ∧
  (∀ e ∈ S, g₀ e ∈ ball 0 R ∧ g₁ e ∈ ball 0 R ∧
    ∃ q₀ q₁ : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
    (q₀.center,q₀.label)=g₀ e ∧ (q₁.center,q₁.label)=g₁ e ∧ q₀.normal=v₀ e ∧ q₁.normal=v₁ e ∧
    q₀.IsNormalized A hsphere k Θ T h₀ e.1 e.2 ∧ q₁.IsNormalized A hsphere k Θ T h₁ e.1 e.2) ∧
  ∀ (m : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 →
    HorizontalHolderBound S (g₁-g₀) m γ (Cg m*a) ∧ HorizontalHolderBound S (v₁-v₀) m γ (Ch m*a) ∧
    ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ m+1 →
      ‖iteratedFDeriv ℝ j g₀ e‖ ≤ Cg m ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ Cg m

/-- The two trial gauges and their reconstructed angular sections are smooth
on the physical annulus and realize every Hölder order there. -/
def HasNormalizedAngularSlicePair (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ) (Cg Ch : ℕ → ℝ) (R : ℝ) : Prop :=
  ∃ g₀ g₁ v₀ v₁, IsNormalizedAngularSlicePair A hsphere k Θ T h₀ h₁ a Cg Ch R g₀ g₁ v₀ v₁

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 3000000 in
/-- The height-agnostic lower moment theorem identifies the unique physical
angular sections in the two-zero stability comparison. -/
theorem normalizedSlicePair_of_matchedFields (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d} {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0<R) (hRP : R≤P.threshold/2) (hη : η≤1/8)
    (u₀ u₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k) → C(Γ,Vec d))
    (hu₀ : ∀ e ∈ unitAnnulusNormalizedBase n,
      IsPhysicalGaugeComparisonField A hsphere k hl hcone Θ T h₀ R η e (u₀ e))
    (hu₁ : ∀ e ∈ unitAnnulusNormalizedBase n,
      IsPhysicalGaugeComparisonField A hsphere k hl hcone Θ T h₁ R η e (u₁ e)) :
    let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
    ∃ g₀ g₁, IsNormalizedAngularSlicePair A hsphere k Θ T h₀ h₁ a Cg Ch R
        g₀ g₁ (fun e => u₀ e (g₀ e)) (fun e => u₁ e (g₁ e)) ∧
      ∀ e ∈ unitAnnulusNormalizedBase n, J (u₀ e (g₀ e)) = 0 ∧
        ∀ z ∈ closedBall 0 R, J (u₀ e z) = 0 → z = g₀ e := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let X := Vec d × B
  let I := unitAnnulusGaugeBaseTrialIso B d n
  let S := unitAnnulusNormalizedBase n
  let U : Set (UnitAnnulusGaugeParameters B d n) := unitAnnulusGaugeInterior P.threshold
  let f₀ (p : Point n × X) := u₀ p.1 p.2
  let f₁ (p : Point n × X) := u₁ p.1 p.2
  have hf (e : Point n) (he : e ∈ S) (z : X) (hz : z ∈ ball 0 (2*R))
      (hi : I (e,z) ∈ U) (θ : Γ) :
      f₀ (e,z) θ = unitAnnulusRootNormalAt F.root 0 (I (e,z)) θ ∧
      f₁ (e,z) θ = unitAnnulusRootNormalAt F.root 1 (I (e,z)) θ :=
    F.eq_endpointNormals_of_matching hP _ hi θ _ _ η η
      ⟨(hu₀ e he).1 z hz θ,(hu₁ e he).1 z hz θ⟩
  obtain ⟨g₀,g₁,hg₀,hg₁,hr,hu,hbound⟩ :=
    exists_commonNormalizedGauges_of_physicalComparison A hsphere k hl hcone P F Cg Ch hComp
      f₀ f₁ hR (by linarith : R < 2*R) hRP hf
      (fun e he => ⟨(hu₀ e he).2.1,(hu₁ e he).2.1⟩)
      (fun e he z hz => ⟨(hu₀ e he).2.2 z hz,(hu₁ e he).2.2 z hz⟩)
  have hsub : ball (0:X) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith only [hR])
  have hSmooth (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) (g : Point n → X)
      (hg : ContDiffOn ℝ ∞ g S) (hgBall : MapsTo g S (ball 0 R))
      (f : Point n × X → C(Γ,Vec d))
      (heval : ∀ e ∈ S, I (e,g e) ∈ U → ∀ θ,
        f (e,g e) θ = unitAnnulusRootNormalAt F.root t (I (e,g e)) θ) :
      ContDiffOn ℝ ∞ (fun e => f (e,g e)) S := by
    have hGraph : MapsTo (fun e => I (e,g e)) S U := by
      intro e he
      change (e,g e) ∈ unitAnnulusGaugeBaseTrialIso B d n ⁻¹' unitAnnulusGaugeInterior P.threshold
      rw [unitAnnulusGaugeBaseTrialIso_preimage_interior]
      exact ⟨⟨⟨lt_trans (by norm_num) he.1.1,lt_trans he.1.2 (by norm_num)⟩,
        ball_subset_ball (by norm_num) he.2⟩,
        ball_subset_ball (hRP.trans (half_le_self P.threshold_pos.le)) (hgBall he)⟩
    have hU : IsOpen U := isOpen_unitAnnulusGaugeInterior P.threshold
    obtain ⟨v,hv,hvEval,_⟩ := exists_contDiffOn_continuousMap_of_pointwise_jets hU
      (unitAnnulusRootNormalAt F.root t) (F.smooth t ht) (F.continuousJets t ht)
    have hgI : ContDiffOn ℝ ∞ (fun e => I (e,g e)) S :=
      I.toContinuousLinearEquiv.toContinuousLinearMap.contDiff.fun_comp_contDiffOn
        (contDiffOn_id.prodMk hg)
    exact (hv.comp hgI hGraph).congr fun e he =>
      ContinuousMap.ext fun θ => (heval e he (hGraph he) θ).trans (hvEval _ (hGraph he) θ).symm
  have hv₀ := hSmooth 0 (by constructor <;> norm_num) g₀ hg₀ (fun e he => (hr e he).1)
    f₀ (fun e he hi θ => (hf e he _ (hsub (hr e he).1) hi θ).1)
  have hv₁ := hSmooth 1 (by constructor <;> norm_num) g₁ hg₁ (fun e he => (hr e he).2.2.1)
    f₁ (fun e he hi θ => (hf e he _ (hsub (hr e he).2.2.1) hi θ).2)
  refine ⟨g₀,g₁,⟨hg₀,hg₁,hv₀,hv₁,?_,hbound⟩,
    fun e he => ⟨(hr e he).2.1, fun z hz => (hu e he z hz).1⟩⟩
  intro e he
  have hηe : η ≤ e.1 := hη.trans ((by norm_num : (1/8:ℝ) ≤ 3/4).trans he.1.1.le)
  have hm₀ := (hu₀ e he).1 _ (hsub (hr e he).1)
  have hm₁ := (hu₁ e he).1 _ (hsub (hr e he).2.2.1)
  obtain ⟨q₀,hc₀,hb₀,hn₀,hq₀,_⟩ := exists_normalizedPhysicalAngularSlice_of_matchedGauge A hsphere k
    Θ T h₀ e (g₀ e).1 (g₀ e).2 (f₀ (e,g₀ e)) η hηe (fun θ => (hm₀ θ).1) (fun θ => (hm₀ θ).2)
    (hr e he).2.1
  obtain ⟨q₁,hc₁,hb₁,hn₁,hq₁,_⟩ := exists_normalizedPhysicalAngularSlice_of_matchedGauge A hsphere k
    Θ T h₁ e (g₁ e).1 (g₁ e).2 (f₁ (e,g₁ e)) η hηe (fun θ => (hm₁ θ).1) (fun θ => (hm₁ θ).2)
    (hr e he).2.2.2
  exact ⟨(hr e he).1,(hr e he).2.2.1,q₀,q₁,Prod.ext hc₀ hb₀,Prod.ext hc₁ hb₁,hn₀,hn₁,hq₀,hq₁⟩

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 3000000 in
/-- The height-agnostic lower moment theorem identifies the unique physical
angular sections in the two-zero stability comparison. -/
theorem normalizedSlicePair_of_gaugeData (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d} {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0<R) (hRP : R≤P.threshold/2) (hη : η≤1/8)
    (h₀data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₀ R η)
    (h₁data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₁ R η) :
    HasNormalizedAngularSlicePair A hsphere k Θ T h₀ h₁ a Cg Ch R := by
  classical
  choose! u₀ hu₀ using h₀data
  choose! u₁ hu₁ using h₁data
  obtain ⟨g₀,g₁,hpair,_⟩ := normalizedSlicePair_of_matchedFields A hsphere k hl hcone P F
    Cg Ch hComp hP hR hRP hη u₀ u₁ hu₀ hu₁
  exact ⟨g₀,g₁,_,_,hpair⟩

end

end Schauder.Analyticity
