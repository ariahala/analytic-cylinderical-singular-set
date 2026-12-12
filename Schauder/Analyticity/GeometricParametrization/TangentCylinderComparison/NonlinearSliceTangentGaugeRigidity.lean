import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedPair
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentRootTransport
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentTrialMargin

/-! # Tangent-cylinder rigidity of the solved normalized gauge -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- The common comparison pair, with its tangent endpoint determined everywhere
by the single normalized physical slice at unit radius and zero axial point. -/
def IsNormalizedTangentAngularSlicePair
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ) (Cg Ch : ℕ → ℝ) (R η : ℝ)
    (g₀ g₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (v₀ v₁ : Point n → C(Γ, Vec d)) : Prop :=
  IsNormalizedAngularSlicePair A hsphere k Θ T (tangentHorizontalHeight L Q)
      h₁ a Cg Ch R g₀ g₁ v₀ v₁ ∧
    (∀ e ∈ unitAnnulusNormalizedBase n,
      (g₀ e).1 = L e.2 + e.1 • (g₀ (1,0)).1 ∧
      (g₀ e).2 = (g₀ (1,0)).2 ∧ v₀ e = e.1 • v₀ (1,0)) ∧
    ∃ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
      (q.center,q.label) = g₀ (1,0) ∧ q.normal = v₀ (1,0) ∧
      q.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) 1 (0 : Vec n) ∧
      (∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
        ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η) ∧
      ∀ q' : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        (q'.center,q'.label) ∈ ball 0 R →
        q'.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L Q) 1 (0 : Vec n) →
        (∀ θ, (q'.horizontalRadius θ,q'.horizontalAngle θ,q'.normal θ) ∈
          ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η) →
        (q'.center,q'.label) = g₀ (1,0) ∧ q'.normal = v₀ (1,0) ∧
        ∀ e ∈ unitAnnulusNormalizedBase n, ∀ θ : Γ,
          let z := q'.similarity (L e.2) e.1
          let root : UnitAnnulusPhysicalRoot Γ := (z.horizontalRadius θ,z.horizontalAngle θ,z.normal θ)
          root ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η ∧
          ∀ w ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) η,
            UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) z.center z.label (e.1,θ,e.2) w →
              w = root

/-- Existence of a solved normalized pair with a single rigid tangent slice. -/
def HasNormalizedTangentAngularSlicePair
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d)
    (T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d)
    (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) (a : ℝ) (Cg Ch : ℕ → ℝ) (R η : ℝ) : Prop :=
  ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k Θ T L Q h₁ a Cg Ch R η g₀ g₁ v₀ v₁

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 90000 in
set_option maxHeartbeats 3000000 in
/-- At the tangent endpoint, transporting the unit physical root gives a
moment zero inside the same closed trial ball as the moving solved gauge.
Uniqueness identifies their centers and labels, and physical root uniqueness
identifies the continuous angular normal fields. -/
theorem normalizedTangentSlicePair_with_annularFields_of_gaugeData
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    {h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L Q) h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) (tangentHorizontalHeight L Q) P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0 < R) (hRP : R ≤ P.threshold/2) (hη : η ≤ 1/8)
    (h₀data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T (tangentHorizontalHeight L Q) R η)
    (h₁data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₁ R η)
    (hηP : η ≤ P.tolerance/2) (hL : ‖L‖ ≤ R/2) :
    ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k Θ T L Q h₁ a Cg Ch R η g₀ g₁ v₀ v₁ ∧
      (∀ e ∈ unitAnnulusNormalizedBase n, ∀ θ : Γ,
        v₀ e θ = (F.root 0 (g₀ e).1 (g₀ e).2 (e.1,θ,e.2)).2.2 ∧
        v₁ e θ = (F.root 1 (g₁ e).1 (g₁ e).2 (e.1,θ,e.2)).2.2) ∧
      ∃ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
        q.IsNormalized A hsphere k Θ T h₁ 1 (0 : Vec n) ∧
        ∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
          ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let X := Vec d × B
  let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  let b : Point n := (1,0)
  have hb : b ∈ unitAnnulusNormalizedBase n :=
    ⟨⟨by norm_num [b],by norm_num [b]⟩,mem_ball_self (by norm_num)⟩
  choose! u₀ hu₀ using h₀data
  choose! u₁ hu₁ using h₁data
  obtain ⟨g₀,g₁,hpair,huniq⟩ := normalizedSlicePair_of_matchedFields A hsphere k hl hcone P F
    Cg Ch hComp hP hR hRP hη u₀ u₁ hu₀ hu₁
  let t : X := g₀ b
  have ht : t ∈ ball (0 : X) R := (hpair.2.2.2.2.1 b hb).1
  have hsub : ball (0 : X) R ⊆ ball 0 (2*R) := ball_subset_ball (by linarith only [hR])
  have hbase := (hu₀ b hb).1 t (hsub ht)
  have hzero : J (u₀ b t) = 0 := (huniq b hb).1
  have htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
  let model := unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) b.1) htr
    ((by norm_num : 0 < (3/4:ℝ)).trans_le (le_max_left _ _))
  have hmargin : ‖t‖ ≤ R/8 := norm_gaugeZero_le_trialMargin
    (fun z => J (u₀ b z)) model ht hzero (hu₀ b hb).2.1
    (fun z hz => (hu₀ b hb).2.2 z (ball_subset_closedBall hz))
  have hthreshold (p : X) (hp : p ∈ ball (0 : X) R) : ‖p‖ < P.threshold :=
    (mem_ball_zero_iff.mp hp).trans_le (hRP.trans (half_le_self P.threshold_pos.le))
  have hmatch (e : Point n) (he : e ∈ unitAnnulusNormalizedBase n) (p : X) (hp : p ∈ ball (0 : X) R) (θ : Γ) :
      u₀ e p θ = (F.root 0 p.1 p.2 (e.1,θ,e.2)).2.2 ∧
      u₁ e p θ = (F.root 1 p.1 p.2 (e.1,θ,e.2)).2.2 := by
    let x : UnitAnnulusGaugeParameters B d n := (p.1,p.2,e)
    have hx : x ∈ unitAnnulusGaugeInterior P.threshold :=
      ⟨mem_ball_zero_iff.mpr ((norm_fst_le p).trans_lt (hthreshold p hp)),
       mem_ball_zero_iff.mpr ((norm_snd_le p).trans_lt (hthreshold p hp)),
       ⟨lt_trans (by norm_num) he.1.1, lt_trans he.1.2 (by norm_num)⟩,
       ball_subset_ball (by norm_num : (1/2 : ℝ) ≤ 1) he.2⟩
    exact F.eq_endpointNormals_of_matching hP x hx θ _ _ η η
      ⟨(hu₀ e he).1 p (hsub hp) θ, (hu₁ e he).1 p (hsub hp) θ⟩
  obtain ⟨_, ht₁, _, q₁, _, _, _, hn₁, _, hq₁⟩ := hpair.2.2.2.2.1 b hb
  have hzero₁ : J (u₁ b (g₁ b)) = 0 := (congrArg J hn₁).symm.trans hq₁.2
  have hu₁match := (hu₁ b hb).1 (g₁ b) (hsub ht₁)
  obtain ⟨qW,hcW,hlW,hnW,hqW,hnearW⟩ := exists_normalizedPhysicalAngularSlice_of_matchedGauge
    A hsphere k Θ T h₁ b (g₁ b).1 (g₁ b).2 (u₁ b (g₁ b)) η
    (hη.trans (by norm_num [b])) (fun θ => (hu₁match θ).1) (fun θ => (hu₁match θ).2) hzero₁
  refine ⟨g₀,g₁,_,_,⟨hpair,?_,?_⟩,fun e he θ =>
    ⟨(hmatch e he _ (hpair.2.2.2.2.1 e he).1 θ).1,
     (hmatch e he _ (hpair.2.2.2.2.1 e he).2.1 θ).2⟩,
    qW,Prod.ext hcW hlW,hnW,hqW,hnearW⟩
  · intro e he
    let w : X := (L e.2 + e.1 • t.1,t.2)
    have hw : w ∈ ball (0 : X) R := tangentCylinderTrial_mem_ball L hR hL he hmargin
    have hwP := hthreshold w hw
    have hnormal : u₀ e w = e.1 • u₀ b t := tangentGaugeNormal_similarity_of_matching
      P L Q (fun j => (hP j).1) e he t η hηP ((norm_fst_le w).trans_lt hwP)
      ((norm_snd_le w).trans_lt hwP) _ _ hbase ((hu₀ e he).1 w (hsub hw))
    have hwzero : J (u₀ e w) = 0 := by rw [hnormal,map_smul,hzero,smul_zero]
    have heq : w = g₀ e := (huniq e he).2 w (ball_subset_closedBall hw) hwzero
    change (g₀ e).1 = w.1 ∧ (g₀ e).2 = w.2 ∧ u₀ e (g₀ e) = e.1 • u₀ b t
    rw [← heq]
    exact ⟨rfl,rfl,hnormal⟩
  · obtain ⟨q,hc,hl,hn,hq,hnear⟩ := exists_normalizedPhysicalAngularSlice_of_matchedGauge
      A hsphere k Θ T (tangentHorizontalHeight L Q) b t.1 t.2 (u₀ b t) η
      (hη.trans (by norm_num [b])) (fun θ => (hbase θ).1) (fun θ => (hbase θ).2) hzero
    refine ⟨q,Prod.ext hc hl,hn,hq,hnear,?_⟩
    intro q' htrial hnormalized hlocal
    let w : X := (q'.center,q'.label)
    have hnormal : u₀ b w = q'.normal := ContinuousMap.ext fun θ =>
      ((hu₀ b hb).1 w (hsub htrial) θ).2 _ (hlocal θ) (hnormalized.1 θ).2
    have hwzero : J (u₀ b w) = 0 := hnormal ▸ hnormalized.2
    have heq : w = t := (huniq b hb).2 w (ball_subset_closedBall htrial) hwzero
    refine ⟨heq,hnormal.symm.trans (congrArg (u₀ b) heq),?_⟩
    intro e he θ
    let p : X := (L e.2 + e.1 • w.1,w.2)
    have hp : p ∈ ball (0 : X) R := tangentCylinderTrial_mem_ball L hR hL he (heq ▸ hmargin)
    have hpP := hthreshold p hp
    let x : UnitAnnulusPhysicalBase Γ n := (e.1,θ,e.2)
    let z : UnitAnnulusPhysicalRoot Γ := (q'.horizontalRadius θ,q'.horizontalAngle θ,q'.normal θ)
    have hroot (v : UnitAnnulusPhysicalRoot Γ) (hv : v ∈ ball (unitAnnulusPhysicalModel x) η)
        (hroot : UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) p.1 p.2 x v) :
        v = unitAnnulusSimilarityRoot e.1 z :=
      tangentGaugeRoot_eq_similarity P L Q (fun j => (hP j).1) e he w η hηP
        ((norm_fst_le p).trans_lt hpP) ((norm_snd_le p).trans_lt hpP) θ z v
        (hlocal θ) (hnormalized.1 θ).2
        (ball_subset_ball (hηP.trans (half_le_self P.tolerance_pos.le)) hv) hroot
    obtain ⟨v,hv,hvRoot⟩ := ((hu₀ e he).1 p (hsub hp) θ).1
    have hnearMoved : unitAnnulusSimilarityRoot e.1 z ∈ ball (unitAnnulusPhysicalModel x) η :=
      (hroot v hv hvRoot) ▸ hv
    exact ⟨hnearMoved,hroot⟩

/-- The central physical root identities for the same normalized angular pair. -/
theorem normalizedTangentSlicePair_with_unitFields_of_gaugeData
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    {h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L Q) h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) (tangentHorizontalHeight L Q) P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0 < R) (hRP : R ≤ P.threshold/2) (hη : η ≤ 1/8)
    (h₀data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T (tangentHorizontalHeight L Q) R η)
    (h₁data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₁ R η)
    (hηP : η ≤ P.tolerance/2) (hL : ‖L‖ ≤ R/2) :
    ∃ g₀ g₁ v₀ v₁, IsNormalizedTangentAngularSlicePair A hsphere k Θ T L Q h₁ a Cg Ch R η g₀ g₁ v₀ v₁ ∧
      (∀ θ : Γ, v₀ (1,0) θ = (F.root 0 (g₀ (1,0)).1 (g₀ (1,0)).2 (1,θ,0)).2.2 ∧
        v₁ (1,0) θ = (F.root 1 (g₁ (1,0)).1 (g₁ (1,0)).2 (1,θ,0)).2.2) ∧
      ∃ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        (q.center,q.label) = g₁ (1,0) ∧ q.normal = v₁ (1,0) ∧
        q.IsNormalized A hsphere k Θ T h₁ 1 (0 : Vec n) ∧
        ∀ θ, (q.horizontalRadius θ,q.horizontalAngle θ,q.normal θ) ∈
          ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η := by
  obtain ⟨g₀,g₁,v₀,v₁,hpair,hroot,hq⟩ := normalizedTangentSlicePair_with_annularFields_of_gaugeData
    A hsphere k hl hcone P L Q F Cg Ch hComp hP hR hRP hη h₀data h₁data hηP hL
  exact ⟨g₀,g₁,v₀,v₁,hpair,hroot (1,0) ⟨⟨by norm_num,by norm_num⟩,mem_ball_self (by norm_num)⟩,hq⟩

/-- The solved normalized comparison has a rigid tangent endpoint. -/
theorem normalizedTangentSlicePair_of_gaugeData
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k : ℕ) (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    {h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P (tangentHorizontalHeight L Q) h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m))
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) (tangentHorizontalHeight L Q) P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ P.threshold)
    (hR : 0 < R) (hRP : R ≤ P.threshold/2) (hη : η ≤ 1/8)
    (h₀data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T (tangentHorizontalHeight L Q) R η)
    (h₁data : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T h₁ R η)
    (hηP : η ≤ P.tolerance/2) (hL : ‖L‖ ≤ R/2) :
    HasNormalizedTangentAngularSlicePair A hsphere k Θ T L Q h₁ a Cg Ch R η := by
  obtain ⟨g₀,g₁,v₀,v₁,hpair,_⟩ := normalizedTangentSlicePair_with_unitFields_of_gaugeData
    A hsphere k hl hcone P L Q F Cg Ch hComp hP hR hRP hη h₀data h₁data hηP hL
  exact ⟨g₀,g₁,v₀,v₁,hpair⟩

end

end Schauder.Analyticity
