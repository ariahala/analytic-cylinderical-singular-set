import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonJointAngularChartSmooth
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NormalizedSliceMixedSobolevEstimate
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields

/-! # The angular terms of the annular mixed estimate in Corollary 2.8 -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The normalized unit slice of the tilted tangent cylinder and its smooth angular section. -/
def IsFrozenSimonProfile [CompactSpace Γ] (chart : NormalizedLinkChart A k)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (Φ : Vec n → Vec d) (b : Vec n → chart.domain)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (R η : ℝ) (y : Vec n)
    (q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)) (χ : SmoothNormalSection A) : Prop :=
  q.IsNormalized A hsphere k (fun z => linkDirection (v z.1) z.2)
    (fun z => linkPolarNormalTransportAt (v z.1) z.2)
    (tangentHorizontalHeight (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val)) 1 (0 : Vec n) ∧
  (q.center,q.label) ∈ ball 0 R ∧
  (∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
    ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η) ∧
  (∀ ξ, (χ.val ξ).val = q.normal ξ) ∧
  ∀ q' : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
    (q'.center,q'.label) ∈ ball 0 R →
    q'.IsNormalized A hsphere k (fun z => linkDirection (v z.1) z.2)
      (fun z => linkPolarNormalTransportAt (v z.1) z.2)
      (tangentHorizontalHeight (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val)) 1 (0 : Vec n) →
    (∀ ξ, (q'.horizontalRadius ξ,q'.horizontalAngle ξ,q'.normal ξ) ∈
      ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η) →
    (q'.center,q'.label) = (q.center,q.label) ∧ q'.normal = q.normal

/-- The normalized surface slices, the weighted base estimates and the three angular Sobolev
estimates for this particular solved annulus with its chosen frozen profile. -/
def SolvedSimonAnnulus.HasSliceEstimates [CompactSpace Γ] {chart : NormalizedLinkChart A k}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
    {b : Vec n → chart.domain} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    {R η δ E : ℝ} {c : Point n} (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (qK : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)) (C : ℝ) (Cs : ℕ → ℝ) (error : ℝ) : Prop :=
  let Θ := fun z : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v z.1) z.2
  let T := fun z : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v z.1) z.2
  (∀ e ∈ unitAnnulusNormalizedBase n, u.gauge e ∈ ball 0 R ∧ ∃ q : PhysicalAngularSlice Γ _,
    (q.center,q.label) = u.gauge e ∧ q.normal = u.normal e ∧ q.IsNormalized A hsphere k Θ T u.horizontal e.1 e.2) ∧
  (∃ q : PhysicalAngularSlice Γ _, (q.center,q.label) = u.gauge (1,0) ∧ q.normal = u.normal (1,0) ∧
    q.IsNormalized A hsphere k Θ T u.horizontal 1 (0 : Vec n) ∧
    ∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
      ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η) ∧
  (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    WeightedNormalizedSliceBounds
      (fun e => (fderiv ℝ Φ c.2 e.2 + e.1 • qK.center,qK.label)) u.gauge
      (fun e => e.1 • qK.normal) u.normal α (C * error)) ∧
  ∀ s, PhysicalAnnularAngularSobolevBound A hsphere s (annularPhysicalHeightQuotient c.2 c.1 u.normal)
    qK.normal c.2 c.1 (Cs s * error)

set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Fixing the tangent profile once at a spine point, each Simon rescaling gives
one solved height on the base ball of radius `ρ/8`. Its divided residual, weighted
gradient and weighted Hessian satisfy the joint Hölder and supremum estimates in
`H^(s+2)`, `H^(s+1)` and `H^s`. Both the profile and the solved slice fields
are independent of the Sobolev order and the Hölder exponent. The weighted Euclidean
estimates use the same center, label and normal fields as the angular estimates. -/
theorem SimonData.exists_mixedAnnularSobolevEstimate_for_graph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (Cs : ℕ → ℝ), (∀ s, 0 ≤ Cs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ, 0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1/8 ∧ η ≤ δ/64 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ,
        ∃ (qK : PhysicalAngularSlice Γ B) (χ : SmoothNormalSection A),
          IsFrozenSimonProfile chart hsphere Φ b v R η y qK χ ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
          ∀ raw : SimonAnnularGraph chart M Φ b bound ε σ (ρ,y),
          ∃ u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ (ρ,y) (bound 2 (1/2) * ε * ρ ^ σ),
            u.horizontal = raw.horizontal ∧ (raw.CoversSolid → u.Localized) ∧
            u.HasSliceEstimates qK C Cs (ε * ρ ^ σ) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let S := unitAnnulusNormalizedBase n
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hunit : ((1,0) : Point n) ∈ unitAnnulusNormalizedBase n :=
    ⟨⟨by norm_num,by norm_num⟩,mem_ball_self (by norm_num)⟩
  obtain ⟨U,v,hU,h0,hv,hModel,D,Ca,hCa,R,η,δ,hR,hη,hδ,hδ₈,hηδ,Cg,Ch,hBounds,ε₀,hε₀,hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison_for_graph chart n hsphere hk hl hcone hint K hK bound
  obtain ⟨Cs,hCs,hSob⟩ := D.exists_physicalAngularSobolevBound (n := n) hsphere Ca hCa
  obtain ⟨C,hC,hWeighted⟩ := exists_weightedNormalizedSliceBounds (E := C(Γ, Vec d)) (B := B)
    n d (Cg 2) (Ch 2) (hBounds 2).1 (hBounds 2).2
  refine ⟨U,v,hU,h0,hv,hModel,Cs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hAgree,hW⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  refine ⟨hAgree,?_⟩
  intro y hy
  obtain ⟨raw₀⟩ := hs.nonempty_annularGraph (c := (τ/32,y)) hy (by positivity) (by linarith only [hτ])
  obtain ⟨_,_,gRef,_,vRef,_,⟨⟨_,_,_,_,hGeomRef,_⟩,_,qK,hgRef,hvRef,hqK,hnear,hUniqueRef⟩,hjets,_⟩ :=
    hW y hy (τ/32) (by positivity) (by linarith only [hτ]) raw₀
  have htrial : (qK.center,qK.label) ∈ ball 0 R := by
    rw [hgRef]
    exact (hGeomRef (1,0) hunit).1
  obtain ⟨χ,hχ⟩ := D.exists_realizedSmoothNormalSection qK.normal (fun ξ => (hqK.1 ξ).2.1)
    (fun j p hp => by rw [hvRef]; exact ((hjets.angularAt (1,0) hunit) j p hp).1)
  refine ⟨qK,χ,⟨hqK,htrial,hnear,fun ξ => congrFun hχ ξ,?_⟩,?_⟩
  · intro q' ht' hn' hp'
    obtain ⟨hg',hw',_⟩ := hUniqueRef q' ht' hn' hp'
    exact ⟨hg'.trans hgRef.symm,hw'.trans hvRef.symm⟩
  intro ρ hρ hρτ raw
  let h := raw.horizontal
  obtain ⟨hpatch,hlocal,g₀,g₁,w₀,w₁,⟨⟨hg₀,hg,hw₀,hw,hgeom,hJets⟩,hrigid,_,_,_,_,_,hUnique⟩,hjet,hsmall',hSolved,hnear₁⟩ :=
    hW y hy ρ hρ hρτ raw
  obtain ⟨hgK,hfrozen,_⟩ := hUnique qK htrial hqK hnear
  have hsol e (he : e ∈ unitAnnulusNormalizedBase n) :
      g₁ e ∈ ball 0 R ∧ ∃ q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k),
        (q.center,q.label) = g₁ e ∧ q.normal = w₁ e ∧ q.IsNormalized A hsphere k
          (fun z => linkDirection (v z.1) z.2) (fun z => linkPolarNormalTransportAt (v z.1) z.2)
          h e.1 e.2 := by
    obtain ⟨_,hg₁,_,q₁,_,hqg,_,hqw,_,hq₁⟩ := hgeom e he
    exact ⟨hg₁,q₁,hqg,hqw,hq₁⟩
  let L := fderiv ℝ Φ y
  let gK (e : Point n) := (L e.2 + e.1 • qK.center, qK.label)
  let wK (e : Point n) := e.1 • qK.normal
  have hG : EqOn g₀ gK S := by
    intro e he
    obtain ⟨ht,hb,_⟩ := hrigid e he
    exact Prod.ext (ht.trans (congrArg (fun t => L e.2 + e.1 • t) (congrArg Prod.fst hgK).symm))
      (hb.trans (congrArg Prod.snd hgK).symm)
  have hW : EqOn w₀ wK S := fun e he =>
    (hrigid e he).2.2.trans (congrArg (fun z => e.1 • z) hfrozen.symm)
  let u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ (ρ,y) _ :=
    ⟨h,g₁,w₁,hpatch,hsmall',hg,hw,hSolved,hjet.contDiffOn_normal_chart⟩
  refine ⟨u,rfl,hlocal,hsol,hnear₁,?_,?_⟩
  · intro α hα hα₁
    obtain ⟨hGJ,hWJ,_⟩ := hJets 2 α hα hα₁
    exact hWeighted hα hα₁ (mul_nonneg hε (Real.rpow_nonneg hρ.le _))
      (hg₀.congr hG.symm) hg (hw₀.congr hW.symm) hw
      (hGJ.congr_of_isOpen hS (fun e he => congrArg (g₁ e - ·) (hG he)))
      (hWJ.congr_of_isOpen hS (fun e he => congrArg (w₁ e - ·) (hW he)))
  apply hSob w₀ w₁ qK.normal (mul_nonneg hε (Real.rpow_nonneg hρ.le _)) hjet
    (fun _ he => hW he) hw _ (fun ξ => (hqK.1 ξ).2.1) y hρ
  intro e he ξ
  obtain ⟨_,q,_,hqw,hq⟩ := hsol e he
  rw [← hqw]
  exact (hq.1 ξ).2.1

set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- Fixing the tangent profile once at a spine point, each Simon rescaling gives
one solved height on the base ball of radius `ρ/8`. Its divided residual, weighted
gradient and weighted Hessian satisfy the joint Hölder and supremum estimates in
`H^(s+2)`, `H^(s+1)` and `H^s`. Both the profile and the solved slice fields
are independent of the Sobolev order and the Hölder exponent. The weighted Euclidean
estimates use the same center, label and normal fields as the angular estimates. -/
theorem SimonData.exists_mixedAnnularSobolevEstimate
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let S := unitAnnulusNormalizedBase n
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ (Cs : ℕ → ℝ), (∀ s, 0 ≤ Cs s) ∧ ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ η ≤ 1/8 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ,
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let Θ := fun z : B × Γ => linkDirection (v z.1) z.2
        let T := fun z : B × Γ => linkPolarNormalTransportAt (v z.1) z.2
        ∃ (qK : PhysicalAngularSlice Γ B) (χ : SmoothNormalSection A),
          qK.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L θ) 1 (0 : Vec n) ∧
          (qK.center,qK.label) ∈ ball 0 R ∧
          (∀ ξ, (qK.horizontalRadius ξ,qK.horizontalAngle ξ,qK.normal ξ) ∈
            ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η) ∧
          (∀ ξ, (χ.val ξ).val = qK.normal ξ) ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 → ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k+n) (weight M).support)
              ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
            ∃ (g : Point n → Vec d × B) (w : Point n → C(Γ, Vec d)),
              ContDiffOn ℝ ∞ g S ∧ ContDiffOn ℝ ∞ w S ∧
              (∀ e ∈ S, g e ∈ ball 0 R ∧ ∃ q : PhysicalAngularSlice Γ B,
                (q.center,q.label) = g e ∧ q.normal = w e ∧ q.IsNormalized A hsphere k Θ T h e.1 e.2) ∧
              (∃ q : PhysicalAngularSlice Γ B, (q.center,q.label) = g (1,0) ∧ q.normal = w (1,0) ∧
                q.IsNormalized A hsphere k Θ T h 1 (0 : Vec n) ∧
                ∀ ξ, (q.horizontalRadius ξ,q.horizontalAngle ξ,q.normal ξ) ∈
                  ball (unitAnnulusPhysicalModel (1,ξ,(0 : Vec n))) η) ∧
              (∀ α : ℝ, 0 ≤ α → α ≤ 1 →
                WeightedNormalizedSliceBounds (fun e => (L e.2 + e.1 • qK.center, qK.label)) g
                  (fun e => e.1 • qK.normal) w α (C * (ε * ρ ^ σ))) ∧
              ∀ s, PhysicalAnnularAngularSobolevBound A hsphere s (annularPhysicalHeightQuotient y ρ w)
                qK.normal y ρ (Cs s * (ε * ρ ^ σ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,_,Cs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_mixedAnnularSobolevEstimate_for_graph chart n hsphere hk hl hcone hint K hK bound
  refine ⟨U,v,hU,h0,hv,Cs,hCs,C,hC,R,η,hR,hη,by linarith only [hηδ,hδ₈,hδ],ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hag,hW⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  refine ⟨hag,?_⟩
  intro y hy
  obtain ⟨q,χ,hq,hpatch⟩ := hW y hy
  refine ⟨q,χ,hq.1,hq.2.1,hq.2.2.1,hq.2.2.2.1,?_⟩
  intro ρ hρ hρτ
  obtain ⟨raw⟩ := hs.nonempty_annularGraph (c := (ρ,y)) hy hρ hρτ
  obtain ⟨u,_,_,h⟩ := hpatch ρ hρ hρτ raw
  exact ⟨u.horizontal,u.patch,u.gauge,u.normal,u.gauge_smooth,u.normal_smooth,h⟩

end Schauder.Analyticity
