import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessFrozenHolder
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessGluedAnnularEstimates
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonPhysicalGaugeHolderBounds

/-! # The physical slice and the eight joint Hölder estimates of Corollary 2.8 -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The physical height, center, and link label together with their normalization and
comparison to the *same* frozen profile on each physical annulus. -/
structure SimonPhysicalSlice [CompactSpace Γ] (chart : NormalizedLinkChart A k)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d)
    (b : Vec n → chart.domain) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (bounds : ℕ → ℝ → ℝ) (σ τ ε R C : ℝ) (Cs : ℕ → ℝ)
    (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)) where
  height : Point n → C(Γ,Vec d)
  gauge : Point n → Vec d × ↥(linkDegreeOneSubspace A k)
  height_smooth : ContDiffOn ℝ ∞ height (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
  gauge_smooth : ContDiffOn ℝ ∞ gauge (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val)
  regular_image : ∀ c : SimonAnnularCenter n τ, ∀ p ∈ physicalAnnularBaseBall c.val, ∀ θ : Γ,
    simonSlicePoint v height gauge p θ ∈ splitCoords d n '' regularSet (k+n) (weight M).support
  realizes : RealizesPhysicalSimonSlices chart hsphere M Φ b v bounds σ τ ε R height gauge
  gauge_estimate : ∀ c : SimonAnnularCenter n τ, ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
    PhysicalAnnularGaugeBounds c.val gauge (Φ c.val.2) (fderiv ℝ Φ c.val.2)
      (q c.spine).center (q c.spine).label α ((C*ε)*c.val.1^σ)
  angular_estimate : ∀ c : SimonAnnularCenter n τ, ∀ s,
    PhysicalAnnularAngularSobolevBound A hsphere s (fun p => p.1⁻¹ • height p)
      (q c.spine).normal c.val.2 c.val.1 ((Cs s*ε)*c.val.1^σ)
  /-- Joint smoothness in the physical base and the link coordinate of the same height. -/
  height_chart_smooth : ∀ i : Fin A.count,
    ContDiffOn ℝ ∞ (fun z : Point n × Vec l => height z.1 (A.param i z.2))
      ((⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ (A.param i).source)

  /-- One root and trial uniqueness neighborhood works for all the annuli. Each
  identified horizontal graph covers the solid on its controlled parameters. -/
  local_solutions : ∃ η δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ c : SimonAnnularCenter n τ,
    ∃ u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val (bounds 2 (1/2)*ε*c.val.1^σ),
      u.Localized ∧ ‖spineRotationCLM (fderiv ℝ Φ c.val.2)-1‖ ≤ 1/32 ∧
      EqOn height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) ∧
      EqOn gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val)

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The annular equations for the chosen physical fields with specified model
radii for the small solution and its uniqueness neighborhood. -/
def SimonPhysicalSlice.HasSolvedChartsAt
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (η δ : ℝ) : Prop :=
  ∀ c : SimonAnnularCenter n τ,
    ∃ u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val (bounds 2 (1/2)*ε*c.val.1^σ),
      u.Localized ∧ ‖spineRotationCLM (fderiv ℝ Φ c.val.2)-1‖ ≤ 1/32 ∧
      EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) ∧
      EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val)

/-- The selected aligned graph, its controlled coverage and its exact
horizontalization are retained alongside the solution on each physical ball. -/
def SimonPhysicalSlice.HasSelectedAnnularChartsAt
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (η δ : ℝ) : Prop :=
  ∀ c : SimonAnnularCenter n τ,
    ∃ raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val, raw.CoversSolid ∧
      ∃ u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val (bounds 2 (1/2)*ε*c.val.1^σ),
        u.horizontal = raw.horizontal ∧ u.Localized ∧
        ‖spineRotationCLM (fderiv ℝ Φ c.val.2)-1‖ ≤ 1/32 ∧
        EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) ∧
        EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val)

theorem SimonPhysicalSlice.HasSelectedAnnularChartsAt.hasSolvedChartsAt
    {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q} {η δ : ℝ}
    (h : P.HasSelectedAnnularChartsAt η δ) : P.HasSolvedChartsAt η δ := by
  intro c
  obtain ⟨_,_,u,_,hLocal⟩ := h c
  exact ⟨u,hLocal⟩

noncomputable def SimonPhysicalSlice.dividedHeight
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (p : Point n) : C(Γ,Vec d) :=
  p.1⁻¹ • P.height p

theorem SimonPhysicalSlice.dividedHeight_smooth_on_ball
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (c : SimonAnnularCenter n τ) :
    ContDiffOn ℝ ∞ P.dividedHeight (physicalAnnularBaseBall c.val) :=
  ContDiffOn.div_radial_on_physicalAnnularBaseBall c.property.1.1
    (P.height_smooth.mono (subset_iUnion (fun i : SimonAnnularCenter n τ => physicalAnnularBaseBall i.val) c))

set_option cleanup.letToHave false in
/-- Joint base Hölder control for q, rDq, r²D²q, DA, rD²A, B, rDB, and r²D²B.
The high components are the actual smooth angular jets realized in Sobolev space. -/
theorem SimonPhysicalSlice.weightedJetBounds
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ) {H : ℝ} (hH : 0 ≤ H)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (H*ε)) :
    let B := ENNReal.ofReal ((18*(C+Cs s)+3*H)*ε)
    (∀ j ≤ 2, cylHolder α (τ/16) (physicalAngularSobolevJet A hsphere (s+2-j) j P.dividedHeight) ≤ B) ∧
    (∀ j ≤ 1, cylHolder α (τ/16) (fun p : Point n => p.1^j • iteratedFDeriv ℝ (j+1) (fun x => (P.gauge x).1) p) ≤ B) ∧
    ∀ j ≤ 2, cylHolder α (τ/16) (fun p : Point n => p.1^j • iteratedFDeriv ℝ j (fun x => (P.gauge x).2) p) ≤ B := by
  have ha : 18*(Cs s*ε)+3*(H*ε) ≤ (18*(C+Cs s)+3*H)*ε := by nlinarith only [mul_nonneg hC hε]
  have hg : 18*(C*ε)+3*(H*ε) ≤ (18*(C+Cs s)+3*H)*ε := by nlinarith only [mul_nonneg (hCs s) hε]
  have hgs (c : SimonAnnularCenter n τ) := P.gauge_smooth.mono
    (subset_iUnion (fun i : SimonAnnularCenter n τ => physicalAnnularBaseBall i.val) c)
  obtain ⟨hc,hb⟩ := cylHolder_physicalGaugeJets_le hτ hτ₁ hασ hσ₁ (mul_nonneg hC hε) (mul_nonneg hH hε)
    s hfrozen P.gauge hgs (fun c => P.gauge_estimate c α α.coe_nonneg (hασ.trans hσ₁))
  refine ⟨fun j hj => ?_,fun j hj => (hc j hj).trans (ENNReal.ofReal_le_ofReal hg),
    fun j hj => (hb j hj).trans (ENNReal.ofReal_le_ofReal hg)⟩
  apply (cylHolder_physicalAngularSobolevJet_le hτ hτ₁ hασ hσ₁ (mul_nonneg (hCs s) hε) (mul_nonneg hH hε)
    s j hj hfrozen hχ P.dividedHeight ?_ (fun c => P.angular_estimate c s)).trans (ENNReal.ofReal_le_ofReal ha)
  intro c p hp θ
  exact (ContinuousMap.evalCLM ℝ θ).contDiff.contDiffAt.comp p
    ((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hp))

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
/-- The localized annular coverage is sufficient for a single estimated slice
on the punctured cylinder. The raw graph of each solved annulus is retained.
The frozen estimates follow from Simon's parameter
control and hold for the profiles used by this same solution at every order. -/
theorem SimonData.exists_initialPhysicalSlice_with_selected_graphs_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ,
      0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ η ≤ δ/64 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q, P.HasSelectedAnnularChartsAt η δ := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_solvedAnnularSliceFamily_with_frozenHolder_and_model chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,2*C,by positivity,R,η,δ,hR,hη,hδ,
    hδ₈.trans (by norm_num),hηδ,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  obtain ⟨hag,q,χ,hq,hf,hF⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  choose raw hraw using hcover
  obtain ⟨F⟩ := hF raw
  obtain ⟨V,G,hV,hG,hreal,hpatch⟩ := F.exists_gluedSlice hraw
  have hloc (c : SimonAnnularCenter n τ) := And.intro (F.localized c (hraw c))
    (And.intro (F.rotation_small c) (And.intro ((hpatch c).1) ((hpatch c).2.1)))
  refine ⟨hag,q,χ,hq,hf,⟨V,G,hV,hG,?_,hreal,?_,?_,?_,?_⟩,fun c => ⟨raw c,hraw c,F.solved c,F.horizontal_eq c,hloc c⟩⟩
  · intro c p hp θ
    unfold simonSlicePoint
    rw [(hpatch c).1 hp,(hpatch c).2.1 hp]
    exact (F.solved c).slicePoint_mem_regular c.property.1.1 (hδ₈.trans (by norm_num)) hηδ (F.rotation_small c) hp θ
  · intro c α hα hα'
    simpa only [mul_assoc] using (hpatch c).2.2.1 α hα hα'
  · intro c s
    simpa only [mul_assoc] using (hpatch c).2.2.2 s
  · intro i
    exact contDiffOn_glued_physicalHeight_chart (fun c : SimonAnnularCenter n τ => c.val)
      (fun c => c.property.1.1) (fun c => (F.solved c).normal) V
      (fun c => (hpatch c).1) i (fun c => (F.solved c).normal_chart_smooth i)

  · exact ⟨η,δ,hδ,hδ₈.trans (by norm_num),fun c => ⟨F.solved c,hloc c⟩⟩

omit [CompactSpace Γ] in
/-- The solved physical slice on the covered annuli, with its common chart radii. -/
theorem SimonData.exists_initialPhysicalSlice_with_chart_radii_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ, 0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q, P.HasSolvedChartsAt η δ := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,_,ε₀,hε₀,hData⟩ :=
    SimonData.exists_initialPhysicalSlice_with_selected_graphs_of_coveredAnnuli
      chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  obtain ⟨hAgree,q,χ,hq,hf,P,hSelected⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  exact ⟨hAgree,q,χ,hq,hf,P,hSelected.hasSolvedChartsAt⟩

omit [CompactSpace Γ] in
/-- The model, frozen profiles and physical slice from the common chart construction. -/
theorem SimonData.exists_initialPhysicalSlice_with_model_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          Nonempty (SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) := by
  obtain ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,hCs,C,hC,R,η,δ,hR,hη,_,_,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_initialPhysicalSlice_with_chart_radii_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,hCs,C,hC,R,η,hR,hη,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  obtain ⟨hag,q,χ,hq,hf,P,_⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs hcover
  exact ⟨hag,q,χ,hq,hf,⟨P⟩⟩

omit [CompactSpace Γ] in
/-- The single physical slice with its normalized intersections, regular image,
annular estimates, and the Hölder control of its frozen data. -/
theorem SimonData.exists_initialPhysicalSlice_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          Nonempty (SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) := by
  obtain ⟨U,v,hU,h0,hv,_,h⟩ := SimonData.exists_initialPhysicalSlice_with_model_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  exact ⟨U,v,hU,h0,hv,h⟩

end Schauder.Analyticity
