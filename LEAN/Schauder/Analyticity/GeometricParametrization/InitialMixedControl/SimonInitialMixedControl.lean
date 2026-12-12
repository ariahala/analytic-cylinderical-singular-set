import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialHighProjection
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormUnit

/-! # Initial mixed control for a single realized Simon slice

The fixed model and its constants precede the varifold, the scale, and the
smallness parameter. The annular comparison, spine traces, and every
Sobolev order and Hölder exponent use the same slice.
-/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology
open private contDiff_spineRescale from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularRescaling

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem mapsTo_spineRescale_simonAnnularBaseBalls {τ : ℝ} (hτ : 0 < τ) :
    MapsTo (spineRescale (0 : Vec n) (τ/16)) (cylinder n (17/16))
      (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) := by
  intro p hp
  let ρ := τ/16
  let x := spineRescale (0 : Vec n) ρ p
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hx : x ∈ cylinder n (ρ*(17/16)) :=
    mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
  have hr : 0 < (15/16 : ℝ)*x.1 := mul_pos (by norm_num) hx.1.1
  have hr' : (15/16 : ℝ)*x.1 < τ/16 := by
    have h := hx.1.2
    dsimp only [ρ] at h
    linarith only [h,hτ]
  have hy : x.2 ∈ ball 0 τ :=
    ball_subset_ball (by dsimp only [ρ]; linarith only [hτ] : ρ*(17/16) ≤ τ) hx.2
  let c : SimonAnnularCenter n τ := ⟨((15/16 : ℝ)*x.1,x.2),⟨hr,hr'⟩,hy⟩
  refine mem_iUnion.mpr ⟨c,?_⟩
  change dist x ((15/16 : ℝ)*x.1,x.2) < ((15/16 : ℝ)*x.1)/8
  rw [Prod.dist_eq,dist_self,Real.dist_eq,abs_of_nonneg (by linarith only [hx.1.1] :
    0 ≤ x.1-15/16*x.1),max_lt_iff]
  constructor <;> linarith only [hx.1.1]

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Smoothness of the actual dilated normal, center, and label on a
neighborhood of the unit cylinder. -/
def SimonPhysicalSlice.HasSmoothUnitFields
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) : Prop :=
  let ρ := τ/16
  let T := spineRescale (0 : Vec n) ρ
  ContDiffOn ℝ ∞ (fun p => ρ⁻¹ • P.height (T p)) (cylinder n (17/16)) ∧
  ContDiffOn ℝ ∞ (fun p => ρ⁻¹ • (P.gauge (T p)).1) (cylinder n (17/16)) ∧
  ContDiffOn ℝ ∞ (fun p => (P.gauge (T p)).2) (cylinder n (17/16))

/-- The dilation used for the mixed estimate is smooth on a strictly larger
cylinder through the overlap of the original physical annuli. -/
theorem SimonPhysicalSlice.unitFields_contDiffOn
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hτ : 0 < τ) :
    P.HasSmoothUnitFields := by
  unfold HasSmoothUnitFields
  intro ρ T
  have hmap := mapsTo_spineRescale_simonAnnularBaseBalls (n := n) hτ
  have hT : ContDiff ℝ ∞ T := contDiff_spineRescale 0 ρ ∞
  have hg := P.gauge_smooth.comp hT.contDiffOn hmap
  exact ⟨(P.height_smooth.comp hT.contDiffOn hmap).const_smul _,hg.fst.const_smul _,hg.snd⟩

/-- The four geometric boundary values, realized by the physical slice and
the smooth normal section of its selected frozen tangent cylinders. -/
def SimonPhysicalSlice.HasSpineTraces
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (χ : ball (0 : Vec n) τ → SmoothNormalSection A) : Prop :=
  ∀ y : ball (0 : Vec n) τ,
    Tendsto (fun r : ℝ => (P.gauge (r,y.val)).1) (𝓝[Ioo 0 (τ/16)] 0) (𝓝 (Φ y.val)) ∧
    Tendsto (fun r : ℝ => fderiv ℝ (Prod.fst ∘ P.gauge) (r,y.val) ((1,0) : Point n))
      (𝓝[Ioo 0 (τ/16)] 0) (𝓝 ((q y).center)) ∧
    Tendsto (fun r : ℝ => (P.gauge (r,y.val)).2) (𝓝[Ioo 0 (τ/16)] 0) (𝓝 ((q y).label)) ∧
    ∀ s : ℕ, Tendsto
      (fun r : ℝ => physicalAngularSobolevSection A hsphere (s+2) P.dividedHeight (r,y.val))
      (𝓝[Ioo 0 (τ/16)] 0) (𝓝 (smoothLinkSobolev A hsphere (s+2) (χ y)))

/-- The angular blocks and the complete mixed and anchor estimate at one
order on the unit cylinder after the fixed physical dilation. -/
def SimonPhysicalSlice.HasUnitMixedControl
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (s : ℕ) (hs : 2 ≤ s) (α : ℝ≥0) (bound : ℝ) : Prop :=
    let ρ := τ/16
    let T := spineRescale (0 : Vec n) ρ
    let ZH := fun p => ρ⁻¹ • P.sobolevHeight s (T p)
    let Z0 := fun p => ρ⁻¹ • (P.gauge (T p)).1
    let Z1 := fun p => (P.gauge (T p)).2
    (∀ p ∈ cylinder n 1, is_high_link_section A k (ZH p)) ∧
    ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M₁ : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ cylinder n 1,
        has_cone_angular_blocks A hs ZH (fun x => x.1⁻¹ • ZH x) p (U p) (M₁ p) (H p)) ∧
      cylMinimalXOn A k α 1 (cylinder n 1) ZH Z0 Z1 U M₁ H +
        (cylSup 1 ZH + cylSup 1 Z0 + cylSup 1 (fun p => p.1 • Z1 p)) ≤ ENNReal.ofReal bound

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
/-- Corollary 2.8 with controlled coverage of the Simon annuli. One realized
slice and its tangent profiles give the geometric spine traces and all the
initial mixed estimates. All constants are chosen from the fixed model,
the annular bounds and the class constant before the surface is specified. -/
theorem SimonData.exists_initialMixedControl_with_chart_radii_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C ≥ 0, ∃ R η δ : ℝ, 0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            P.HasSolvedChartsAt η δ ∧ P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            (∀ (s : ℕ) (hs : 2 ≤ s) (α : ℝ≥0), (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hModel,Cs,Hs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₁,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_initialPhysicalSlice_with_chart_radii_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  let J := fun s => 18*(C+Cs s)+3*Hs s
  let C₀ := fun s => (physicalMixedNormConstant d n : ℝ)*J s + (K+3*J s)
  have hJ (s : ℕ) : 0 ≤ J s := add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg hC (hCs s).1)) (mul_nonneg (by norm_num) (hCs s).2)
  refine ⟨U,v,hU,h0,hv,hModel,Cs,Hs,C₀,fun s => ⟨(hCs s).1,(hCs s).2,
    add_pos_of_nonneg_of_pos (mul_nonneg (Nat.cast_nonneg _) (hJ s))
      (add_pos_of_pos_of_nonneg hK (mul_nonneg (by norm_num) (hJ s)))⟩,
    C,hC,R,η,δ,hR,hη,hδ,hδ₁,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hsmall hd hcovered
  obtain ⟨hag,q,χ,hq,hf,P,hcharts⟩ := hdata σ τ ε M Φ b hσ.le hτ hτ₂ hε hsmall hd hcovered
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hq y).2.2.2.1 θ
  refine ⟨hag,q,χ,hq,hf,P,hcharts,P.unitFields_contDiffOn hτ,?_,?_⟩
  · intro y
    exact ⟨P.center_radial_trace y.property, P.centerDerivative_radial_trace y hσ hC hε,
      P.label_radial_trace y hσ hC hε, fun s =>
        P.dividedHeightSobolev_radial_trace y hσ hε s (hCs s).1 (χ y) (hχ y)⟩
  · intro s hs α hασ
    refine ⟨P.unitSobolevHeight_high hχ hτ s,?_⟩
    exact P.exists_unitMixedNorm_le hd hτ (by linarith only [hτ₂,hτ]) hασ hσ₁ hε hC
      (fun t => (hCs t).1) s hs (hCs s).2 hχ (hf s)

omit [CompactSpace Γ] in
/-- The mixed control and four traces with the underlying smooth link model. -/
theorem SimonData.exists_initialMixedControl_with_model_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            (∀ (s : ℕ) (hs : 2 ≤ s) (α : ℝ≥0), (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε)) := by
  obtain ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,hC,R,η,δ,hR,hη,_,_,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_initialMixedControl_with_chart_radii_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,hC,R,η,hR,hη,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hsmall hs hcover
  obtain ⟨hag,q,χ,hq,hf,P,_,hP⟩ := hdata σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hsmall hs hcover
  exact ⟨hag,q,χ,hq,hf,P,hP⟩

omit [CompactSpace Γ] in
/-- All four traces and the projected unit-cylinder mixed norm for one physical
slice, with constants chosen before the surface, dilation, and smallness data. -/
theorem SimonData.exists_initialMixedControl_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C ≥ 0, ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            (∀ (s : ℕ) (hs : 2 ≤ s) (α : ℝ≥0), (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε)) := by
  obtain ⟨U,v,hU,h0,hv,_,h⟩ := SimonData.exists_initialMixedControl_with_model_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  exact ⟨U,v,hU,h0,hv,h⟩

end Schauder.Analyticity
