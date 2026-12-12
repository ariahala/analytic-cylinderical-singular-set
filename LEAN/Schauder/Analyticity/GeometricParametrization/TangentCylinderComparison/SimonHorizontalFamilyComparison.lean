import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalGraphJetComparison
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalWitnessJetInputs
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalCharts

/-! # Higher Hölder comparison with Simon's tangent cylinder in horizontal coordinates -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff NNReal

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Chartwise norms of the two full parametrizations and their difference, using the
same radial, angular and physical axial variables throughout. -/
def HorizontalSimonHolderComparison (C : AnnularChartCover A)
    (h : UnitAnnulusPhysicalBase Γ n → Vec d) (L : Vec n →L[ℝ] Vec d) (Θ : Γ → Vec d)
    (B : ℕ → ℝ) (errorSize : ℝ) : Prop :=
  ∀ (N : ℕ) (γ : ℝ), 0 < γ → γ < 1 → ∀ i : Fin C.count,
    let S := witnessHorizontalDomain C i
    let f := simonHorizontalGraphChart A (C.index i) (unitAnnulusHorizontalGraph h)
    let g := simonHorizontalGraphChart A (C.index i) (tangentHorizontalGraph L Θ)
    HorizontalHolderBound S f N γ (B N) ∧ HorizontalHolderBound S g N γ (B N) ∧
      HorizontalHolderBound S (f - g) N γ (B N * errorSize)

/-- A single physical witness patch with the prescribed smallness relative to the
reference cylinder and the all-order comparison with the tangent cylinder. -/
def HasHorizontalSimonComparison (C : AnnularChartCover A) (L : Vec n →L[ℝ] Vec d)
    (θ : Γ → Vec d) (o : Vec d × Vec n) (S Reg : Set (Vec d × Vec n)) (ρ E δ : ℝ)
    (B : ℕ → ℝ) (errorSize : ℝ) : Prop :=
  ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
    IsHorizontalSimonPatch A θ L o S Reg ρ E h ∧
    (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ ∧
      UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
        (tangentHorizontalHeight L θ) δ) ∧
    HorizontalSimonHolderComparison C h L θ B errorSize

/-- Horizontal estimates and the exact image in the original axes for a
specified aligned height. All conclusions use the horizontal height obtained
by axial inversion of this same graph. -/
def IsHorizontalSimonComparisonOfGraph (C : AnnularChartCover A) (L : Vec n →L[ℝ] Vec d)
    (θ : Γ → Vec d) (o : Vec d × Vec n) (S Reg : Set (Vec d × Vec n)) (ρ E δ : ℝ)
    (B : ℕ → ℝ) (errorSize : ℝ) (w : UnitAnnulusPhysicalBase Γ n → Vec d) : Prop :=
  let err := witnessRotatedGraphError (spineRotationCLM L) θ w
  let h := witnessHorizontalHeight err
  WitnessAxialSmall C (fun p => (err p).2) ∧
    IsHorizontalSimonPatch A θ L o S Reg ρ E h ∧
    (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ ∧
      UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
        (tangentHorizontalHeight L θ) δ) ∧
    HorizontalSimonHolderComparison C h L θ B errorSize ∧
    (∀ p : UnitAnnulusPhysicalBase Γ n, p.1 ∈ Icc (3/4) (3/2) → ‖p.2.2‖ ≤ 1 →
      o + ρ • unitAnnulusHorizontalGraph h p ∈ Reg) ∧
    unitAnnulusHorizontalGraph h '' witnessParameterRegion Γ n 2 =
      ((fun p => spineRotation L (rescaledSimonGraph θ w p)) '' witnessParameterRegion Γ n 3) ∩
        {q | ‖q.2‖ < 2}

set_option maxHeartbeats 1400000 in
/-- Horizontalize any given rescaled Simon graph satisfying the all-order
chart bounds. The estimates and image identity retain that very graph,
with constants chosen independently of its domain and height. -/
theorem SimonLinkFamilyAgreement.exists_horizontalHolderComparison_for_graph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    let C := annularChartCover A
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      SimonLinkFamilyAgreement chart U v b τ → ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
      let L := fderiv ℝ Φ y
      let θ := linkDirection (v (b y).val)
      let S := splitCoords d n '' (weight M).support
      let Reg := splitCoords d n '' regularSet (k+n) (weight M).support
      let align := fun x => inverseSpineRotation L (x - (Φ y,y))
      ∀ (W : Set (UnitAnnulusPhysicalBase Γ n)) (w : UnitAnnulusPhysicalBase Γ n → Vec d),
        RescaledSimonAnnulus A θ (align '' S) (align '' Reg) ρ (bound 2 (1/2) * ε * ρ ^ σ) W w →
        RescaledSimonHeightBounds A w bound ε ρ σ →
        IsHorizontalSimonComparisonOfGraph C L θ (Φ y,y) S Reg ρ (bound 2 (1/2) * ε * ρ ^ σ)
          δ B (ε * ρ ^ σ) w := by
  classical
  let C := annularChartCover A
  obtain ⟨r, hr, hinputs⟩ := exists_simonHorizontalWitnessJetInputs n hsphere hU h0 v hΘ bound
  choose D M₀ _ hM₀ hdata using hinputs
  have hcomparison (N : ℕ) := exists_simonHorizontalGraphChart_holderBound
    (C := C) (n := n) N (D N) (M₀ N) |bound (N+2) (1/2)| (hM₀ N) (abs_nonneg _)
  choose B hB hgraph using hcomparison
  refine ⟨B, hB, ?_⟩
  intro δ hδ
  obtain ⟨η, hη, hthreshold⟩ := exists_horizontalErrorThreshold chart n hsphere K hK bound hδ
  let a := min (1/2 : ℝ) (δ/2)
  have ha : 0 ≤ a := le_min (by norm_num) (by positivity)
  have ha₂ : a ≤ 1/2 := min_le_left _ _
  have hδ' : 2*a ≤ δ := by linarith only [show a ≤ δ/2 from min_le_right _ _]
  let η' := min 1 (min 1 r / K)
  have hη' : 0 < η' := lt_min one_pos (div_pos (lt_min one_pos hr) hK)
  refine ⟨min η η', lt_min hη hη', ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hagree y hy ρ hρ hρτ L θ S Reg align W w hw hjets
  have hε' : ε ≤ η' := hsmall.trans (min_le_right _ _)
  have hε₁ : ε ≤ 1 := hε'.trans (min_le_left _ _)
  have hKε : K*ε ≤ min 1 r := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hε'.trans (min_le_right _ _))
  have hy₂ := ball_subset_ball (by linarith only [hτ] : τ ≤ 2*τ) hy
  have hL : ‖L‖ ≤ 1 := (hSimon.tilt_bound y hy₂).trans (hKε.trans (min_le_left _ _))
  have hb : (b y).val ∈ closedBall 0 r := by
    rw [mem_closedBall, dist_zero_right]
    exact (hSimon.norm_linkParameter_le hτ hy₂).trans
      ((mul_le_of_le_one_right (mul_nonneg hK.le hε)
        (Real.rpow_le_one (norm_nonneg _) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ)).trans
          (hKε.trans (min_le_right _ _)))
  have hscale : 0 ≤ ε * ρ ^ σ := mul_nonneg hε (Real.rpow_nonneg hρ.le _)
  have hscale₁ : ε * ρ ^ σ ≤ 1 := (mul_le_of_le_one_right hε
    (Real.rpow_le_one hρ.le (by linarith only [hρτ,hτ₁]) hσ)).trans hε₁
  obtain ⟨he, he₀, hR, hscaled⟩ := hthreshold σ τ ε M Φ b U v hσ hτ hτ₁ hε
    (hsmall.trans (min_le_left _ _)) hSimon hagree y hy ρ hρ hρτ W w hw
  have hR₁ : ‖spineRotationCLM L - 1‖ ≤ 1 := hR.trans (by norm_num)
  have hR₂ : ‖spineRotationCLM L‖ ≤ 2 := by
    have hone : ‖(1 : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n))‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc
      _ = ‖(spineRotationCLM L - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ 2 := by linarith only [hone, hR₁]
  have hax := he.axial ha₂
  refine ⟨hax, hw.isHorizontalSimonPatch hax, fun i => ⟨(witnessHorizontalHeight_chartSmall he ha ha₂ i).mono hδ',
    (tangentHorizontalHeight_chartSmall_of_zeroError he₀ ha ha₂ i).mono hδ'⟩, ?_, ?_, ?_⟩
  · intro N γ hγ hγ₁ i
    obtain ⟨hu, huJ, hm, hmJ, hV⟩ := hdata N (b y).val hb L hR₁ w hw hscale hscale₁ hjets hax i
    exact hgraph N i hγ.le hγ₁.le hscale hscale₁ hL hR₂ hax hV hm hmJ hu huJ
  · intro p ht hy'
    exact hw.horizontal_regular_of_inner_bounds hax hρ hscaled
      (fun z => by
        simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere (v (b y).val) z (hsphere z))
      ht hy'
  · let err := witnessRotatedGraphError (spineRotationCLM L) θ w
    have he : witnessPhysicalGraph err = (fun p => spineRotation L (rescaledSimonGraph θ w p)) :=
      funext fun p => (model_add_witnessRotatedGraphError (spineRotationCLM L) θ w p).trans
        (spineRotationCLM_apply L _)
    exact (witnessHorizontalGraph_image hax).trans (by rw [← he])

set_option maxHeartbeats 1400000 in
/-- The horizontal witness and its tilted tangent cylinder have uniformly bounded
`C^{N,γ}` parametrizations, and their difference has size `ε * ρ ^ σ` in the same
norm. One physical height works for all orders and exponents. The chart cover and
constants precede the surface, the point on the spine, and the annulus radius.
The same witness lies in the regular set on the smaller solid annulus. -/
theorem SimonLinkFamilyAgreement.exists_horizontalHolderComparison_with_regular
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    let C := annularChartCover A
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      SimonLinkFamilyAgreement chart U v b τ → ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
      let L := fderiv ℝ Φ y
      let θ := linkDirection (v (b y).val)
      ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
        IsHorizontalSimonPatch A θ L (Φ y, y) (splitCoords d n '' (weight M).support)
          (splitCoords d n '' regularSet (k+n) (weight M).support) ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
        (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ ∧
          UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
            (tangentHorizontalHeight L θ) δ) ∧
        HorizontalSimonHolderComparison C h L θ B (ε * ρ ^ σ) ∧
        ∀ p : UnitAnnulusPhysicalBase Γ n, p.1 ∈ Icc (3/4) (3/2) → ‖p.2.2‖ ≤ 1 →
          (Φ y, y) + ρ • unitAnnulusHorizontalGraph h p ∈
            splitCoords d n '' regularSet (k+n) (weight M).support := by
  obtain ⟨B,hB,hcomp⟩ := SimonLinkFamilyAgreement.exists_horizontalHolderComparison_for_graph
    chart n hsphere K hK bound hU h0 v hΘ
  refine ⟨B,hB,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,hgraph⟩ := hcomp δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hs ha y hy ρ hρ hρτ
  obtain ⟨W,w,hw,hjets⟩ := (ha.annular hs).exists_rescaledSimonAnnulus_with_jets hy hρ hρτ
  obtain ⟨_,hpatch,hcharts,hHolder,hreg,_⟩ :=
    hgraph σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hs ha y hy ρ hρ hρτ W w hw hjets
  exact ⟨_,hpatch,hcharts,hHolder,hreg⟩

/-- The horizontal witness and its tilted tangent cylinder have uniformly bounded
`C^{N,γ}` parametrizations, and their difference has size `ε * ρ ^ σ` in the same
norm. One physical height works for all orders and exponents. The chart cover and
constants precede the surface, the point on the spine, and the annulus radius. -/
theorem SimonLinkFamilyAgreement.exists_horizontalHolderComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
      (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    let C := annularChartCover A
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      SimonLinkFamilyAgreement chart U v b τ → ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
      let L := fderiv ℝ Φ y
      let θ := linkDirection (v (b y).val)
      HasHorizontalSimonComparison C L θ (Φ y, y) (splitCoords d n '' (weight M).support)
        (splitCoords d n '' regularSet (k+n) (weight M).support) ρ (bound 2 (1/2) * ε * ρ ^ σ)
        δ B (ε * ρ ^ σ) := by
  obtain ⟨B, hB, hComparison⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalHolderComparison_with_regular chart n hsphere K hK
      bound hU h0 v hΘ
  refine ⟨B, hB, ?_⟩
  intro δ hδ
  obtain ⟨ε₀, hε₀, hWitness⟩ := hComparison δ hδ
  refine ⟨ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨h, hPatch, hh, hHolder, _⟩ :=
    hWitness σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  exact ⟨h, hPatch, hh, hHolder⟩

end

end Schauder.Analyticity
