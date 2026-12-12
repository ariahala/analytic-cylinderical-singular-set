import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalFamilyComparison

/-! # The horizontal Hölder comparison for the original Simon data -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal ContDiff

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
private theorem exists_joint_linkFamily_agreeing_with_simonData
    {α : ℝ≥0} (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hα : 0 < α) (hα₁ : α < 1) (hint : DegreeOneIntegrable A k) :
    ∃ (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ),
      IsOpen U ∧ 0 ∈ U ∧
      (∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) ∧
      ∀ (chart : NormalizedLinkChart A k) (L : ℝ), 0 < L →
        ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ (n : ℕ) (σ τS ε : ℝ) (bound : ℕ → ℝ → ℝ)
          (M : VarifoldMeasure (d + n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
          0 ≤ σ → 0 < τS → 2 * τS ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
          SimonData chart M Φ b σ τS L ε bound → SimonLinkFamilyAgreement chart U v b τS := by
  have family := @exists_analytic_minimalLinkFamily_agreeing_with_simonData l d k Γ A α C hsphere
    hk hmin hα hα₁ hint
  apply family.elim
  intro V hV
  apply hV.elim
  intro r h
  exact ⟨ball 0 r, fun a => holderHeightSection (α := α) C (V a), isOpen_ball, mem_ball_self h.1,
    fun i => (h.2.2.2.2.2.1 i).1, h.2.2.2.2.2.2⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
/-- For the original Simon chart, every chosen rescaled graph with the
Proposition 2.6 jet estimates has the same uniform horizontal comparison,
including its rotated image identity. -/
theorem SimonData.exists_horizontalHolderComparison_for_graph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
      let L := fderiv ℝ Φ y
      let θ := linkDirection (chart.height (b y)).val
      let S := splitCoords d n '' (weight M).support
      let Reg := splitCoords d n '' regularSet (k+n) (weight M).support
      let align := fun x => inverseSpineRotation L (x - (Φ y,y))
      ∀ (W : Set (UnitAnnulusPhysicalBase Γ n)) (w : UnitAnnulusPhysicalBase Γ n → Vec d),
        RescaledSimonAnnulus A θ (align '' S) (align '' Reg) ρ (bound 2 (1/2) * ε * ρ ^ σ) W w →
        RescaledSimonHeightBounds A w bound ε ρ σ →
        IsHorizontalSimonComparisonOfGraph C L θ (Φ y,y) S Reg ρ (bound 2 (1/2) * ε * ρ ^ σ)
          δ B (ε * ρ ^ σ) w := by
  let C := annularChartCover A
  obtain ⟨U, v, hU, h0, hJoint, hmatch⟩ :=
    exists_joint_linkFamily_agreeing_with_simonData (α := (1/2 : ℝ≥0)) C hsphere
      hk hmin (by norm_num) (by norm_num) hint
  obtain ⟨B, hB, hchart⟩ := SimonLinkFamilyAgreement.exists_horizontalHolderComparison_for_graph chart n
    hsphere K hK bound hU h0 v hJoint
  obtain ⟨η, hη, hηmatch⟩ := hmatch chart K hK
  refine ⟨B, hB, ?_⟩
  intro δ hδ
  obtain ⟨η', hη', hcompare⟩ := hchart δ hδ
  refine ⟨min η η', lt_min hη hη', ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon y hy ρ hρ hρτ
  have ha := hηmatch n σ τ ε bound M Φ b hσ hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hSimon
  have hh := hcompare σ τ ε M Φ b hσ hτ (by linarith only [hτ₂,hτ]) hε
    (hsmall.trans (min_le_right _ _)) hSimon ha y hy ρ hρ hρτ
  dsimp only
  rw [ha.height_eq y (ball_subset_ball (by linarith : τ ≤ 2*τ) hy)]
  exact hh

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
/-- Apply the smooth normalized family of Lemma 3.1 to Simon's original witness.
On the doubled spine ball inside the unit ball the family agreement and all the
higher chart inputs follow from the reference link data. -/
theorem SimonData.exists_horizontalHolderComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧ ∀ δ : ℝ, 0 < δ → ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
      0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
      ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
      let L := fderiv ℝ Φ y
      let θ := linkDirection (chart.height (b y)).val
      HasHorizontalSimonComparison C L θ (Φ y, y) (splitCoords d n '' (weight M).support)
        (splitCoords d n '' regularSet (k+n) (weight M).support) ρ (bound 2 (1/2) * ε * ρ ^ σ)
        δ B (ε * ρ ^ σ) := by
  obtain ⟨B,hB,hcomp⟩ := SimonData.exists_horizontalHolderComparison_for_graph chart n hsphere
    hk hmin hint K hK bound
  refine ⟨B,hB,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,hgraph⟩ := hcomp δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs y hy ρ hρ hρτ
  obtain ⟨W,w,hw,hjets⟩ := hs.annular.exists_rescaledSimonAnnulus_with_jets hy hρ hρτ
  obtain ⟨_,hpatch,hcharts,hHolder,_⟩ :=
    hgraph σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs y hy ρ hρ hρτ W w hw hjets
  exact ⟨_,hpatch,hcharts,hHolder⟩

end

end Schauder.Analyticity
