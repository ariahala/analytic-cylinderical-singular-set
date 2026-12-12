import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionPhysical
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalHolderComparison

/-! # Fixed-trial intersection comparison for Simon's rescaled annular witness -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff NNReal

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

noncomputable section

set_option maxHeartbeats 1500000 in
set_option synthInstance.maxHeartbeats 80000 in
/-- Model-family data and the inner chart inclusion on the same physical comparison atlas. -/
def SimonFixedTrialModelGeometry (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (k n : ℕ) (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count) : Prop :=
  (∀ j, unitAnnulusClosedChartCore (n := n) D j (1/2) 2 1 ⊆ witnessHorizontalDomain C (parent j)) ∧
  (∀ i, ContDiffOn ℝ ∞ (fun q : ↥(linkDegreeOneSubspace A k) × Vec l =>
    (linkNormalGraphChart A (v q.1) i q.2).val) (U ×ˢ (A.param i).source)) ∧
  (∀ i, ContDiffOn ℝ ∞ (fun q : ↥(linkDegreeOneSubspace A k) × Vec l =>
    linkPolarNormalTransportAt (v q.1) (A.param i q.2)) (U ×ˢ (A.param i).source)) ∧
  ∃ V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C (1/2),
    v = (fun b => holderHeightSection (α := (1/2 : ℝ≥0)) C (V b)) ∧
    HasFDerivAt V (linkDegreeOneHolderInclusion (α := (1/2 : ℝ≥0)) C hsphere k (show (1/2 : ℝ≥0) ≤ 1 by norm_num)) 0 ∧
    ∀ chart : NormalizedLinkChart A k,
      ∃ O : Set ↥(linkDegreeOneSubspace A k), IsOpen O ∧ 0 ∈ O ∧ O ⊆ chart.domain ∧ O ⊆ U ∧
        ∀ β : chart.domain, β.val ∈ O → (chart.height β).val = v β.val

private theorem horizontalHolderBound_mono {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {S : Set X} {f : X → Y} {N : ℕ} {γ B B' : ℝ}
    (h : HorizontalHolderBound S f N γ B) (hBB : B ≤ B') : HorizontalHolderBound S f N γ B' :=
  ⟨fun j hj p hp => (h.1 j hj p hp).trans hBB,fun p hp q hq => (h.2 p hp q hq).trans
    (mul_le_mul_of_nonneg_right hBB (Real.rpow_nonneg dist_nonneg _))⟩

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4500000 in
/-- The fixed comparison atlas applies to every chosen raw Simon graph and
its deterministically reconstructed horizontal height. The original chart
bounds and the rotated image identity refer to that same graph. -/
theorem SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance_for_graph
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧ (∀ m, 0 ≤ H m) ∧
      SimonFixedTrialModelGeometry C hsphere k n U v D parent ∧
      ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < min P.threshold δmax ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let S := splitCoords d n '' (weight M).support
        let Reg := splitCoords d n '' regularSet (k+n) (weight M).support
        let align := fun x => inverseSpineRotation L (x - (Φ y,y))
        ∀ (W : Set (UnitAnnulusPhysicalBase Γ n)) (w : UnitAnnulusPhysicalBase Γ n → Vec d),
          RescaledSimonAnnulus A θ (align '' S) (align '' Reg) ρ (bound 2 (1/2) * ε * ρ ^ σ) W w →
          RescaledSimonHeightBounds A w bound ε ρ σ →
          let h := witnessHorizontalHeight (witnessRotatedGraphError (spineRotationCLM L) θ w)
          IsHorizontalSimonComparisonOfGraph C L θ (Φ y,y) S Reg ρ (bound 2 (1/2) * ε * ρ ^ σ)
            (min P.threshold δmax) H (ε * ρ ^ σ) w ∧
          (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j))
              (tangentHorizontalHeight L θ) (min P.threshold δmax) ∧
            UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h (min P.threshold δmax)) ∧
          (∀ j m w, w ∈ witnessHorizontalDomain C (parent j) →
            ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) (tangentHorizontalHeight L θ)) w‖ ≤ H m) ∧
          P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) := by
  let C := annularChartCover A
  let B := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : CompleteSpace B := FiniteDimensional.completeSpace ℝ B
  obtain ⟨V,r,hr,hv₀,hV,_,_,hJoint,hChart⟩ :=
    exists_analytic_minimalLinkFamily_identifying_normalizedCharts (α := (1/2 : ℝ≥0))
      C hsphere hk hmin (by norm_num) (by norm_num) hint
  let U : Set B := ball 0 r
  let v : B → NormalSection Γ := fun b => holderHeightSection C (V b)
  let Θ (q : B × Γ) := linkDirection (v q.1) q.2
  let T (q : B × Γ) := linkPolarNormalTransportAt (v q.1) q.2
  have hModel (q : Γ) : Θ (0,q) = q.val ∧ T (0,q) = 1 := by
    change linkDirection (v 0) q = q.val ∧ linkPolarNormalTransportAt (v 0) q = 1
    rw [show v 0 = 0 from hv₀]
    exact ⟨by simp [linkDirection, hsphere q], linkPolarNormalTransportAt_zero hsphere q⟩
  obtain ⟨D,parent,hindex,hCore⟩ := C.exists_inner_horizontal_cover n
  let G (j : Fin D.count) := witnessHorizontalDomain (n := n) C (parent j)
  obtain ⟨J,hJ,hHoriz⟩ := SimonData.exists_horizontalHolderComparison_for_graph chart n hsphere hk hmin hint K hK bound
  obtain ⟨Q,hQ,hRef⟩ := C.exists_referenceHorizontalChart_jet_bound n
  let H (m : ℕ) := J m + Q m
  have hH (m : ℕ) : 0 ≤ H m := add_nonneg (hJ _) (hQ _)
  obtain ⟨P⟩ := nonempty_unitAnnulusPhysicalComparisonAtlas D hsphere Θ T
    (U := U) isOpen_ball (mem_ball_self hr) (fun j => (hJoint (D.index j)).1)
    (fun j => (hJoint (D.index j)).2) hModel G (fun j => isOpen_witnessHorizontalDomain C (parent j))
    hCore H hH
  refine ⟨U,v,isOpen_ball,mem_ball_self hr,hv₀,D,parent,H,P,hindex,hH,
    ⟨hCore,fun i => (hJoint i).1,fun i => (hJoint i).2,V,rfl,hV,hChart⟩,?_⟩
  intro δmax hδmax
  let μ := min P.threshold δmax
  have hμ : 0 < μ := lt_min P.threshold_pos hδmax
  obtain ⟨ε₁,hε₁,hdata⟩ := hHoriz μ hμ
  obtain ⟨O,hO,hO₀,_,hOU,hmatch⟩ := hChart chart
  obtain ⟨ε₂,hε₂,hagree⟩ :=
    chart.exists_simonLinkFamilyAgreement_of_local_eq (O := O) (U := U) (v := v)
      (hO.mem_nhds hO₀) hOU (fun β hβ => hmatch β hβ) K hK
  have hK₂ : 0 < 2*K := by positivity
  refine ⟨min (min 1 (min ε₁ ε₂)) (μ/(2*K)),
    lt_min (lt_min one_pos (lt_min hε₁ hε₂)) (div_pos hμ hK₂),?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  have hsmall₀ := hsmall.trans (min_le_left _ _)
  have h₁ := hsmall₀.trans ((min_le_right _ _).trans (min_le_left ε₁ ε₂))
  have h₂ := hsmall₀.trans ((min_le_right _ _).trans (min_le_right ε₁ ε₂))
  refine ⟨hagree n σ τ ε bound M Φ b hσ hτ hτ₂ hε h₂ hSimon, ?_⟩
  intro y hy
  have hτ₁ : τ ≤ 1 := by linarith only [hτ,hτ₂]
  have hy₂ : y ∈ ball (0 : Vec n) (2*τ) :=
    ball_subset_ball (by linarith only [hτ]) hy
  have hb := (hSimon.norm_linkParameter_le hτ hy₂).trans
    (mul_le_of_le_one_right (mul_nonneg hK.le hε)
      (Real.rpow_le_one (norm_nonneg _) ((mem_ball_zero_iff.mp hy).le.trans hτ₁) hσ))
  have heps := (le_div_iff₀ hK₂).mp (hsmall.trans (min_le_right _ _))
  refine ⟨hb.trans_lt (show K * ε < μ by linarith only [heps,hμ]),?_⟩
  intro ρ hρ hρτ L θ S Reg align W raw hRaw hRawJets h
  obtain ⟨hax,hpatch,hsmall',hHolder,hreg,himage⟩ :=
    hdata σ τ ε M Φ b hσ hτ hτ₂ hε h₁ hSimon y hy ρ hρ hρτ W raw hRaw hRawJets
  let a := ε * ρ ^ σ
  have ha : a ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hε (Real.rpow_nonneg hρ.le _),
      (mul_le_of_le_one_right hε (Real.rpow_le_one hρ.le (by linarith only [hρτ,hτ₂]) hσ)).trans
        (hsmall₀.trans (min_le_left _ _))⟩
  let h₀ := tangentHorizontalHeight L θ
  have hpair (j : Fin D.count) : UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h₀ μ ∧
      UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h μ := by
    rw [hindex j]
    exact ⟨(hsmall' (parent j)).2, (hsmall' (parent j)).1⟩
  have hJ' (j : Fin D.count) (m : ℕ) (w : ℝ × Vec l × Vec n) (hw : w ∈ G j) :
      ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) h₀) w‖ ≤ H m ∧
      ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) h -
        unitAnnulusHorizontalChartField A (D.index j) h₀) w‖ ≤ H m * a := by
    rw [hindex j]
    have hi := hsmall' (parent j)
    obtain ⟨_,hm⟩ := hHolder.height_jet_bound (parent j) hi.1 hi.2 m
      (hRef (parent j) m) m le_rfl w hw
    have hd := (hHolder.height_sub (parent j) hi.1 hi.2 m (γ := 1/2)
      (by norm_num) (by norm_num)).1 m le_rfl w hw
    exact ⟨hm,hd.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (hQ m)) ha.1)⟩
  have hHolder' : HorizontalSimonHolderComparison C h L θ H a := by
    intro m γ hγ hγ₁ i
    obtain ⟨hf,hg,hd⟩ := hHolder m γ hγ hγ₁ i
    have hJH : J m ≤ H m := le_add_of_nonneg_right (hQ m)
    exact ⟨horizontalHolderBound_mono hf hJH,horizontalHolderBound_mono hg hJH,
      horizontalHolderBound_mono hd (mul_le_mul_of_nonneg_right hJH ha.1)⟩
  exact ⟨⟨hax,hpatch,hsmall',hHolder',hreg,himage⟩,hpair,fun j m w hw => (hJ' j m w hw).1,P.compare h₀ h
    (fun j => ⟨(hpair j).1.mono (min_le_left _ _),(hpair j).2.mono (min_le_left _ _)⟩) ha hJ'⟩

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4500000 in
/-- The finite atlas and its smooth model family are fixed before prescribing a
smaller tolerance for the input heights and the Simon link parameter. Both
heights and their comparison are realized by the same horizontal patch. -/
theorem SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧ (∀ m, 0 ≤ H m) ∧
      SimonFixedTrialModelGeometry C hsphere k n U v D parent ∧
      ∀ δmax : ℝ, 0 < δmax → ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < min P.threshold δmax ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j))
              (tangentHorizontalHeight L θ) (min P.threshold δmax) ∧
            UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h (min P.threshold δmax)) ∧
          (∀ j m w, w ∈ witnessHorizontalDomain C (parent j) →
            ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) (tangentHorizontalHeight L θ)) w‖ ≤ H m) ∧
          P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) := by
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,hgeom,hData⟩ :=
    SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance_for_graph
      chart n hsphere hk hmin hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,hgeom,?_⟩
  intro δ hδ
  obtain ⟨ε₀,hε₀,hdata⟩ := hData δ hδ
  refine ⟨ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hagree,hW⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  refine ⟨hagree,fun y hy => ⟨(hW y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨W,w,hw,hjets⟩ := hs.annular.exists_rescaledSimonAnnulus_with_jets hy hρ hρτ
  obtain ⟨hgraph,hpair,hjet,hreal⟩ := (hW y hy).2 ρ hρ hρτ W w hw hjets
  exact ⟨_,hgraph.2.1,hpair,hjet,hreal⟩

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4500000 in
/-- The fixed-trial comparison together with the chart smallness and ordinary
reference-height jet bounds used to construct it. -/
theorem SimonData.exists_fixedTrialNormalIntersectionComparison_with_inputs
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧ (∀ m, 0 ≤ H m) ∧
      ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < P.threshold ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
          (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j))
              (tangentHorizontalHeight L θ) P.threshold ∧
            UnitAnnulusHorizontalChartSmall A (D.index j) (witnessHorizontalDomain C (parent j)) h P.threshold) ∧
          (∀ j m w, w ∈ witnessHorizontalDomain C (parent j) →
            ‖iteratedFDeriv ℝ m (unitAnnulusHorizontalChartField A (D.index j) (tangentHorizontalHeight L θ)) w‖ ≤ H m) ∧
          P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) := by
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,_,h⟩ :=
    SimonData.exists_fixedTrialNormalIntersectionComparison_with_tolerance chart n hsphere hk hmin hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,hH,?_⟩
  simpa only [min_self] using h P.threshold P.threshold_pos

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 4500000 in
/-- One physical Simon patch and its tilted tangent cylinder have chartwise
fixed-trial normal displacements differing by at most a constant times
`ε * ρ ^ σ` at every Hölder order. The finite atlas, its trial threshold,
and its constants are chosen before the comparison point, radius, and surface.
Every chart represents the same physical root on overlaps. -/
theorem SimonData.exists_fixedTrialNormalIntersectionComparison
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count)
      (H : ℕ → ℝ) (P : UnitAnnulusPhysicalComparisonAtlas D
        (fun q : B × Γ => linkDirection (v q.1) q.2)
        (fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2)
        (fun j => witnessHorizontalDomain (n := n) C (parent j)) H),
      (∀ j, D.index j = C.index (parent j)) ∧
      ∃ ε₀ > 0, ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ, ‖(b y).val‖ < P.threshold ∧
        ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 →
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
          IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
            (splitCoords d n '' regularSet (k+n) (weight M).support)
            ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧ P.Realizes (tangentHorizontalHeight L θ) h (ε * ρ ^ σ) := by
  obtain ⟨U,v,hU,h0,hv,D,parent,H,P,hi,_,ε₀,hε₀,h⟩ :=
    SimonData.exists_fixedTrialNormalIntersectionComparison_with_inputs chart n hsphere hk hmin hint K hK bound
  refine ⟨U,v,hU,h0,hv,D,parent,H,P,hi,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hagree,hw⟩ := h σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hagree,fun y hy => ⟨(hw y hy).1,?_⟩⟩
  intro ρ hρ hρτ
  obtain ⟨h,hpatch,_,_,hcomp⟩ := (hw y hy).2 ρ hρ hρτ
  exact ⟨h,hpatch,hcomp⟩

end
end Schauder.Analyticity
