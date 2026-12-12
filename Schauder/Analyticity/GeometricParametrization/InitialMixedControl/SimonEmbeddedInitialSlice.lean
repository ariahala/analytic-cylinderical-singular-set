import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonPhysicalSliceImmersion
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonSliceSimilarityAgreement
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedControl

/-! # The uniquely normalized embedded Simon slice and its initial mixed estimate -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Embedding, normalization uniqueness, relative distance distortion and
the full angular smallness estimate in physical coordinates. -/
structure SimonPhysicalSlice.EmbeddedRegularSlice
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (smallness distortion : ℝ) : Prop where
  embedding : Topology.IsEmbedding P.parametrization
  regular : range P.parametrization ⊆ splitCoords d n '' regularSet (k+n) (weight M).support
  smooth_immersion : ∀ i : Fin A.count, ∀ p : SimonAnnularCenter n τ, ∀ x ∈ (A.param i).source,
    let F := fun z : Point n × Vec l => simonSlicePoint v P.height P.gauge z.1 (A.param i z.2)
    ContDiffAt ℝ ∞ F (p.val,x) ∧ Function.Injective (fderiv ℝ F (p.val,x))
  unique : P.UniqueSmallSlice
  small : ∀ p : SimonAnnularCenter n τ,
    ENNReal.ofReal (‖(P.gauge p.val).1-Φ p.val.2‖/p.val.1 + ‖(P.gauge p.val).2‖) +
      D.angularC2Norm (P.dividedHeight p.val) ≤ ENNReal.ofReal (smallness*ε)
  distances : ∀ z w : SimonAnnularCenter n τ × Γ,
    |dist (P.parametrization z) (P.parametrization w) - dist (simonModelPoint z) (simonModelPoint w)| ≤
      (distortion*ε)*dist (simonModelPoint z) (simonModelPoint w)

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1100000 in
/-- Assuming the controlled annular graphs, the same physical fields give the
smooth embedding in the regular support, geometric uniqueness, pointwise
smallness, all four traces, and the unit-cylinder estimate at every order.
All coefficients and the admissible smallness are fixed before the surface. -/
theorem SimonData.exists_canonicalEmbeddedInitialSlice_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧ ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C J D₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ D₀ ∧ ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ μ > 0, ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε → SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s*ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            (∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) ∧ P.IsCanonicalAtScale μ ∧ P.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧ P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            ∀ s, ∀ hs : 2 ≤ s, ∀ α : ℝ≥0, (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₁,ε₁,hε₁,hdata⟩ :=
    SimonData.exists_initialMixedControl_with_chart_radii_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  let D := annularChartCover A
  obtain ⟨r,hr,hr₁,hrU,K₁,hK₁,hm⟩ := hgeom.exists_sliceEmbeddingModelBounds hU h0 hv D
  let G := Hs (l+1)+2*C
  let V := D.angularC2SobolevConstant hsphere*(Cs (l+1)+Hs (l+1))
  let T := simonSliceDistortionConstant D hsphere K₁ C (Hs (l+1)) Cs
  have hKpos := zero_le_one.trans hK₁
  have hG : 0 ≤ G := by dsimp only [G]; positivity [(hCs (l+1)).2.1]
  have hV : 0 ≤ V := mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (add_nonneg (hCs _).1 (hCs _).2.1)
  have hT : 0 ≤ T := simonSliceDistortionConstant_nonneg D hKpos hC (hCs _).2.1 (fun j => (hCs j).1)
  let μ := min R (min r ((δ/64)/(K₁+3)))
  have hμ : 0 < μ := lt_min hR (lt_min hr (div_pos (by positivity) (by linarith only [hK₁])))
  let εbase := min (min ε₁ 1) (min (r/(G+1)) ((1/2)/(T+1)))
  have hbase : 0 < εbase := lt_min (lt_min hε₁ one_pos) (lt_min (div_pos hr (by positivity))
    (div_pos (by norm_num) (by positivity)))
  let ε₀ := min εbase (μ/(G+V+1))
  have hε₀ : 0 < ε₀ := lt_min hbase (div_pos hμ (by positivity))
  refine ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,G+V,T,hC,add_nonneg hG hV,hT,R,η,hR,hη,μ,hμ,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs₀ hd hcover
  have hs := hs₀.trans (min_le_left _ _)
  have hμbound : (G+V)*ε ≤ μ := by
    have h := (le_div_iff₀ (by positivity : 0 < G+V+1)).mp (hs₀.trans (min_le_right _ _))
    linarith only [h,hε]
  have hε₁' := (hs.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hεlim : ε ≤ 1 := (hs.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hτ₁ : τ ≤ 1 := by linarith only [hτ,hτ₂]
  have hs' := hs.trans (min_le_right _ _)
  have hg : G*ε ≤ r := by
    have h := (le_div_iff₀ (by positivity : 0 < G+1)).mp (hs'.trans (min_le_left _ _))
    linarith only [h,hε]
  have ht : T*ε ≤ 1/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < T+1)).mp (hs'.trans (min_le_right _ _))
    linarith only [h,hε]
  obtain ⟨hag,q,χ,hq,hf,P,hcharts,hunit,htr,hmix⟩ := hdata σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hε₁' hd hcover
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hq y).2.2.2.1 θ
  have hh := (hCs (l+1)).2.1
  have hdist := P.slicePoint_distortion D hm hr₁ hKpos hτ₁ hσ.le hε hεlim hC (fun j => (hCs j).1)
    hh hχ (hf _) hg
  have hadm (p : SimonAnnularCenter n τ) := P.gaugeSmallness hτ₁ hσ.le hε hC (hf (l+1)) p.spine p.property.1
  have hqsize (p : SimonAnnularCenter n τ) := P.angularC2_smallness D (hCs _).1 hε hσ.le (hf _) hχ p
    (by linarith only [p.property.1.2,hτ₁]) (mem_ball_self (div_pos p.property.1.1 (by norm_num)))
  have hcanon : P.IsCanonicalAtScale μ := by
    refine ⟨?_,P.uniqueAtScale_of_solvedCharts hR D hr hK₁ hm hδ hδ₁ hcharts⟩
    intro p
    have hGε : G*ε ≤ μ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV) hε).trans hμbound
    have hVε : V*ε ≤ μ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hG) hε).trans hμbound
    have hsum := (hadm p).trans hGε
    apply P.admissibleAt p
    · exact (le_add_of_nonneg_right (norm_nonneg _)).trans hsum
    · exact (le_add_of_nonneg_left (div_nonneg (norm_nonneg _) p.property.1.1.le)).trans hsum
    · apply ((P.dividedHeight p.val).norm_le hμ.le).mpr
      intro θ
      exact ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hV hε)).mp
        ((D.norm_apply_le_angularC2Norm _ θ).trans (hqsize p))).trans hVε
  have hlabel (p : SimonAnnularCenter n τ) : (P.gauge p.val).2 ∈ U := by
    apply hrU
    apply mem_closedBall_zero_iff.mpr
    exact ((le_add_of_nonneg_left (div_nonneg (norm_nonneg _) p.property.1.1.le)).trans (hadm p)).trans hg
  refine ⟨hag,q,χ,hq,hf,P,hlabel,hcanon,?_,hunit,htr,hmix⟩
  refine ⟨isEmbedding_of_simonModelDistortion (S := Ioo 0 (τ/16) ×ˢ ball (0 : Vec n) τ) hsphere (fun _ hp => hp.1.1) P.parametrization ht hdist,
    P.range_parametrization_subset_regular,?_,P.uniqueSmallSlice hR D hr hK₁ hm,?_,hdist⟩
  · intro i p x hx
    exact P.injective_fderiv_simonSlicePoint_chart hU hgeom D hm hrU hr₁ hKpos hτ₁ hσ.le
      hε hεlim hC (fun j => (hCs j).1) hh hχ (hf _) hg ht i p hx
  · intro p
    have he := hadm p
    have ha := hqsize p
    refine (add_le_add (ENNReal.ofReal_le_ofReal he) ha).trans_eq ?_
    change ENNReal.ofReal (G*ε) + ENNReal.ofReal (V*ε) = ENNReal.ofReal ((G+V)*ε)
    rw [← ENNReal.ofReal_add (mul_nonneg hG hε) (mul_nonneg hV hε)]
    exact congrArg ENNReal.ofReal (add_mul G V ε).symm

omit [CompactSpace Γ] in
/-- The embedded regular slice with its smooth unit fields, four traces and
all mixed estimates on the unit cylinder. -/
theorem SimonData.exists_embeddedInitialSlice_of_coveredAnnuli
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs Hs C₀ : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s ∧ 0 < C₀ s) ∧
      ∃ C J D₀ : ℝ, 0 ≤ C ∧ 0 ≤ J ∧ 0 ≤ D₀ ∧ ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε → SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s*ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            P.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧ P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            ∀ s, ∀ hs : 2 ≤ s, ∀ α : ℝ≥0, (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε) := by
  obtain ⟨U,v,hU,h0,hv,_,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,μ,_,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_canonicalEmbeddedInitialSlice_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs hd hcover
  obtain ⟨hag,q,χ,hq,hf,P,_,_,hP⟩ := hdata σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs hd hcover
  exact ⟨hag,q,χ,hq,hf,P,hP⟩

end Schauder.Analyticity
