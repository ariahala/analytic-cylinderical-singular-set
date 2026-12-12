import Schauder.Analyticity.ProjectedSystem.Translation.SimonIntrinsicTranslationEquation
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonIntrinsicDegreeOneEquation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonIntrinsicHighHeightEquation

/-! # The stationary equations for the canonical Simon slice -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}


/-- The first two scaled Euler equations and the complementary-height equation
tested on every smooth high normal section, all on the same physical fields. -/
structure SimonPhysicalSlice.SatisfiesModeBalances
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (hk : k = l+1) : Prop where
  translation : ∀ p : SimonAnnularCenter n τ, ∀ w : Vec d,
    (l : ℝ) * P.intrinsicTranslationCurrent D hk w 0 p.val +
      p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicTranslationCurrent D hk w j) p.val = 0
  degreeOne : ∀ p : SimonAnnularCenter n τ, ∀ u : ↥(linkDegreeOneSubspace A k),
    (k : ℝ) * P.intrinsicDegreeOneCurrent D hk u 0 p.val +
      p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicDegreeOneCurrent D hk u j) p.val =
      P.intrinsicDegreeOneSource D hk u p.val
  high : ∀ p : SimonAnnularCenter n τ, ∀ u : SmoothNormalSection A,
    is_high_link_section A k (smoothLinkSobolev A hsphere 0 u) →
    ∑ j : Fin (n+1), dirDeriv (coordDir n j)
      (P.weightedShapeCoefficient D hk (P.normalHeightShape u) j.succ) p.val =
      P.weightedShapeCoefficient D hk (P.normalHeightShape u) 0 p.val

  highScaled : ∀ p : SimonAnnularCenter n τ, ∀ u : SmoothNormalSection A,
    is_high_link_section A k (smoothLinkSobolev A hsphere 0 u) →
    let C := P.intrinsicNormalHeightCoefficient D hk u
    (l : ℝ) * C (0 : Fin (n+1)).succ p.val + p.val.1 * ∑ j : Fin (n+1),
      dirDeriv (coordDir n j) (C j.succ) p.val = C 0 p.val

/-- The embedded physical slice obeys all three variational balances with
currents computed from that slice. -/
theorem SimonPhysicalSlice.EmbeddedRegularSlice.satisfiesModeBalances
    {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
    {D : AnnularChartCover A} {J T : ℝ} (E : P.EmbeddedRegularSlice D J T)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) : P.SatisfiesModeBalances D hk where
  translation p w := E.scaled_intrinsicTranslationCurrent_eq_zero hM hk w hU hgeom p (hb p)
  degreeOne p u := E.scaled_intrinsicDegreeOneCurrent_eq_source hM hk hU hgeom hb p u
  high p u hu := (E.highHeightBalance hM hk p hU hgeom hb u hu p).2
  highScaled p u hu := E.scaled_intrinsicHighHeightEquation hM hk p hU hgeom hb u hu p

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
set_option maxHeartbeats 1200000 in
/-- The same canonical fields have the all-order initial estimates and the
stationary mode balances. Controlled annular coverage is the geometric
localization input for this construction. -/
theorem SimonData.exists_stationarySliceWithModeBalances_of_coveredAnnuli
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
        HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε → IsMultiplicityOneStationary (k+n) M → SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s*ε)) ∧
          ∃ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q,
            (∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) ∧ P.IsCanonicalAtScale μ ∧ P.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧ P.SatisfiesModeBalances (annularChartCover A) hk ∧ P.HasSmoothUnitFields ∧ P.HasSpineTraces χ ∧
            ∀ s, ∀ hs : 2 ≤ s, ∀ α : ℝ≥0, (α : ℝ) ≤ σ → P.HasUnitMixedControl s hs α (C₀ s*ε) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,μ,hμ,ε₀,hε₀,hdata⟩ :=
    SimonData.exists_canonicalEmbeddedInitialSlice_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  refine ⟨U,v,hU,h0,hv,hgeom,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,μ,hμ,ε₀,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs hd hcover hM
  obtain ⟨hag,q,χ,hq,hf,P,hb,hcan,E,hr⟩ := hdata σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hs hd hcover
  exact ⟨hag,q,χ,hq,hf,P,hb,hcan,E,E.satisfiesModeBalances hM hk hU hgeom hb,hr⟩

end Schauder.Analyticity
