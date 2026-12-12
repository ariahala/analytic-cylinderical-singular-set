import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonStationaryModeBalances
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialPhysicalFactorial
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.TheoremAFromUnitFactorialBounds
import Schauder.Geometry.Link.Spectral.LinkSpectralExponentExistence

/-! # The two remaining inputs for Theorem A from Simon data -/

namespace Schauder.Analyticity

open Set Metric
open scoped NNReal ENNReal

variable {d l k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 1500000 in
/-- From controlled annular coverage, the selected stationary slice supplies
the frozen profiles, the initial mixed control, and the geometric spine
traces. A uniform small-data factorial estimate on that same slice then
gives the local analytic cylindrical stratum. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_stationary_factorialBounds
    (chart : NormalizedLinkChart A k) (cover : AnnularChartCover A)
    (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1) (hs : 2 ≤ s) (hsl : l + 3 ≤ s + 2)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k) (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ)
    {σ τ : ℝ} (hσ : 0 < σ) (hσ₁ : σ ≤ 1) (hτ : 0 < τ) (hτ₂ : 2 * τ ≤ 1)
    (α : ℝ≥0) (hα : 0 < α) (hασ : (α : ℝ) ≤ σ)
    (hFactorial :
      let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
      ∀ (U : Set ↥(linkDegreeOneSubspace A k)) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ),
        IsOpen U → 0 ∈ U → v 0 = 0 → HasSimonGaugeModelGeometry A hsphere k n U v →
        ∀ (Cs Hs C₀ : ℕ → ℝ), (∀ j, 0 ≤ Cs j ∧ 0 ≤ Hs j ∧ 0 < C₀ j) →
        ∀ {C J D₀ r η μ : ℝ}, 0 ≤ C → 0 ≤ J → 0 ≤ D₀ → 0 < r → 0 < η → 0 < μ →
        ∃ ε₁ : ℝ, 0 < ε₁ ∧ ∀ {ε : ℝ} {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d}
          {b : Vec n → chart.domain} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
          {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
          0 ≤ ε → ε ≤ ε₁ → SimonData chart M Φ b σ τ K ε bounds →
          IsMultiplicityOneStationary (k + n) M → SimonLinkFamilyAgreement chart U v b τ →
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v r η y.val (q y) (χ y)) →
          (∀ j, FrozenSimonHolderEstimate A hsphere k j Φ q χ σ (Hs j * ε)) →
          ∀ P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε r C Cs q,
            (∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) → P.IsCanonicalAtScale μ →
            P.EmbeddedRegularSlice (annularChartCover A) J D₀ → P.SatisfiesModeBalances (annularChartCover A) hk →
            P.HasSmoothUnitFields → P.HasSpineTraces χ → P.HasUnitMixedControl s hs α (C₀ s * ε) →
            ∃ B L : ℝ, 0 ≤ B ∧ 1 ≤ L ∧ P.HasUnitFactorialMixedBound s α (1/2) B L) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ε : ℝ} {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain}, 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
      IsMultiplicityOneStationary (k + n) M → HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
      AnalyticCylindricalStratum chart M Φ b (τ/64) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨U,v,hU,hU₀,hv,hGeom,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,r,η,hr,hη,μ,hμ,
    εSlice,hεSlice,hSlice⟩ :=
    SimonData.exists_stationarySliceWithModeBalances_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨O,hO,hO₀,hdom,_,hmatch⟩ := hGeom.exists_open_height_eq_normalizedLinkChart chart
  obtain ⟨εFactor,hεFactor,hFactor⟩ :=
    hFactorial U v hU hU₀ hv hGeom Cs Hs C₀ hCs hC hJ hD hr hη hμ
  obtain ⟨εTrace,hεTrace,hTrace⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_unit_factorialBounds cover hsphere hs hsl
      hk hl hcone hint K hK hGeom hU hU₀ hv hO hO₀ hdom hmatch (Hs (l + 1)) (hCs (l + 1)).2.1
  refine ⟨min εSlice (min εFactor εTrace),lt_min hεSlice (lt_min hεFactor hεTrace),?_⟩
  intro ε M Φ b hε hsmall hSimon hM hCovered
  obtain ⟨hAgree,q,χ,hProfile,hFrozen,P,hGauge,hCanonical,hEmbed,hMode,hSmooth,hSpine,hMixed⟩ :=
    hSlice σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hSimon hCovered hM
  obtain ⟨B,L,hB,hL,hAll⟩ := hFactor hε (hsmall.trans ((min_le_right _ _).trans (min_le_left _ _)))
    hSimon hM hAgree hProfile hFrozen P hGauge hCanonical hEmbed hMode hSmooth hSpine (hMixed s hs α hασ)
  have hα₁ : α ≤ 1 := by exact_mod_cast hασ.trans hσ₁
  have hεTrace' : ε ≤ εTrace := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hProfile y).2.2.2.1 θ
  have h := hTrace hSimon hσ hτ hτ₂ hε hεTrace' hProfile hχ (hFrozen (l + 1))
    P (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) hα hα₁ hB hL hSpine hAll
  have hradius : min ((τ/16)*(1/2)) (τ/64) = τ/64 := by
    apply min_eq_right
    linarith only [hτ]
  simpa only [hradius] using h

set_option maxHeartbeats 2200000 in
/-- The two initial angular estimates on the same stationary slice imply the
physical factorial bound and the analytic cylindrical stratum. The excess
threshold is uniform in the radius of the covered Simon data. -/
theorem NormalizedLinkChart.exists_excess_threshold_analyticCylindricalStratum_of_covered_stationary
    {l m n : ℕ} {Γ : Set (Vec (l+1+m))} {A : LinkAtlas l Γ}
    (chart : NormalizedLinkChart A (l+1)) (hl : 0 < l) (hm : 0 < m) (hn : 0 < n)
    (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A (l+1))
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) {σ : ℝ} (hσ : 0 < σ) (hσ₁ : σ < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {τ ε : ℝ} {M : VarifoldMeasure (l+1+m+n)}
      {Φ : Vec n → Vec (l+1+m)} {b : Vec n → chart.domain},
      0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
      IsMultiplicityOneStationary (l+1+n) M → HasCoveredSimonAnnuli chart M Φ b bounds σ τ ε →
      AnalyticCylindricalStratum chart M Φ b (τ/64) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hsphere (ξ : Γ) : ‖ξ.val‖ = 1 := mem_sphere_zero_iff_norm.mp (hc.1.2.1 ξ.property)
  obtain ⟨αsp, hsp⟩ := exists_spectral_exponent_of_minimal_cone_link (k := l+1) (m := m)
    A (by omega) hm hc
  have hαsp : 0 < αsp := hsp.1.1
  have hmin : 0 < min σ αsp := lt_min hσ hαsp
  let α : ℝ≥0 := ⟨min σ αsp / 2, (half_pos hmin).le⟩
  have hαreal : 0 < (α : ℝ) := half_pos hmin
  have hα : 0 < α := by exact_mod_cast hαreal
  have hαlt : (α : ℝ) < min σ αsp := half_lt_self hmin
  have hασ : (α : ℝ) ≤ σ := hαlt.le.trans (min_le_left _ _)
  have hα₁ : α ≤ 1 := by exact_mod_cast hασ.trans hσ₁.le
  have hs : (l : ℝ) / 2 + 2 < ((l+3 : ℕ) : ℝ) := by
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) l]
  obtain ⟨U, v, hU, hU₀, hv, hGeom, Cs, Hs, C₀, hCs, C, J, D₀, hC, hJ, hD,
    r, η, hr, hη, μ, hμ, εSlice, hεSlice, hSlice⟩ :=
    SimonData.exists_stationarySliceWithModeBalances_of_coveredAnnuli chart n hsphere rfl hl hc hint K hK bounds
  obtain ⟨O, hO, hO₀, hdom, _, hmatch⟩ := hGeom.exists_open_height_eq_normalizedLinkChart chart
  obtain ⟨δ, L, hδ, hL, hFactor⟩ := hGeom.exists_stationaryPhysicalFactorialBound (s := l)
    hU hU₀ hv chart (annularChartCover A) hl hm hn hc hint hs σ αsp hσ hσ₁ hsp α hα hαlt
  obtain ⟨εTrace, hεTrace, hTrace⟩ :=
    chart.exists_excess_threshold_analyticCylindricalStratum_of_unit_factorialBounds
      (annularChartCover A) hsphere (s := l+3) (by omega) (by omega) rfl hl hc hint K hK
      hGeom hU hU₀ hv hO hO₀ hdom hmatch (Hs (l+1)) (hCs (l+1)).2.1
  let Cmix := max (C₀ (l+3)) (C₀ ((l+3)+2))
  have hCmix : 0 < Cmix := lt_of_lt_of_le (hCs (l+3)).2.2 (le_max_left _ _)
  have hδreal : 0 < (δ : ℝ) := by exact_mod_cast hδ
  let εFactor := (δ : ℝ) / (2 * Cmix)
  have hεFactor : 0 < εFactor := div_pos hδreal (by positivity)
  refine ⟨min εSlice (min εFactor εTrace), lt_min hεSlice (lt_min hεFactor hεTrace), ?_⟩
  intro τ ε M Φ b hτ hτ₂ hε hsmall hSimon hM hCovered
  obtain ⟨hAgree, q, χ, hProfile, hFrozen, P, hGauge, hCanonical, hEmbed, hMode,
    hSmooth, hSpine, hMixed⟩ :=
    hSlice σ τ ε M Φ b hσ hσ₁.le hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hSimon hCovered hM
  have hbound (j : ℕ) (hj : C₀ j ≤ Cmix) : ENNReal.ofReal (C₀ j * ε) < (δ : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    apply (ENNReal.ofReal_lt_ofReal_iff hδreal).2
    have hεle : ε ≤ εFactor := hsmall.trans ((min_le_right _ _).trans (min_le_left _ _))
    have heq : Cmix * εFactor = (δ : ℝ) / 2 := by
      dsimp only [εFactor]
      field_simp [hCmix.ne']
    calc
      C₀ j * ε ≤ Cmix * ε := mul_le_mul_of_nonneg_right hj hε
      _ ≤ Cmix * εFactor := mul_le_mul_of_nonneg_left hεle hCmix.le
      _ < (δ : ℝ) := by rw [heq]; exact half_lt_self hδreal
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hProfile y).2.2.2.1 θ
  have hAll := hFactor hEmbed hM hτ hGauge hχ
    (mul_nonneg (hCs (l+3)).2.2.le hε) (mul_nonneg (hCs ((l+3)+2)).2.2.le hε)
    (hMixed (l+3) (by omega) α hασ) (hMixed ((l+3)+2) (by omega) α hασ)
    (hbound (l+3) (le_max_left _ _)) (hbound ((l+3)+2) (le_max_right _ _))
  have hB : 0 ≤ (((l+1+m : ℕ) : ℝ)+10) * (C₀ (l+3) * ε + C₀ ((l+3)+2) * ε) := by
    have h₁ := mul_nonneg (hCs (l+3)).2.2.le hε
    have h₂ := mul_nonneg (hCs ((l+3)+2)).2.2.le hε
    positivity
  have hεTrace' : ε ≤ εTrace := hsmall.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h := hTrace hSimon hσ hτ hτ₂ hε hεTrace' hProfile hχ (hFrozen (l+1))
    P (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hα hα₁ hB hL hSpine hAll
  have hradius : min ((τ/16)*(1/2)) (τ/64) = τ/64 := by
    apply min_eq_right
    linarith only [hτ]
  simpa only [hradius] using h

end Schauder.Analyticity
