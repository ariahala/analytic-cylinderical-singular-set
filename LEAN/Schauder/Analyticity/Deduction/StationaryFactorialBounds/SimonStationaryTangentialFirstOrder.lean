import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialRecurrence
import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonStationaryTangentialSystemSource

/-! # The first signed recurrence for the unit fields of a stationary slice -/

namespace Schauder.Analyticity
open Set Metric Module
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

local instance stationaryFirstOrderArgumentGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationaryFirstOrderArgumentSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

/-- For the unit fields of an embedded stationary slice, the coefficient of
the outer difference is proportional to the initial mixed size. Both
localization constants are uniform over the slices. -/
theorem HasSimonGaugeModelGeometry.exists_stationaryNestedDifferenceBound
    {m : ℕ} {Γ : Set (Vec (l+1+m))} {A : LinkAtlas l Γ} [CompactSpace Γ]
    {sphere : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A (l+1))}
    {v : linkDegreeOneSubspace A (l+1) → NormalSection Γ}
    (hg : HasSimonGaugeModelGeometry A sphere (l+1) n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A (l+1)) (D : AnnularChartCover A)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A (l+1))
    (hs : (l:ℝ)/2+2 < ((s+3:ℕ):ℝ)) (σ αsp : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hsp : is_spectral_exponent A (l+1) αsp) (α : ℝ≥0) (hα : 0 < α) (hαsp : (α:ℝ) < min σ αsp) :
    ∃ (δ : ℝ≥0) (c P₀ : ℝ), 0 < δ ∧ 0 ≤ c ∧ 0 ≤ P₀ ∧
      ∀ {M : VarifoldMeasure (l+1+m+n)} {Φ : Vec n → Vec (l+1+m)} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {τ ε R C : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A (l+1))}
        {P : SimonPhysicalSlice chart sphere M Φ b v bounds σ τ ε R C Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice D J L →
        IsMultiplicityOneStationary (l+1+n) M → 0 < τ →
        (∀ a : SimonAnnularCenter n τ, (P.gauge a.val).2 ∈ U) →
        ∀ {B : ℝ}, 0 ≤ B → P.HasUnitMixedControl (s+3) (by omega) α B →
        ENNReal.ofReal B < (δ:ℝ≥0∞) → c*B ≤ 1/4 →
        ∃ T : SimonWeakTranslationTrial A (l+1) n (s+3) 1,
          T.HasCanonicalAngular ∧ T.center = P.unitCenter ∧ T.label = P.unitLabel ∧
          T.height = (fun p => (τ/16)⁻¹ • P.sobolevHeight (s+3) (spineRescale 0 (τ/16) p)) ∧
          T.HasNestedDifferenceBound α (c*B) (P₀*B) := by
  obtain ⟨C,hC⟩ := exists_controlsTangentialDifferences l m n (s+3) hl hm hn hs Γ σ hσ₀ hσ₁ α hα
  have hdim : (finrank ℝ (Vec l):ℝ)/2+2 < ((s+3:ℕ):ℝ) := by simpa [Vec] using hs
  obtain ⟨F,δ,K,hδ,hK,_,_,_,hphys⟩ := hg.exists_unitStationaryMixedSystem hU h₀ hv chart D rfl hl hc hint hdim
  refine ⟨δ,(C:ℝ)*K,2+(C:ℝ),hδ,mul_nonneg C.coe_nonneg hK.le,by positivity,?_⟩
  intro M Φ b bounds τ ε R C₀ Cs q P J L hE hM hτ hb B hB hControl hlim hsmall
  obtain ⟨T,hcan,ha,hb',hh,_,hBound,_,hSys,hY,hDiff⟩ := hphys hE hM hτ hb hα hControl hlim
  have hX : T.mixedSeminorm α ≤ ENNReal.ofReal B := le_self_add.trans hBound
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hX).trans_eq (ENNReal.toReal_ofReal hB)
  have hloc : ControlsTangentialDifferences A (l+1) n (s+3) α C := hC A hc αsp hsp hαsp
  have res := hloc.nested_of_source T hcan sphere _ _ _ hSys
    (hY.trans_lt ENNReal.ofReal_lt_top) hX hB (mul_nonneg hK.le hB) (le_refl 0)
    (by simpa only [mul_assoc] using hsmall) (by
      intro j t _ I hfit e
      refine (hDiff t e hfit).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg hK.le ENNReal.toReal_nonneg),ENNReal.ofReal_zero,add_zero]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hreal hK.le))
        (ENNReal.ofReal_toReal_le.trans (T.cylHolder_diffQuot_mixedArguments_le sphere α t e hfit)))
  refine ⟨T,hcan,ha,hb',hh,?_⟩
  convert res using 1 <;> ring

end
end Schauder.Analyticity
