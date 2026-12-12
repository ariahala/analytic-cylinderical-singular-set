import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialFactorialRecurrence
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialExactHessian

/-! # The factorial mixed bound with the prescribed physical angular Hessian -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped ENNReal NNReal ContDiff
noncomputable section
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 2200
set_option maxHeartbeats 2000000

/-- Order-zero mixed estimates at two angular Sobolev orders suffice to bound
all tangential derivatives with the exact angular Hessian of the Simon chart. -/
theorem HasSimonGaugeModelGeometry.exists_stationaryPhysicalFactorialBound
    {l m n s : ℕ} {Γ : Set (Vec (l+1+m))} {A : LinkAtlas l Γ} [CompactSpace Γ]
    {sphere : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A (l+1))}
    {v : linkDegreeOneSubspace A (l+1) → NormalSection Γ}
    (hg : HasSimonGaugeModelGeometry A sphere (l+1) n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A (l+1)) (cover : AnnularChartCover A)
    (hl : 0 < l) (hm : 0 < m) (hn : 0 < n) (hc : is_minimal_cone_link A) (hint : DegreeOneIntegrable A (l+1))
    (hs : (l:ℝ)/2+2 < ((s+3:ℕ):ℝ)) (σ αsp : ℝ) (hσ₀ : 0 < σ) (hσ₁ : σ < 1)
    (hsp : is_spectral_exponent A (l+1) αsp) (α : ℝ≥0) (hα : 0 < α) (hαsp : (α:ℝ) < min σ αsp) :
    ∃ (δ : ℝ≥0) (Lfac : ℝ), 0 < δ ∧ 1 ≤ Lfac ∧
      ∀ {M : VarifoldMeasure (l+1+m+n)} {Φ : Vec n → Vec (l+1+m)} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {τ ε R C₀ : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A (l+1))}
        {P : SimonPhysicalSlice chart sphere M Φ b v bounds σ τ ε R C₀ Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice cover J L →
        IsMultiplicityOneStationary (l+1+n) M → 0 < τ →
        (∀ a : SimonAnnularCenter n τ, (P.gauge a.val).2 ∈ U) →
        ∀ {χ : ball (0 : Vec n) τ → SmoothNormalSection A}, (∀ y θ, ((χ y).val θ).val = (q y).normal θ) →
        ∀ {B B₂ : ℝ}, 0 ≤ B → 0 ≤ B₂ →
          P.HasUnitMixedControl (s+3) (by omega) α B → P.HasUnitMixedControl ((s+3)+2) (by omega) α B₂ →
          ENNReal.ofReal B < (δ:ℝ≥0∞) → ENNReal.ofReal B₂ < (δ:ℝ≥0∞) →
          P.HasUnitFactorialMixedBound (s+3) α (1/2) ((((l+1+m:ℕ):ℝ)+10)*(B+B₂)) Lfac := by
  have hs' : (l:ℝ)/2+2 < (((s+2)+3:ℕ):ℝ) := by push_cast at hs ⊢; linarith
  obtain ⟨δ,_,_,_,_,L,hδ,_,_,_,hL,low⟩ :=
    hg.exists_stationaryTangentialFactorialRecurrence hU h₀ hv chart cover hl hm hn hc hint hs σ αsp hσ₀ hσ₁ hsp α hα hαsp
  obtain ⟨δ₂,_,_,_,_,L₂,hδ₂,_,_,_,hL₂,high⟩ :=
    hg.exists_stationaryTangentialFactorialRecurrence hU h₀ hv chart cover hl hm hn hc hint hs' σ αsp hσ₀ hσ₁ hsp α hα hαsp
  refine ⟨min δ δ₂,max (max 1 L) L₂,lt_min hδ hδ₂,
    (le_max_left (1:ℝ) L).trans (le_max_left _ _),?_⟩
  intro M Φ b bounds τ ε R C₀ Cs q P J L₀ E hM hτ hb χ hχ B B₂ hB hB₂ hCtrl hCtrl₂ hδB hδB₂
  obtain ⟨T,f,_,hc₀,hl₀,hh₀,_,_,words,_,hN⟩ :=
    low E hM hτ hb hB hCtrl (hδB.trans_le (ENNReal.coe_le_coe.mpr (min_le_left _ _)))
  obtain ⟨T₂,_,hcan₂,hc₂,hl₂,hh₂,_,_,_,_,hN₂⟩ :=
    high E hM hτ hb hB₂ hCtrl₂ (hδB₂.trans_le (ENNReal.coe_le_coe.mpr (min_le_right _ _)))
  have hN' (p : ℕ) : T.tangentialCoefficient α p (1/2) ≤
      ENNReal.ofReal (B*(max 1 L)^p*(p.factorial:ℝ)) :=
    (hN p).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hL.le (le_max_right (1:ℝ) L) p) hB)
      (Nat.cast_nonneg _)))
  exact P.hasUnitFactorialMixedBound_of_stationaryTangentialCoefficients hτ hχ (by omega)
    (by norm_num : (1/2:ℝ) ≤ 1) T T₂ hc₀ hl₀ hh₀ hcan₂ hc₂ hl₂ hh₂
    (fun m j => words m le_rfl (by norm_num : (1/2:ℝ) < 1) j) hB hB₂ (hL.le.trans (le_max_right _ _)) hL₂.le hN' hN₂

end
end Schauder.Analyticity
