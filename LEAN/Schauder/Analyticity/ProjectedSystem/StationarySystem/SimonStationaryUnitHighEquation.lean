import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.SimonStationaryWeakLowModeEquations
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPhysicalBounds
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighEquation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighPhysicalBalanceDilation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonStationaryHighPhysicalBalance

/-! # The signed high equation on the canonical unit stationary slice -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The high block of Proposition 2.9 on the same unit trial as the two weak
low-mode equations. The signed source lies in the intrinsic high Sobolev
space and retains its physical pairing and quadratic Hölder bound.
The angular Jacobi graph expresses the classical high equation at order
`s` and every positive radius, in the form used by Proposition 2.10. -/
theorem HasSimonGaugeModelGeometry.exists_stationarySlice_unitHighEquation
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hl : 0 < l) (hc : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ C_H δ : ℝ≥0, 0 < C_H ∧ 0 < δ ∧
      ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A k)}
        {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice D J L →
        IsMultiplicityOneStationary (k+n) M → 0 < τ →
        (∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) →
        ∀ {α : ℝ≥0} {B : ℝ} (hs₂ : 2 ≤ s),
          P.HasUnitMixedControl s hs₂ α B → ENNReal.ofReal B < (δ : ℝ≥0∞) →
          ∃ (T : SimonWeakTranslationTrial A k n s 1) (Q_H : Point n → LinkSobolev A s),
            T.center = P.unitCenter ∧ T.label = P.unitLabel ∧
            T.height = (fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p)) ∧
            EqOn (T.physicalHeight hs hm)
              (fun p => (τ/16)⁻¹ • P.height (spineRescale 0 (τ/16) p)) (cylinder n 1) ∧
            T.mixedSeminorm α ≤ ENNReal.ofReal B ∧
            translation_weak k P.unitCenter
              (simonTranslationSource A hs D v hk hl hc P.unitCenter P.unitLabel
                (T.physicalHeight hs hm)) ∧
            degree_one_weak k P.unitLabel
              (simonDegreeOneSource A hs D v hk P.unitCenter P.unitLabel
                (T.physicalHeight hs hm)) ∧
            cylHolder α 1 Q_H ≤ (C_H : ℝ≥0∞) * (T.mixedSeminorm α)^2 ∧
            ∀ p ∈ cylinder n 1, is_high_link_section A k (Q_H p) ∧
              T.IsPhysicalHighSource hs D v hk hm p (lowerLinkJet A (Nat.zero_le s) (Q_H p)) ∧
              ∃ u : LinkSobolev A (s + 2),
                agrees_at_lower_order A (Nat.le_add_right s 2) u (T.divided p) ∧
                has_jacobi_value A 0 (by omega : 2 ≤ s + 2) u
                  (p.1 • translationOp k T.height p - Q_H p) := by
  have hk₂ : 2 ≤ k := by omega
  obtain ⟨δ₀, hδ₀, hLow⟩ :=
    hg.exists_stationarySlice_unitWeakLowModeEquations chart D hU h₀ hv hk hl hc hint hm
  obtain ⟨Q, C_H, δ_H, hC_H, hδ_H, hQ, _⟩ :=
    hg.exists_weakHighSource_quadratic_and_difference chart D hU h₀ hv hk₂ hk hc.1 hint hm
  refine ⟨C_H, min δ₀ δ_H, hC_H, lt_min hδ₀ hδ_H, ?_⟩
  intro M Φ b bounds σ τ ε R C Cs q P J L E hM hτ hb α B hs₂ hControl hSmall
  have hSmall₀ : ENNReal.ofReal B < (δ₀ : ℝ≥0∞) :=
    hSmall.trans_le (ENNReal.coe_le_coe.mpr (min_le_left _ _))
  obtain ⟨T, ha, hbT, hHeight, hPhysical, hMixed, hWeak₀, hWeak₁⟩ :=
    hLow E hM hτ hb hs₂ hControl hSmall₀
  have hSmall_H : T.mixedSeminorm α < (δ_H : ℝ≥0∞) :=
    (hMixed.trans_lt hSmall).trans_le (ENNReal.coe_le_coe.mpr (min_le_right _ _))
  obtain ⟨hQPhysical, hQSize⟩ := hQ α T hSmall_H
  refine ⟨T, Q T, ha, hbT, hHeight, hPhysical, hMixed, hWeak₀, hWeak₁, hQSize, ?_⟩
  intro p hp
  obtain ⟨hQHigh, hQSource⟩ := hQPhysical p hp
  refine ⟨hQHigh, hQSource, ?_⟩
  have hstationary (η : SmoothNormalSection A)
      (hη : is_high_link_section A k (smoothLinkSobolev A hs 0 η)) :
      T.highEulerTested hs D v hk hm p η = 0 := by
    let ρ := τ / 16
    let S := spineRescale (0 : Vec n) ρ
    have hρ : 0 < ρ := div_pos hτ (by norm_num)
    have hS : S p ∈ cylinder n ρ := mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
    let c : SimonAnnularCenter n τ :=
      ⟨S p, hS.1, ball_subset_ball (by dsimp only [ρ]; linarith only [hτ]) hS.2⟩
    have hGerm : T.physicalHeight hs hm =ᶠ[𝓝 p] (fun y => ρ⁻¹ • P.height (S y)) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp) hPhysical
    have hDilation : ρ^(k-2) * simonPhysicalTestedBalance A D v hk
        T.center T.label (T.physicalHeight hs hm) 0 0 (simonJacobiFixedField A η) p = 0 := by
      rw [simonPhysicalTestedBalance_congr_germ D hk (Filter.EventuallyEq.rfl)
        (Filter.EventuallyEq.rfl) hGerm 0 0 (simonJacobiFixedField A η), ha, hbT]
      exact (simonPhysicalTestedBalance_spineRescale_high A D v hk hk₂
        (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height 0 hρ.ne'
        (simonJacobiFixedField A η) p).trans
          (E.physicalTestedHighHeightBalance_eq_zero hM hk hU hg hb η hη c)
    have hZero := (mul_eq_zero.mp hDilation).resolve_left (pow_ne_zero _ hρ.ne')
    simp only [SimonWeakTranslationTrial.highEulerTested, hZero, zero_div]
  exact T.exists_highJacobiLift_of_stationary hs D v hk hm hs₂ hc.1 hp hQSource hstationary

end
end Schauder.Analyticity
