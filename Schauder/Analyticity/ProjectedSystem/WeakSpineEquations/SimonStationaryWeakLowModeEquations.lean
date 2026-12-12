import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.SimonWeakLowModeEquations
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.SimonWeakLowModeUnitTrial
import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonLowPhysicalBalanceDilation
import Schauder.Analyticity.ProjectedSystem.StationarySystem.SimonLowPhysicalBalanceLocality

/-! # The weak low-mode equations for the canonical stationary slice -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {chart : NormalizedLinkChart A k}

/-- The stationary physical slice satisfies the translation and degree-one
weak equations on the unit cylinder after the canonical dilation. The
smallness threshold is common to the two sources and independent of the
slice, dilation radius, and Hölder exponent. -/
theorem HasSimonGaugeModelGeometry.exists_stationarySlice_unitWeakLowModeEquations
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hl : 0 < l) (hc : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ δ : ℝ≥0, 0 < δ ∧
      ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
        {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
        {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ (linkDegreeOneSubspace A k)}
        {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
        {J L : ℝ}, P.EmbeddedRegularSlice D J L →
        IsMultiplicityOneStationary (k+n) M → 0 < τ →
        (∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U) →
        ∀ {α : ℝ≥0} {B : ℝ} (hs₂ : 2 ≤ s),
          P.HasUnitMixedControl s hs₂ α B → ENNReal.ofReal B < (δ : ℝ≥0∞) →
          ∃ T : SimonWeakTranslationTrial A k n s 1,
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
                (T.physicalHeight hs hm)) := by
  obtain ⟨δ, hδ, hWeak⟩ := hg.exists_weakLowModeEquations chart D hU h₀ hv hk hl hc hint hm
  refine ⟨δ, hδ, ?_⟩
  intro M Φ b bounds σ τ ε R C Cs q P J L E hM hτ hb α B hs₂ hControl hSmall
  obtain ⟨T, ha, hbT, hHeight, hPhysical, hBound⟩ :=
    P.exists_unitWeakMixedTrial hτ hs₂ hm hControl
  have hMixed : T.mixedSeminorm α ≤ ENNReal.ofReal B := le_self_add.trans hBound
  have hAnchor : cylSup 1 T.center < ⊤ := by
    obtain ⟨_, hAnchors⟩ := ENNReal.add_lt_top.mp (hBound.trans_lt ENNReal.ofReal_lt_top)
    exact (ENNReal.add_lt_top.mp (ENNReal.add_lt_top.mp hAnchors).1).2
  let ρ := τ / 16
  let S := spineRescale (0 : Vec n) ρ
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hCenter (p : Point n) (hp : p ∈ cylinder n 1) :
      S p ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ := by
    have h : S p ∈ cylinder n ρ := mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
    exact ⟨h.1, ball_subset_ball (by dsimp only [ρ]; linarith only [hτ]) h.2⟩
  have hBalance (p : Point n) (hp : p ∈ cylinder n 1) (w : Vec d)
      (u : linkDegreeOneSubspace A k) :
      ρ^(k-1) * simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
        w u 0 p =
      simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1) (fun y => (P.gauge y).2)
        P.height (ρ • w) u 0 (S p) := by
    have hGerm : T.physicalHeight hs hm =ᶠ[𝓝 p] (fun y => ρ⁻¹ • P.height (S y)) :=
      Filter.mem_of_superset ((isOpen_Ioo.prod isOpen_ball).mem_nhds hp) hPhysical
    rw [simonPhysicalTestedBalance_congr_germ D hk (Filter.EventuallyEq.rfl)
      (Filter.EventuallyEq.rfl) hGerm w u 0, ha, hbT]
    exact simonPhysicalTestedBalance_spineRescale_low A D v hk
      (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height 0 hρ.ne' w u p
  have hTranslation (p : Point n) (hp : p ∈ cylinder n 1) (w : Vec d) :
      simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
        w 0 0 p = 0 := by
    let c : SimonAnnularCenter n τ := ⟨S p, hCenter p hp⟩
    have hz := E.physicalTestedTranslationBalance_eq_scaled_intrinsicTranslationCurrent
      hk hl hU hg hb c (ρ • w)
    rw [E.scaled_intrinsicTranslationCurrent_eq_zero hM hk (ρ • w) hU hg c (hb c)] at hz
    have hphys := (div_eq_iff (pow_ne_zero _ c.property.1.1.ne')).mp hz
    have hzero := (hBalance p hp w 0).trans (hphys.trans (zero_mul _))
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hρ.ne')
  have hDegreeOne (p : Point n) (hp : p ∈ cylinder n 1) (u : linkDegreeOneSubspace A k) :
      simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
        0 u 0 p = 0 := by
    let c : SimonAnnularCenter n τ := ⟨S p, hCenter p hp⟩
    have hz := E.physicalTestedDegreeOneBalance_eq_scaled_intrinsicDegreeOneBalance
      hk hU hg hb c u
    rw [E.scaled_intrinsicDegreeOneCurrent_eq_source hM hk hU hg hb c u, sub_self] at hz
    have hphys := (div_eq_iff (pow_ne_zero _ c.property.1.1.ne')).mp hz
    have hz' := hBalance p hp 0 u
    rw [smul_zero] at hz'
    have hzero := hz'.trans (hphys.trans (zero_mul _))
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hρ.ne')
  refine ⟨T, ha, hbT, hHeight, hPhysical, hMixed, ?_⟩
  simpa only [ha, hbT] using hWeak α T (hMixed.trans_lt hSmall) hAnchor hTranslation hDegreeOne

end
end Schauder.Analyticity
