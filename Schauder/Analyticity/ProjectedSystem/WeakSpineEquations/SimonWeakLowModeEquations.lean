import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationBounds
import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneBounds
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.StationaryLowModeWeakFromMixed

/-! # The weak translation and degree-one equations across the spine -/

namespace Schauder.Analyticity

open Module Set
open scoped ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- On the unit cylinder, small weak mixed-space triples satisfying the
physical low-mode balances obey the manuscript's even-test identities across
the spine. The two sources are computed from the same triple. -/
theorem HasSimonGaugeModelGeometry.exists_weakLowModeEquations
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (hl : 0 < l) (hc : is_minimal_cone_link A)
    (hint : DegreeOneIntegrable A k)
    (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ)) :
    ∃ δ : ℝ≥0, 0 < δ ∧ ∀ (α : ℝ≥0) (T : SimonWeakTranslationTrial A k n s 1),
      T.mixedSeminorm α < (δ : ℝ≥0∞) → cylSup 1 T.center < ⊤ →
      (∀ p ∈ cylinder n 1, ∀ w,
        simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
          w 0 0 p = 0) →
      (∀ p ∈ cylinder n 1, ∀ u,
        simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
          0 u 0 p = 0) →
      translation_weak k T.center
          (simonTranslationSource A hs D v hk hl hc T.center T.label (T.physicalHeight hs hm)) ∧
      degree_one_weak k T.label
          (simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs hm)) := by
  have hk₂ : 2 ≤ k := by omega
  obtain ⟨C₀,δ₀,_,hδ₀,hQ₀⟩ :=
    hg.exists_weakTranslationSource_quadratic_and_difference hU h₀ hv chart D hk hl hc hint hm
  obtain ⟨C₁,δ₁,_,hδ₁,hQ₁⟩ :=
    hg.exists_weakDegreeOneSource_quadratic_and_difference chart D hU h₀ hv hk₂ hk hc.1 hint hm
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, ?_⟩
  intro α T hSmall hAnchor hTranslation hDegreeOne
  have h₀small : T.mixedSeminorm α < (δ₀ : ℝ≥0∞) :=
    hSmall.trans_le (ENNReal.coe_le_coe.mpr (min_le_left _ _))
  have h₁small : T.mixedSeminorm α < (δ₁ : ℝ≥0∞) :=
    hSmall.trans_le (ENNReal.coe_le_coe.mpr (min_le_right _ _))
  have hX : T.mixedSeminorm α < ⊤ := h₀small.trans ENNReal.coe_lt_top
  let Q₀ := simonTranslationSource A hs D v hk hl hc T.center T.label (T.physicalHeight hs hm)
  let Q₁ := simonDegreeOneSource A hs D v hk T.center T.label (T.physicalHeight hs hm)
  have hXsq : (T.mixedSeminorm α)^2 < ⊤ := by
    rw [pow_two]
    exact ENNReal.mul_lt_top hX hX
  have hQ₀fin : cylHolder α 1 Q₀ < ⊤ :=
    (hQ₀ α T T h₀small h₀small).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hXsq)
  have hQ₁fin : cylHolder α 1 Q₁ < ⊤ :=
    (hQ₁ α T T h₁small h₁small).1.trans_lt
      (ENNReal.mul_lt_top ENNReal.coe_lt_top hXsq)
  have hZero : cylHolder α 1 (fun _ : Point n => (0 : LinkSobolev A s)) = 0 := by
    simp [cylHolder, cylSup]
  have hY : cylMinimalYOn A k α 1 (cylinder n 1) (fun _ => (0 : LinkSobolev A s)) Q₀ Q₁ < ⊤ := by
    simpa only [cylMinimalYOn, cylScaledHolderOn_one_cylinder, hZero, zero_add]
      using ENNReal.add_lt_top.mpr ⟨hQ₀fin, hQ₁fin⟩
  refine lowMode_weak_of_cylMinimalXYOn A hk₂ α hX hY hAnchor T.contDiffOn_center
    T.contDiffOn_label ?_ ?_
  · intro p hp
    simp only [simonTranslationSource, hTranslation p hp, zero_div, simonJacobiCurrentVector,
      zero_smul, Finset.sum_const_zero, map_zero, sub_zero, inv_smul_smul₀ hp.1.1.ne']
  · intro p hp
    simp only [simonDegreeOneSource, simonDegreeOneEuler, simonJacobiCurrentVector,
      hDegreeOne p hp, zero_div, zero_smul, Finset.sum_const_zero, sub_zero,
      inv_smul_smul₀ (pow_ne_zero 2 hp.1.1.ne')]

end
end Schauder.Analyticity
