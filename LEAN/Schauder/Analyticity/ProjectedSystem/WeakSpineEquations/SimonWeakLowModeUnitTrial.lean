import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialHighProjection
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonUnitHighSobolevSmoothness
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet

/-! # The canonical Simon unit slice as a weak mixed trial -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

private theorem SimonPhysicalSlice.weakTranslationFieldRep_sobolevHeight
    (P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {s : ℕ} (hm : (finrank ℝ (Vec l) : ℝ) < 2 * ((s : ℝ) - 2))
    {p : Point n} (hp : p ∈ cylinder n (τ/16)) :
    weakTranslationFieldRep hs hm (P.sobolevHeight s p) = P.height p := by
  let S := cylinder n (τ/16)
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hbase : ContDiffOn ℝ ∞ P.dividedHeight S := by
    intro x hx
    exact (contDiffAt_fst.inv hx.1.1.ne').contDiffWithinAt.smul
      ((P.height_smooth.mono (cylinder_subset_simonAnnularBaseBalls hτ)) x hx)
  have hnormal (x : Point n) (hx : x ∈ S) (θ : Γ) :
      P.dividedHeight x θ ∈ sphericalNormalFiber Γ θ :=
    (P.dividedHeight_normalized ⟨x, hx.1, ball_subset_ball (by linarith only [hτ]) hx.2⟩).1 θ
  have hjoint (i : Fin A.count) := (P.dividedHeight_chart_smooth i).mono
    (prod_mono (cylinder_subset_simonAnnularBaseBalls hτ) (Subset.rfl : (A.param i).source ⊆ _))
  have hreal := ((annularChartCover A).realizesContinuousPhysicalAngularJet_of_jointSmooth hs hS
    hbase hnormal hjoint s 0).1 p hp
  obtain ⟨u, hu, he⟩ := hreal 0
  have he' : physicalAngularSobolevSection A hs s P.dividedHeight p = smoothLinkSobolev A hs s u := he
  have hrep : weakTranslationFieldRep hs hm (smoothLinkSobolev A hs s u) = P.dividedHeight p := by
    ext θ : 1
    rw [weakTranslationFieldRep_smooth]
    simpa only [weightedAngularHeightJet_zero, ContinuousMap.zero_apply, sub_zero] using hu θ
  rw [SimonPhysicalSlice.sobolevHeight, he', map_smul, hrep, SimonPhysicalSlice.dividedHeight,
    smul_inv_smul₀ hp.1.1.ne']

/-- The unit Sobolev fields of the canonical slice form a weak mixed trial
with the same mixed norm and anchors. Its continuous high height is exactly
the physical height after dilation. -/
theorem SimonPhysicalSlice.exists_unitWeakMixedTrial
    (P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) {s : ℕ} (hs₂ : 2 ≤ s) (hm : (finrank ℝ (Vec l) : ℝ) / 2 + 2 < (s : ℝ))
    {α : ℝ≥0} {B : ℝ} (hX : P.HasUnitMixedControl s hs₂ α B) :
    ∃ T : SimonWeakTranslationTrial A k n s 1,
      T.center = P.unitCenter ∧ T.label = P.unitLabel ∧
      T.height = (fun p => (τ/16)⁻¹ • P.sobolevHeight s (spineRescale 0 (τ/16) p)) ∧
      EqOn (T.physicalHeight hs hm) (fun p => (τ/16)⁻¹ • P.height (spineRescale 0 (τ/16) p))
        (cylinder n 1) ∧
      T.mixedSeminorm α + (cylSup 1 T.height + cylSup 1 T.center +
        cylSup 1 (fun p => p.1 • T.label p)) ≤ ENNReal.ofReal B := by
  let ρ := τ/16
  let ZH := fun p => ρ⁻¹ • P.sobolevHeight s (spineRescale 0 ρ p)
  obtain ⟨hhigh, U, W, H, hblocks, hbound⟩ := hX
  have hz : ContDiffOn ℝ 2 ZH (cylinder n 1) := by
    have hd : ContDiffOn ℝ 2 (P.unitDividedSobolevHeight s) (cylinder n 1) :=
      (P.unitDividedSobolevHeight_contDiffOn_of_physicalSlice hτ s le_rfl).of_le (by simp)
    refine (contDiff_fst.contDiffOn.smul hd).congr fun p hp => ?_
    change ZH p = p.1 • p.1⁻¹ • ZH p
    rw [smul_inv_smul₀ hp.1.1.ne']
  have hsub : cylinder n 1 ⊆ cylinder n (17/16) := by
    intro p hp
    exact ⟨⟨hp.1.1, hp.1.2.trans_le (by norm_num)⟩, ball_subset_ball (by norm_num) hp.2⟩
  obtain ⟨_, ha, hb⟩ := P.unitFields_contDiffOn hτ
  let T : SimonWeakTranslationTrial A k n s 1 :=
    { height := ZH
      center := P.unitCenter
      label := P.unitLabel
      angularGradient := U
      mixedHessian := W
      angularHessian := H
      high := hhigh
      weakHeight := by
        let : CompleteSpace (LinkSobolev A s) := isClosed_closure.completeSpace_coe
        exact hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr hz
      weakCenter := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr ((ha.mono hsub).of_le (by simp))
      weakLabel := hasContinuousWeakBaseTwoJet_iff_contDiffOn.mpr ((hb.mono hsub).of_le (by simp))
      blocks := fun _ p hp => hblocks p hp }
  refine ⟨T, rfl, rfl, rfl, ?_, hbound⟩
  intro p hp
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hmem : spineRescale (0 : Vec n) ρ p ∈ cylinder n ρ :=
    mapsTo_spineRescale_cylinder 0 hρ (by simp) hp
  have hms : (finrank ℝ (Vec l) : ℝ) < 2 * ((s : ℝ) - 2) := by linarith only [hm]
  change weakTranslationFieldRep hs hms (ρ⁻¹ • P.sobolevHeight s (spineRescale 0 ρ p)) = _
  rw [map_smul, P.weakTranslationFieldRep_sobolevHeight hτ hms hmem]

end Schauder.Analyticity
