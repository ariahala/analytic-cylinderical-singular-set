import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevAssembly
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation

/-! # Identifying the Sobolev remainder by its physical high test pairings -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal InnerProductSpace NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The tested sum of the three normalized Euler remainders in the fixed
smooth chart partition. The signed source is the negative of this moment. -/
def simonHighCombinedChartMoment (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (η : SmoothNormalSection A) : ℝ :=
  letI := A.chartedSpace
  ∑ i, ∫ x in ball (D.center i) (D.radius i),
    D.angularAdjointPartition i (A.param (D.index i) x) *
      ⟪simonHighCombinedChartRemainder v hk a b H p (D.index i) x,
        (η.val (A.param (D.index i) x)).val⟫_ℝ

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option cleanup.letToHave false in
/-- Equality of the physical Euler Taylor moment and the combined chart
moment identifies the intrinsic representative with the signed geometric
source. The norm and the smallness threshold are uniform in the radius. -/
theorem HasSimonGaugeModelGeometry.exists_highSourceSobolev_mixedBounds_and_difference_of_TaylorPairing
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s + 1)
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkSobolev A (s + 1)),
      ∃ K ≥ (0 : ℝ), ∃ δ > 0,
        (∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, is_high_link_section A k (V T p) ∧
            ((∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
              let E (t : ℝ) := simonPhysicalTestedBalance A D v hk
                (t • T.center) (t • T.label) (t • T.field) 0 0 (simonJacobiFixedField A η) p /
                p.1 ^ (k - 2)
              E 1 - E 0 - deriv E 0 =
                simonHighCombinedChartMoment D v hk T.center T.label T.field p η) →
            ∀ he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z,
              lowerLinkJet A (Nat.zero_le (s + 1)) (V T p) =
                simonHighSource A hs D v hk T.center T.label T.heightSection p he)) ∧
        (∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          S.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) → T.mixedDifference S (s + 1) α ≤ (Δ : ℝ≥0∞) →
          cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ))) := by
  obtain ⟨V, K, hK, δ, hδ, hV, hDiff⟩ :=
    hg.exists_highCombinedSobolevRemainder_mixedBounds_and_difference chart D hv hk hmin hint horder hm
  refine ⟨V, K, hK, δ, hδ, ?_, hDiff⟩
  intro α R T B hSmall hT
  obtain ⟨hNorm, hPoint⟩ := hV α T B hSmall hT
  refine ⟨hNorm, ?_⟩
  intro p hp
  obtain ⟨hHigh, hPair⟩ := hPoint p hp
  refine ⟨hHigh, ?_⟩
  intro hTaylor he
  let z := lowerLinkJet A (Nat.zero_le (s + 1)) (V T p)
  have hz : z ∈ simonHighL2Space A k := ⟨by
    change lowerLinkJet A (Nat.zero_le (s + 1)) (V T p) ∈ linkSobolevSubspace A 0
    rw [← lowerLinkSobolevCLM_val]
    exact (lowerLinkSobolevCLM A (Nat.zero_le (s + 1)) (V T p)).property,
    (simonModel_high_iff_orthogonal A z).mp hHigh⟩
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hJac := simonScaledHighJacobi_mem_of_smooth_local (hs := hs) hmin hOpen
    T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart
    T.heightSection_eq T.high hp
  have hS : simonHighSource A hs D v hk T.center T.label T.heightSection p he ∈ simonHighL2Space A k :=
    (simonHighL2Space A k).sub_mem hJac he.choose_spec.1
  apply eq_of_simonHighPairings (hs := hs) hz hS
  intro η hη
  have hPhysical := hg.highSourceTested_eq_neg_eulerTaylorRemainder hU h0 hv hmin hk₂ hk
    D chart hOpen T.center T.label T.field T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart
    T.heightSection_eq T.high η hη hp hp.1.1
  calc
    _ = -simonHighCombinedChartMoment D v hk T.center T.label T.field p η := hPair η hη
    _ = simonHighSourceTested A hs D v hk T.center T.label T.heightSection p η :=
      (congrArg Neg.neg (hTaylor η hη).symm).trans hPhysical.symm
    _ = _ := (simonHighSource_pairing A hs D v hk T.center T.label T.heightSection p he η hη).symm

/-- The one-trial specialization of the intrinsic high-source estimate. -/
theorem HasSimonGaugeModelGeometry.exists_highSourceSobolev_mixedBounds_of_TaylorPairing
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0)
    (hk₂ : 2 ≤ k) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s + 1)
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkSobolev A (s + 1)),
      ∃ K ≥ (0 : ℝ), ∃ δ > 0,
        ∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, is_high_link_section A k (V T p) ∧
            ((∀ η : SmoothNormalSection A, is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
              let E (t : ℝ) := simonPhysicalTestedBalance A D v hk
                (t • T.center) (t • T.label) (t • T.field) 0 0 (simonJacobiFixedField A η) p /
                p.1 ^ (k - 2)
              E 1 - E 0 - deriv E 0 =
                simonHighCombinedChartMoment D v hk T.center T.label T.field p η) →
            ∀ he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z,
              lowerLinkJet A (Nat.zero_le (s + 1)) (V T p) =
                simonHighSource A hs D v hk T.center T.label T.heightSection p he) := by
  obtain ⟨V, K, hK, δ, hδ, hSingle, _⟩ :=
    hg.exists_highSourceSobolev_mixedBounds_and_difference_of_TaylorPairing chart D hU h0 hv hk₂ hk
      hmin hint horder hm
  exact ⟨V, K, hK, δ, hδ, hSingle⟩

end
end Schauder.Analyticity
