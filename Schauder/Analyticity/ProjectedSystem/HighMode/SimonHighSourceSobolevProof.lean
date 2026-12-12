import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourcePartitionMoments
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceBaseTaylorOverlap
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceBasePartitionLocality
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceHeightTaylorPhysical
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialRepresentative

/-! # The quadratic mixed-norm bound for the signed high source -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxHeartbeats 2300000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 1500 in
set_option cleanup.letToHave false in
/-- The amplitude Taylor remainder of the normalized, tested Euler balance
is exactly the partition moment of the three smooth trial remainders. -/
theorem HasSimonGaugeModelGeometry.highEulerTaylor_eq_combinedChartMoment
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (D : AnnularChartCover A)
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0) (hk₂ : 2 ≤ k) (hk : k = l + 1)
    {R : ℝ} (T : SimonTranslationTrial A hs k n R) {p : Point n} (hp : p ∈ cylinder n R)
    (hlabel : T.label p ∈ U)
    (hReg : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A T.center T.label T.field p (D.index i) x))
    (η : SmoothNormalSection A) :
    let E (t : ℝ) := simonPhysicalTestedBalance A D v hk (t • T.center)
      (t • T.label) (t • T.field) 0 0 (simonJacobiFixedField A η) p / p.1 ^ (k - 2)
    E 1 - E 0 - deriv E 0 = simonHighCombinedChartMoment D v hk T.center T.label T.field p η := by
  intro E
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  obtain ⟨_, _, _, u, hau, hbu, hHu⟩ :=
    exists_simonCompactJacobiTest_germ hOpen T.center T.label T.field T.heightSection
      T.smoothCenter T.smoothLabel T.smoothFieldChart T.heightSection_eq T.high hp
  have hr : 0 < p.1 := hp.1.1
  have huLabel : u.label p ∈ U := by
    rw [hbu.eq_of_nhds]
    exact hlabel
  have hJet := (simonPhysicalFieldJet_eventuallyEq (A := A) hau hbu hHu).self_of_nhds
  have huReg (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonPhysicalFieldJet A u.translation u.label u.field p (D.index i) x) := by
    rw [hJet (D.index i) x]
    exact hReg i x hx
  obtain ⟨hBC, hBIC⟩ :=
    hg.highEulerBaseDivergence_taylorRemainder_eq_partition_of_regular hU h0 hv hk hk₂ D u η p hr huLabel huReg
  obtain ⟨hB, hBI⟩ := simonHighBaseTaylorPartition_of_germ (v := v) D hk hau hbu hHu η hBC hBIC
  obtain ⟨hBd, hZd⟩ :=
    hg.differentiableAt_highEulerAmplitudeComponents_of_germ hU h0 hv hk D u hr η hau hbu hHu
  have ha := T.smoothCenter.contDiffAt (hOpen.mem_nhds hp)
  have hb := T.smoothLabel.contDiffAt (hOpen.mem_nhds hp)
  have hH (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) :
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => T.field z.1 (A.param (D.index i) z.2)) (p,x) :=
    (T.smoothFieldChart (D.index i)).contDiffAt ((hOpen.prod (A.param (D.index i)).open_source).mem_nhds
      (show (p,x) ∈ cylinder n R ×ˢ (A.param (D.index i)).source from
        ⟨hp, closedBall_subset_simonAngularSource D i hx⟩))
  obtain ⟨hZ, hZI⟩ := hg.highEulerHeightValueAmplitude_taylor_eq_partition hU h0 hv hk hk₂
    D T.center T.label T.field p hr hlabel ha hb hH hReg η
  have hDiff (i : Fin D.count) (x : Vec l) (hx : x ∈ ball (D.center i) (D.radius i))
      (j : Fin (n+1)) :
      DifferentiableAt ℝ (fun q => simonHighBaseCurrentRemainderCovector v hk j (D.index i) x
        (simonTranslationCovariantTrialJet A T.center T.label T.field q (D.index i) x)) p :=
    hg.differentiableAt_highBaseCurrentRemainderCovector hU hk T.center T.label T.field p j
      (D.index i) hr (closedBall_subset_simonAngularSource D i (ball_subset_closedBall hx))
      hlabel ha hb (hH i x (ball_subset_closedBall hx)) (hReg i x (ball_subset_closedBall hx))
  exact simonHighEulerTaylor_eq_combinedChartMoment_of_columns D hk T.center T.label T.field
    p η hDiff hBI hZI hBd hZd hB hZ

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option cleanup.letToHave false in
/-- The physical signed high source on smooth admissible trials has an
intrinsic high Sobolev lift with a quadratic weighted cylinder Hölder
bound. The lift and constant use the same angular order as the input norm. -/
theorem HasSimonGaugeModelGeometry.exists_highSourceSobolev_mixedBounds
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
            (T.label p ∈ U →
              (∀ i x, x ∈ (A.param i).source → 0 < simonAreaFirstJetDensity A v hk i x
                (simonPhysicalFieldJet A T.center T.label T.field p i x)) →
              ∃ he : ∃ z, IsSimonHighEulerRepresentative A hs D v hk T.center T.label T.heightSection p z,
                lowerLinkJet A (Nat.zero_le (s + 1)) (V T p) =
                  simonHighSource A hs D v hk T.center T.label T.heightSection p he) := by
  obtain ⟨V, K, hK, δ, hδ, hV⟩ :=
    hg.exists_highSourceSobolev_mixedBounds_of_TaylorPairing chart D hU h0 hv hk₂ hk hmin hint horder hm
  refine ⟨V, K, hK, δ, hδ, ?_⟩
  intro α R T B hSmall hT
  obtain ⟨hBound, hPoint⟩ := hV α T B hSmall hT
  refine ⟨hBound, ?_⟩
  intro p hp
  obtain ⟨hh, hEq⟩ := hPoint p hp
  refine ⟨hh, fun hlabel hReg => ?_⟩
  have he := hg.exists_highEulerRepresentative_of_trial hU hk D T hp hlabel hReg
  refine ⟨he, hEq (fun η _ => ?_) he⟩
  apply hg.highEulerTaylor_eq_combinedChartMoment D hU h0 hv hk₂ hk T hp hlabel _ η
  exact fun i x hx => hReg (D.index i) x (closedBall_subset_simonAngularSource D i hx)

end
end Schauder.Analyticity
