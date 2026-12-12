import Schauder.Analyticity.ProjectedSystem.HighMode.SimonChartAdjointSobolevLift
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevProjection
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentEstimate
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceTrial

/-! # The combined three high remainders in intrinsic angular Sobolev norms -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private simonHighL2Space_isClosed from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2
open private fluxHolder_comp from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover

/-- The chart-to-link map followed by the physical high projection, with
exact order-zero compatibility with the earlier geometric high map. -/
theorem AnnularChartCover.exists_chartAdjointHighSobolevLift (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hm : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ T : (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)) →L[ℝ] LinkSobolev A s,
      (∀ f, is_high_link_section A k (T f)) ∧
      ∀ f, lowerLinkJet A (Nat.zero_le s) (T f) = D.angularDivergenceHighL2CLM k hs hm f := by
  obtain ⟨L, hL⟩ := D.exists_chartAdjointSobolevLift hs hm
  obtain ⟨P, hP, hHigh, _, _⟩ := exists_linkHighSobolevPhysicalProjection (n := 0) A hs k s
  refine ⟨P.comp L, fun f => hHigh (L f), fun f => ?_⟩
  let V := simonHighL2Space A k
  let _ : CompleteSpace V := (simonHighL2Space_isClosed (A := A) k).completeSpace_coe
  let lhs := lowerLinkJet A (Nat.zero_le s) (P (L f))
  have hlhs : lhs ∈ V := ⟨by
    change lowerLinkJet A (Nat.zero_le s) (P (L f)) ∈ linkSobolevSubspace A 0
    rw [← lowerLinkSobolevCLM_val]
    exact (lowerLinkSobolevCLM A (Nat.zero_le s) (P (L f))).property,
    (simonModel_high_iff_orthogonal A lhs).mp (hHigh (L f))⟩
  apply eq_of_simonHighPairings (hs := hs) hlhs (D.angularDivergenceHighL2CLM_mem k hs hm f)
  intro u hu
  let Z := D.angularDivergenceAdjointCLM hs hm f
  let w := (smoothLinkSobolev A hs 0 u).val
  have hw : w ∈ V := ⟨(smoothLinkSobolev A hs 0 u).property,
    (simonModel_high_iff_orthogonal A w).mp
      (by simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hu)⟩
  change ⟪lhs, w⟫_ℝ = ⟪V.starProjection (linkContinuousJetL A Z), w⟫_ℝ
  rw [show lhs = linkHighProjection A k (linkContinuousJetL A Z) from (hP (L f)).trans
      (congrArg (linkHighProjection A k) (hL f)),
    Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hw]
  rw [inner_linkHighProjection_normalField hs k Z u hu,
    show w = linkContinuousJetL A (simonJacobiFixedField A u) from
      (linkContinuousJetL_eq_smoothLinkSobolev A hs u (simonJacobiFixedField A u) (fun _ => rfl)).symm,
    inner_linkContinuousJetL]
  rfl

/-- The three chart densities are combined before applying the negative
partition map. The height-value term has the opposite sign from the two
ordinary divergences in the signed high source. -/
def simonHighCombinedChartRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) : Vec d :=
  WithLp.toLp 2 fun c : Fin d =>
    simonHighBaseDivergenceRemainder v hk a b H p i x (EuclideanSpace.single c 1) +
    simonHighAngularDivergenceRemainder v hk a b H p i c x -
    simonHighHeightValueRemainder v hk i x (simonTranslationCovariantTrialJet A a b H p i x)
      (EuclideanSpace.single c 1)

private theorem cylHolder_neg_eq {E : Type*} [NormedAddCommGroup E]
    (α : ℝ≥0) (R : ℝ) (u : Point n → E) :
    cylHolder α R (-u) = cylHolder α R u := by
  simp only [cylHolder, cylSup, Pi.neg_apply, norm_neg, neg_sub_neg, norm_sub_rev]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 1500 in
set_option cleanup.letToHave false in
/-- On smooth admissible trials the three Taylor remainders have quadratic and
two-trial difference bounds in intrinsic high angular Sobolev norms, uniformly
in the cylinder radius. The representative has the signed chart pairing. -/
theorem HasSimonGaugeModelGeometry.exists_highCombinedSobolevRemainder_mixedBounds_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s + 1) (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkSobolev A (s + 1)),
      ∃ K ≥ (0 : ℝ), ∃ δ > 0,
        (∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, is_high_link_section A k (V T p) ∧
            ∀ η : SmoothNormalSection A,
              is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
              letI := A.chartedSpace
              ⟪lowerLinkJet A (Nat.zero_le (s + 1)) (V T p), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
                -(∑ i, ∫ x in ball (D.center i) (D.radius i),
                  D.angularAdjointPartition i (A.param (D.index i) x) *
                    ⟪simonHighCombinedChartRemainder v hk T.center T.label T.field p (D.index i) x,
                      (η.val (A.param (D.index i) x)).val⟫_ℝ)) ∧
        (∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          S.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) → T.mixedDifference S (s + 1) α ≤ (Δ : ℝ≥0∞) →
          cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ))) := by
  obtain ⟨M, Cb, hb, δb, hδb, hM, hMdiff⟩ :=
    hg.exists_highBaseDivergenceRemainder_mixedBounds_and_difference chart D hk hmin hint horder hm
  obtain ⟨N, Cv, hv₀, δv, hδv, hN, hNdiff⟩ :=
    hg.exists_highHeightValueRemainder_mixedBounds_and_difference chart D hk hmin hint horder hm
  obtain ⟨G, Ca, ha, δa, hδa, hG, hGdiff⟩ :=
    hg.exists_highAngularDivergenceRemainder_mixedBounds_and_difference chart D hv hk hmin hint horder hm
  obtain ⟨Q, hQ, hQval⟩ := D.exists_chartAdjointHighSobolevLift hs k hm
  let F {R : ℝ} (T : SimonTranslationTrial A hs k n R) := M T + G T + -(N T)
  let C := (Cb + Ca) + Cv
  refine ⟨fun T p => Q (F T p), ‖Q‖ * C,
    mul_nonneg Q.opNorm_nonneg (add_nonneg (add_nonneg hb ha) hv₀),
    min δb (min δa δv), lt_min hδb (lt_min hδa hδv), ?_⟩
  constructor
  · intro α R T B hSmall hT
    obtain ⟨hMb, hMp⟩ := hM α T B (hSmall.trans_le (min_le_left _ _)) hT
    obtain ⟨hGb, hGp⟩ := hG α T B
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT
    obtain ⟨hNb, hNp⟩ := hN α T B
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT
    have hF : cylHolder α R (F T) ≤ ENNReal.ofReal (C * (B : ℝ)^2) := by
      change cylHolder α R (M T + G T + -(N T)) ≤ ENNReal.ofReal (((Cb + Ca) + Cv) * (B : ℝ)^2)
      refine (cylHolder_add_le α R _ _).trans ?_
      rw [cylHolder_neg_eq, add_mul, add_mul,
        ENNReal.ofReal_add (add_nonneg (mul_nonneg hb (sq_nonneg _)) (mul_nonneg ha (sq_nonneg _)))
          (mul_nonneg hv₀ (sq_nonneg _)),
        ENNReal.ofReal_add (mul_nonneg hb (sq_nonneg _)) (mul_nonneg ha (sq_nonneg _))]
      exact add_le_add ((cylHolder_add_le α R _ _).trans (add_le_add hMb hGb)) hNb
    refine ⟨(fluxHolder_comp Q α R (F T) hF).trans_eq (congrArg ENNReal.ofReal (by ring)), ?_⟩
    intro p hp
    refine ⟨hQ (F T p), ?_⟩
    intro η hη
    rw [hQval]
    apply D.angularDivergenceHighL2CLM_pairing k hs hm _ _ _ η hη
    intro i x hx c
    change (chartBesselPointEvalL hm (Nat.cast_nonneg (s + 1)) x
      (M T p i c + G T p i c + -(N T p i c))).re = _
    simp only [map_add, map_neg, Complex.add_re, Complex.neg_re]
    rw [hMp p hp i c x (ball_subset_closedBall hx), hGp p hp i c x hx,
      hNp p hp i c x (ball_subset_closedBall hx)]
    exact (sub_eq_add_neg _ _).symm
  · intro α R T S B Δ hSmall hT hS hΔ
    have hb' := hMdiff α T S B Δ (hSmall.trans_le (min_le_left _ _)) hT hS hΔ
    have ha' := hGdiff α T S B Δ
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hT hS hΔ
    have hv' := hNdiff α T S B Δ
      (hSmall.trans_le ((min_le_right _ _).trans (min_le_right _ _))) hT hS hΔ
    let X := M T - M S
    let Y := G T - G S
    let Z := N T - N S
    have hFdiff : F T - F S = X + Y + -Z := by
      dsimp only [F, X, Y, Z]
      abel
    have hF : cylHolder α R (F T - F S) ≤ ENNReal.ofReal (C * (B : ℝ) * (Δ : ℝ)) := by
      have hb₀ : 0 ≤ Cb * (B : ℝ) * (Δ : ℝ) := mul_nonneg (mul_nonneg hb B.2) Δ.2
      have ha₀ : 0 ≤ Ca * (B : ℝ) * (Δ : ℝ) := mul_nonneg (mul_nonneg ha B.2) Δ.2
      have hv₀' : 0 ≤ Cv * (B : ℝ) * (Δ : ℝ) := mul_nonneg (mul_nonneg hv₀ B.2) Δ.2
      rw [hFdiff, show C * (B : ℝ) * (Δ : ℝ) =
        Cb * (B : ℝ) * (Δ : ℝ) + Ca * (B : ℝ) * (Δ : ℝ) + Cv * (B : ℝ) * (Δ : ℝ) by
          dsimp only [C]
          ring,
        ENNReal.ofReal_add (add_nonneg hb₀ ha₀) hv₀', ENNReal.ofReal_add hb₀ ha₀]
      refine (cylHolder_add_le α R _ _).trans ?_
      rw [cylHolder_neg_eq]
      exact add_le_add ((cylHolder_add_le α R _ _).trans (add_le_add hb' ha')) hv'
    have hImage := fluxHolder_comp Q α R (F T - F S) hF
    simpa only [Pi.sub_apply, map_sub, mul_assoc] using hImage

/-- The intrinsic high remainder has a quadratic bound and the signed partition pairing. -/
theorem HasSimonGaugeModelGeometry.exists_highCombinedSobolevRemainder_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s + 1) (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkSobolev A (s + 1)),
      ∃ K ≥ (0 : ℝ), ∃ δ > 0,
        ∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, is_high_link_section A k (V T p) ∧
            ∀ η : SmoothNormalSection A,
              is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
              letI := A.chartedSpace
              ⟪lowerLinkJet A (Nat.zero_le (s + 1)) (V T p), (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
                -(∑ i, ∫ x in ball (D.center i) (D.radius i),
                  D.angularAdjointPartition i (A.param (D.index i) x) *
                    ⟪simonHighCombinedChartRemainder v hk T.center T.label T.field p (D.index i) x,
                      (η.val (A.param (D.index i) x)).val⟫_ℝ) := by
  obtain ⟨V, K, hK, δ, hδ, hSingle, _⟩ :=
    hg.exists_highCombinedSobolevRemainder_mixedBounds_and_difference chart D hv hk hmin hint horder hm
  exact ⟨V, K, hK, δ, hδ, hSingle⟩

end
end Schauder.Analyticity
