import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentEstimate
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularDivergenceL2

/-! # The projected high base-current remainder in geometric L² -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal InnerProductSpace NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

omit [CompactSpace Γ] in
/-- Restoring the polar power to the nonlinear base current gives the
physical weighted divergence of the Taylor remainder. -/
theorem radial_mul_highBaseDivergenceRemainder (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) (w : Vec d) :
    let M (j : Fin (n + 1)) (q : Point n) := simonHighBaseCurrentRemainder v hk j i x
      (simonTranslationCovariantTrialJet A a b H q i x) w
    (∀ j, DifferentiableAt ℝ (M j) p) →
    p.1 * ∑ j : Fin (n + 1), dirDeriv (coordDir n j) (fun q => q.1 ^ (k - 1) * M j q) p =
      p.1 ^ (k - 1) * simonHighBaseDivergenceRemainder v hk a b H p i x w := by
  intro M hM
  exact radial_mul_divergence_pow (k - 1) M p hM

/-- The chartwise quadratic estimate for the weighted base-current divergence
persists after assembly in geometric high L². The smooth high-test pairing has
the negative sign of the base divergence in the signed source. -/
theorem HasSimonGaugeModelGeometry.exists_highBaseDivergenceRemainder_L2_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s + 1)
    (hm : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n → LinkJetL2 A 0),
      ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s + 1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, V T p ∈ simonHighL2Space A k ∧
            ∀ η : SmoothNormalSection A,
              is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
              letI := A.chartedSpace
              ⟪V T p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
                -(∑ i, ∫ x in ball (D.center i) (D.radius i),
                  D.angularAdjointPartition i (A.param (D.index i) x) *
                    ⟪WithLp.toLp 2 (fun c : Fin d =>
                        simonHighBaseDivergenceRemainder v hk T.center T.label T.field p (D.index i) x
                          (EuclideanSpace.single c 1)),
                      (η.val (A.param (D.index i) x)).val⟫_ℝ) := by
  obtain ⟨W, K, hK, δ, hδ, hW⟩ :=
    hg.exists_highBaseDivergenceRemainder_mixedBounds chart D hk hmin hint horder hm
  let P := D.angularDivergenceHighL2CLM k hs hm
  refine ⟨fun T p => P (W T p), ‖P‖ * K, mul_nonneg P.opNorm_nonneg hK, δ, hδ, ?_⟩
  intro α R T B hSmall hT
  obtain ⟨hNorm, hPoint⟩ := hW α T B hSmall hT
  refine ⟨D.cylHolder_angularDivergenceHighL2CLM_le k hs hm α R K B (W T) hNorm, ?_⟩
  intro p hp
  refine ⟨D.angularDivergenceHighL2CLM_mem k hs hm (W T p), ?_⟩
  intro η hη
  let F (i : Fin D.count) (x : Vec l) : Vec d := WithLp.toLp 2 fun c =>
    simonHighBaseDivergenceRemainder v hk T.center T.label T.field p (D.index i) x
      (EuclideanSpace.single c 1)
  exact D.angularDivergenceHighL2CLM_pairing k hs hm (W T p) F
    (fun i x hx c => hPoint p hp i c x (ball_subset_closedBall hx)) η hη

end
end Schauder.Analyticity
