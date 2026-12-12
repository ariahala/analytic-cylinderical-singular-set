import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialInputNorm

/-! # The mixed Hölder bound for the high Euler height-value term -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private exists_chartWeightMultiplier from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxWeights
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

/-- The chart volume times the Taylor remainder of the covariant area partial
in the divided-height slot. This is the value term of the high Euler test
after extracting the polar factor `r ^ (k - 1)` from the radius-scaled test. -/
def simonHighHeightValueRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (i : Fin A.count) (x : Vec l)
    (z : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) (w : Vec d) : ℝ :=
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  Real.sqrt (linkChartMetric (A.param i) x).det *
    (J z - J 0 - fderiv ℝ J 0 z) (simonAreaDividedHeightSlot w)

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 1300
set_option maxHeartbeats 3200000

private theorem realPart_density_mul (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by
  simp [Complex.mul_re]

private theorem exists_highHeightValueRemainder_chartEstimate
    {ι : Type*} [Fintype ι] {m : ℕ} (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (hm : finrank ℝ (Vec l) < 2 * (m : ℝ))
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r,
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ w : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z w)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z w) :
    ∃ (V : SimonFluxChartInputs D ι m → Fin D.count → Fin d → H^{(m : ℝ)}(Vec l))
      (C : ℝ), 0 ≤ C ∧ ∃ t > (0 : ℝ),
      (∀ u, ‖u‖ < t → ∀ i c x, x ∈ closedBall (D.center i) (D.radius i) →
        (∀ a, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) →
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (V u i c)).re =
          simonHighHeightValueRemainder v hk (D.index i) x
            (chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x) (EuclideanSpace.single c 1)) ∧
      ∀ (α : ℝ≥0) (R B : ℝ), 0 ≤ B → B < t →
        (∀ u : Point n → SimonFluxChartInputs D ι m, cylHolder α R u ≤ ENNReal.ofReal B →
          cylHolder α R (fun p => V (u p)) ≤ ENNReal.ofReal (C * B^2)) ∧
        ∀ (u w : Point n → SimonFluxChartInputs D ι m) (Δ : ℝ), 0 ≤ Δ →
          cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R w ≤ ENNReal.ofReal B →
          cylHolder α R (fun p => u p - w p) ≤ ENNReal.ofReal Δ →
          cylHolder α R (fun p => V (u p) - V (w p)) ≤ ENNReal.ofReal (C * B * Δ) := by
  classical
  let w (_ : Fin D.count) (c : Fin d) : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
    simonAreaDividedHeightSlot (EuclideanSpace.single c 1)
  obtain ⟨t, G, ht, hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e w
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  let H := H^{(m : ℝ)}(Vec l)
  let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  choose W hW using fun i => exists_chartWeightMultiplier D i hm (μ i) (contDiffOn_chartDensity A (D.index i))
  let M (i : Fin D.count) : (Fin d → H) →L[ℝ] (Fin d → H) :=
    ContinuousLinearMap.pi fun c => (W i).comp (ContinuousLinearMap.proj c)
  let Q (i : Fin D.count) (u : ι → H) : Fin d → H := M i (G i u)
  have hQ (i : Fin D.count) : ContDiffAt ℝ 2 (Q i) 0 :=
    (M i).contDiff.contDiffAt.comp 0 ((hG i).1 0 (mem_ball_self ht)).contDiffAt
  have hQ₀ (i : Fin D.count) : Q i 0 = 0 := by
    change M i (G i 0) = 0
    rw [(hG i).2.1, map_zero]
  have hQ₁ (i : Fin D.count) : fderiv ℝ (Q i) 0 = 0 := by
    have h := (M i).hasFDerivAt.comp 0 ((hG i).1 0 (mem_ball_self ht)).differentiableAt.hasFDerivAt
    change fderiv ℝ (M i ∘ G i) 0 = 0
    rw [h.fderiv, (hG i).2.2.1, ContinuousLinearMap.comp_zero]
  obtain ⟨C, hC, ρ, hρ, hBound⟩ := exists_finiteCoverChartMap_cylHolder_quadratic Q hQ hQ₀ hQ₁
  refine ⟨finiteCoverChartMap Q, C, hC, min t ρ, lt_min ht hρ, ?_, ?_⟩
  · intro u hu i c x hx hReal
    have hu' := (norm_le_pi_norm u i).trans_lt (hu.trans_le (min_le_left _ _))
    have he := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr hu') x hx hReal).2 c |>.2.2
    change (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (W i (G i (u i) c))).re = _
    exact (congrArg Complex.re (hW i x hx (G i (u i) c))).trans
      ((realPart_density_mul _ _).trans (congrArg (μ i x * ·) he))
  · intro α R B hB hSmall
    exact hBound α R B hB (hSmall.trans_le (min_le_right _ _))

/-- On every fixed finite angular cover the height-value remainder for smooth
trials has a chart Sobolev lift with quadratic and two-triple cylindrical Hölder
bounds in the order-`s+1` mixed solution seminorm, uniformly in the radius. -/
theorem HasSimonGaugeModelGeometry.exists_highHeightValueRemainder_mixedBounds_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s+1)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n →
          Fin D.count → Fin d → H^{((s+1 : ℕ) : ℝ)}(Vec l)),
      ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, ∀ i c x, x ∈ closedBall (D.center i) (D.radius i) →
            (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (V T p i c)).re =
              simonHighHeightValueRemainder v hk (D.index i) x
                (simonTranslationCovariantTrialJet A T.center T.label T.field p (D.index i) x)
                (EuclideanSpace.single c 1)) ∧
        ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) →
          S.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) → T.mixedDifference S (s+1) α ≤ (Δ : ℝ≥0∞) →
          cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ)) := by
  classical
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ, hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r, F, hr, hF, hEval⟩ :=
    hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint (s+1) hm
  let X := SimonFluxChartInputs D (SimonFluxCoordinate (finrank ℝ (SimonFluxLowJet E n d)) n d l) (s+1)
  obtain ⟨V, C, hC, t, ht, hRep, hBound⟩ := exists_highHeightValueRemainder_chartEstimate D v hk hm ξ hr F hF hEval
  obtain ⟨L, hL, hInputs⟩ := D.exists_mixedBounds_trialInputs (hs := hs) horder e hm
  let Z {R : ℝ} (T : SimonTranslationTrial A hs k n R) (p : Point n) : X × (Fin (n+1) → X) :=
    (T.jetInput D e hm p, T.baseInput D e hm p)
  let P := ContinuousLinearMap.fst ℝ X (Fin (n+1) → X)
  have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.norm_fst_le ℝ X (Fin (n+1) → X)
  have hRadius (B : ℝ≥0) (hSmall : (B : ℝ) < t / L) : L * (B : ℝ) < t := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hSmall
  refine ⟨fun T p => V (T.jetInput D e hm p), C*L^2,
    mul_nonneg hC (sq_nonneg L), t / L, div_pos ht hL, ?_, ?_⟩
  · intro α R T B hSmall hT
    have hB := mul_nonneg hL.le B.2
    have hSmall' := hRadius B hSmall
    have hSelf : T.mixedDifference T (s+1) α ≤ (0 : ℝ≥0∞) := by
      rw [T.mixedDifference_self]
    obtain ⟨hJoint, _, _⟩ := hInputs α T T B 0 hT hT hSelf
    have hJet : cylHolder α R (T.jetInput D e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) :=
      (cylHolder_comp_contraction_le P hP α R (Z T)).trans hJoint
    constructor
    · have hSize := (hBound α R (L * (B : ℝ)) hB hSmall').1 (T.jetInput D e hm) hJet
      rw [show C * (L * (B : ℝ))^2 = C * L^2 * (B : ℝ)^2 by ring] at hSize
      exact hSize
    · intro p hp i c x hx
      have hu := (norm_le_of_tripleHolder hp hB hJet).trans_lt hSmall'
      obtain ⟨hReal, hJetRep⟩ := T.represents_jetInput D e hm ξ hξ hp i x hx
      rw [hRep (T.jetInput D e hm p) hu i c x hx hReal, hJetRep]
  · intro α R T S B Δ hSmall hT hS hΔ
    obtain ⟨hJointT, hJointS, hJointTS⟩ := hInputs α T S B Δ hT hS hΔ
    have hJetT : cylHolder α R (T.jetInput D e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) :=
      (cylHolder_comp_contraction_le P hP α R (Z T)).trans hJointT
    have hJetS : cylHolder α R (S.jetInput D e hm) ≤ ENNReal.ofReal (L * (B : ℝ)) :=
      (cylHolder_comp_contraction_le P hP α R (Z S)).trans hJointS
    have hJetTS : cylHolder α R (fun p => T.jetInput D e hm p - S.jetInput D e hm p) ≤
        ENNReal.ofReal (L * (Δ : ℝ)) :=
      (cylHolder_comp_contraction_le P hP α R (fun p => Z T p - Z S p)).trans hJointTS
    have hDiff := (hBound α R (L * (B : ℝ)) (mul_nonneg hL.le B.2) (hRadius B hSmall)).2
      (T.jetInput D e hm) (S.jetInput D e hm) (L * (Δ : ℝ)) (mul_nonneg hL.le Δ.2) hJetT hJetS hJetTS
    rw [show C * (L * (B : ℝ)) * (L * (Δ : ℝ)) = C * L^2 * (B : ℝ) * (Δ : ℝ) by ring] at hDiff
    exact hDiff

/-- The quadratic bound and pointwise formula for the chart Sobolev lift
of the height-value remainder on smooth trials. -/
theorem HasSimonGaugeModelGeometry.exists_highHeightValueRemainder_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hk : k = l + 1) (hmin : is_minimal_spherical_link A)
    (hint : DegreeOneIntegrable A k) (horder : 2 ≤ s+1)
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n →
          Fin D.count → Fin d → H^{((s+1 : ℕ) : ℝ)}(Vec l)),
      ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, ∀ i c x, x ∈ closedBall (D.center i) (D.radius i) →
            (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (V T p i c)).re =
              simonHighHeightValueRemainder v hk (D.index i) x
                (simonTranslationCovariantTrialJet A T.center T.label T.field p (D.index i) x)
                (EuclideanSpace.single c 1) := by
  obtain ⟨V, K, hK, δ, hδ, hSize, _⟩ :=
    hg.exists_highHeightValueRemainder_mixedBounds_and_difference chart D hk hmin hint horder hm
  exact ⟨V, K, hK, δ, hδ, hSize⟩

end
end Schauder.Analyticity
