import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightValueEstimate
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxFlat

/-! # The mixed Hölder bound for the high Euler base-current divergence -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

open private contDiffOn_chartDensity from Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
open private exists_chartWeightMultiplier from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxWeights
open private norm_le_of_tripleHolder from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
open private realPart_density_mul from Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightValueEstimate

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

/-- The chart volume times the Taylor remainder of the area partial in the
base-height-gradient slot for the `j`-th scalar-amplitude direction. -/
def simonHighBaseCurrentRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (j : Fin (n+1)) (i : Fin A.count) (x : Vec l) (z : 𝒥) (w : Vec d) : ℝ :=
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  Real.sqrt (linkChartMetric (A.param i) x).det *
    (J z - J 0 - fderiv ℝ J 0 z)
      (simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight w))

/-- The normalized base divergence of the nonlinear current, with the radial
power differentiated explicitly and the angular coordinate held fixed. -/
def simonHighBaseDivergenceRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) (w : Vec d) : ℝ :=
  let C (j : Fin (n+1)) (q : Point n) := simonHighBaseCurrentRemainder v hk j i x
    (simonTranslationCovariantTrialJet A a b H q i x) w
  ((k-1 : ℕ) : ℝ) * C 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (C j) p

set_option cleanup.letToHave false
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 1300
set_option maxHeartbeats 2400000

private theorem exists_highBaseCurrentRemainder_chartLift
    {ι : Type*} [Fintype ι] {m : ℕ} (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (hm : finrank ℝ (Vec l) < 2*(m : ℝ)) (e : ι → 𝒥) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → 𝒥 → H^{(m : ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball (0 : 𝒥) r, ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ w : 𝒥,
      (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z w)).re =
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z w) :
    ∃ (M : Fin (n+1) → SimonFluxChartInputs D ι m → Fin D.count → Fin d → H^{(m : ℝ)}(Vec l))
      (t : ℝ), 0 < t ∧
      (∀ j, AnalyticOnNhd ℝ (M j) (ball 0 t) ∧ M j 0 = 0 ∧ fderiv ℝ (M j) 0 = 0) ∧
      ∀ u, ‖u‖ < t → ∀ i c x, x ∈ closedBall (D.center i) (D.radius i) →
        (∀ a, ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) → ∀ j,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (M j u i c)).re =
          simonHighBaseCurrentRemainder v hk j (D.index i) x
            (chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x) (EuclideanSpace.single c 1) := by
  classical
  let w (_ : Fin D.count) (jc : Fin (n+1) × Fin d) : 𝒥 :=
    simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n jc.1).smulRight (EuclideanSpace.single jc.2 1))
  obtain ⟨t, G, ht, hG⟩ := exists_simonAngularFluxSobolevRealization D v hk m hm e w
    (fun i => closedBall (D.center i) (D.radius i)) hr F hF hEval
  let H := H^{(m : ℝ)}(Vec l)
  let X := ι → H
  let Y := Fin (n+1) × Fin d → H
  let μ (i : Fin D.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  choose W hW using fun i => exists_chartWeightMultiplier D i hm (μ i) (contDiffOn_chartDensity A (D.index i))
  let P (j : Fin (n+1)) (i : Fin D.count) : Y →L[ℝ] (Fin d → H) :=
    ContinuousLinearMap.pi fun c => (W i).comp (ContinuousLinearMap.proj (j,c))
  let Q (j : Fin (n+1)) (i : Fin D.count) (u : X) : Fin d → H := P j i (G i u)
  have hQ (j : Fin (n+1)) (i : Fin D.count) : AnalyticOnNhd ℝ (Q j i) (ball 0 t) := by
    intro u hu
    exact ((P j i).analyticAt (G i u)).comp ((hG i).1 u hu)
  have hQ₀ (j : Fin (n+1)) (i : Fin D.count) : Q j i 0 = 0 := by
    change P j i (G i 0) = 0
    rw [(hG i).2.1, map_zero]
  have hQ₁ (j : Fin (n+1)) (i : Fin D.count) : fderiv ℝ (Q j i) 0 = 0 := by
    have h := (P j i).hasFDerivAt.comp 0 ((hG i).1 0 (mem_ball_self ht)).differentiableAt.hasFDerivAt
    change fderiv ℝ (P j i ∘ G i) 0 = 0
    rw [h.fderiv, (hG i).2.2.1, ContinuousLinearMap.comp_zero]
  refine ⟨fun j => finiteCoverChartMap (Q j), t, ht, ?_, ?_⟩
  · intro j
    refine ⟨fun u hu => analyticAt_finiteCoverChartMap (Q j) u (fun i => ?_),
      finiteCoverChartMap_zero_and_fderiv_zero (Q j)
        (fun i => (hQ j i 0 (mem_ball_self ht)).differentiableAt) (hQ₀ j) (hQ₁ j)⟩
    exact hQ j i (u i) (mem_ball_zero_iff.mpr ((norm_le_pi_norm u i).trans_lt (mem_ball_zero_iff.mp hu)))
  · intro u hu i c x hx hReal j
    have hu' := (norm_le_pi_norm u i).trans_lt hu
    have he := ((hG i).2.2.2 (u i) (mem_ball_zero_iff.mpr hu') x hx hReal).2 (j,c) |>.2.2
    change (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (W i (G i (u i) (j,c)))).re = _
    exact (congrArg Complex.re (hW i x hx (G i (u i) (j,c)))).trans
      ((realPart_density_mul _ _).trans (congrArg (μ i x * ·) he))

private theorem eval_simonScaledEulerFlux_of_eventuallyEq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : ℕ) (M : Fin (n+1) → X → Y) (u : Point n → X) {p : Point n}
    (hu : DifferentiableAt ℝ u p) (hM : ∀ j, DifferentiableAt ℝ (M j) (u p))
    (ev : Y →L[ℝ] ℝ) (C : Fin (n+1) → Point n → ℝ)
    (hC : ∀ j, ev ∘ (M j ∘ u) =ᶠ[𝓝 p] C j) :
    ev (simonScaledEulerFlux m M (fun _ => 0) (u p, fun j => p.1 • dirDeriv (coordDir n j) u p)) =
      (m : ℝ) * C 0 p + p.1 * ∑ j, dirDeriv (coordDir n j) (C j) p := by
  rw [simonScaledEulerFlux_eq_currentBalance m M (fun _ => 0) u hu hM]
  have h₀ : ev (M 0 (u p)) = C 0 p := (hC 0).self_of_nhds
  have hd (j : Fin (n+1)) : ev (dirDeriv (coordDir n j) (M j ∘ u) p) =
      dirDeriv (coordDir n j) (C j) p := by
    have h := (ev.hasFDerivAt.comp p ((hM j).comp p hu).hasFDerivAt).congr_of_eventuallyEq (hC j).symm
    exact congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) h.fderiv.symm
  simp only [sub_zero, map_add, map_smul, map_sum, smul_eq_mul, h₀, hd]

variable [CompactSpace Γ]

/-- The normalized base divergence of the high-height current has a chart
Sobolev lift on smooth trials. Both the quadratic and two-trial cylindrical
Hölder bounds hold at the matching angular order, uniformly in the radius. -/
theorem HasSimonGaugeModelGeometry.exists_highBaseDivergenceRemainder_mixedBounds_and_difference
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
              simonHighBaseDivergenceRemainder v hk T.center T.label T.field p (D.index i) x
                (EuclideanSpace.single c 1)) ∧
        (∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) →
          S.mixedSeminorm (s+1) α ≤ (B : ℝ≥0∞) → T.mixedDifference S (s+1) α ≤ (Δ : ℝ≥0∞) →
          cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ))) := by
  classical
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ, hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨r, F, hr, hF, hEval⟩ :=
    hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint (s+1) hm
  obtain ⟨M, t, ht, hM, hRep⟩ := exists_highBaseCurrentRemainder_chartLift D v hk hm ξ hr F hF hEval
  obtain ⟨C, hC, ρ, hρ, hBound⟩ := exists_simonScaledEulerFlux_flat_cylHolder_le (k-1) M
    (fun j => ((hM j).1 0 (mem_ball_self ht)).contDiffAt) (fun j => (hM j).2.1) (fun j => (hM j).2.2)
  obtain ⟨L, hL, hInputs⟩ := D.exists_mixedBounds_trialInputs (hs := hs) horder e hm
  let Z {R : ℝ} (T : SimonTranslationTrial A hs k n R) (p : Point n) :=
    (T.jetInput D e hm p, T.baseInput D e hm p)
  let V {R : ℝ} (T : SimonTranslationTrial A hs k n R) (p : Point n) :=
    simonScaledEulerFlux (k-1) M (fun _ => 0) (Z T p)
  have hRadius (B : ℝ≥0) (hSmall : (B : ℝ) < min t ρ / L) : L * (B : ℝ) < min t ρ := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp hSmall
  refine ⟨V, C*L^2, mul_nonneg hC (sq_nonneg L), min t ρ / L, div_pos (lt_min ht hρ) hL, ?_, ?_⟩
  swap
  · intro α R T S B Δ hSmall hT hS hTS
    obtain ⟨hZ, hW, hZW⟩ := hInputs α T S B Δ hT hS hTS
    have hSmall' := (hRadius B hSmall).trans_le (min_le_right t ρ)
    obtain ⟨_, hDiff⟩ := hBound α R (L * (B : ℝ)) (L * (Δ : ℝ)) (Z T) (Z S)
      (mul_nonneg hL.le B.2) hSmall' (mul_nonneg hL.le Δ.2) hZ hW hZW
    rw [show C * (L * (B : ℝ)) * (L * (Δ : ℝ)) = C * L^2 * (B : ℝ) * (Δ : ℝ) by ring] at hDiff
    exact hDiff
  intro α R T B hSmall hT
  have hB := mul_nonneg hL.le B.2
  have hNearBound := hRadius B hSmall
  have hSelf : T.mixedDifference T (s+1) α ≤ (0 : ℝ≥0∞) := by rw [T.mixedDifference_self]
  obtain ⟨hZ, _, hZd⟩ := hInputs α T T B 0 hT hT hSelf
  constructor
  · obtain ⟨hSize, _⟩ := hBound α R (L*(B:ℝ)) (L*(0:ℝ)) (Z T) (Z T) hB
      (hNearBound.trans_le (min_le_right _ _)) (mul_nonneg hL.le le_rfl) hZ hZ hZd
    rw [show C * (L * (B : ℝ))^2 = C * L^2 * (B : ℝ)^2 by ring] at hSize
    exact hSize
  · intro p hp i c x hx
    let X := SimonFluxChartInputs D (SimonFluxCoordinate (finrank ℝ (SimonFluxLowJet E n d)) n d l) (s+1)
    let H := H^{((s+1 : ℕ) : ℝ)}(Vec l)
    let Y := Fin D.count → Fin d → H
    let u : Point n → X := T.jetInput D e hm
    let chart : Y →L[ℝ] (Fin d → H) := ContinuousLinearMap.proj i
    let component : (Fin d → H) →L[ℝ] H := ContinuousLinearMap.proj c
    let realEval : H →L[ℝ] ℝ :=
      Complex.reCLM.comp ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x).restrictScalars ℝ)
    let ev : Y →L[ℝ] ℝ := realEval.comp (component.comp chart)
    let J (j : Fin (n+1)) (q : Point n) := simonHighBaseCurrentRemainder v hk j (D.index i) x
      (simonTranslationCovariantTrialJet A T.center T.label T.field q (D.index i) x) (EuclideanSpace.single c 1)
    have hNear (q : Point n) (hq : q ∈ cylinder n R) : ‖u q‖ < t :=
      (norm_fst_le (Z T q)).trans_lt ((norm_le_of_tripleHolder hq hB hZ).trans_lt
        (hNearBound.trans_le (min_le_left _ _)))
    have hEq (j : Fin (n+1)) : ev ∘ (M j ∘ u) =ᶠ[𝓝 p] J j := by
      have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
      filter_upwards [hOpen.mem_nhds hp] with q hq
      obtain ⟨hReal, hJet⟩ := T.represents_jetInput D e hm ξ hξ hq i x hx
      have he := hRep (u q) (hNear q hq) i c x hx hReal j
      change ev (M j (u q)) = J j q
      exact he.trans (congrArg (fun z : 𝒥 => simonHighBaseCurrentRemainder v hk j (D.index i) x z
        (EuclideanSpace.single c 1)) hJet)
    have hDiff : DifferentiableAt ℝ u p := (T.jetInput_derivative D e hm hp 0).1
    have hDerivative : (T.baseInput D e hm p) = fun j => p.1 • dirDeriv (coordDir n j) u p :=
      funext fun j => (T.jetInput_derivative D e hm hp j).2
    have hAt (j : Fin (n+1)) : DifferentiableAt ℝ (M j) (u p) :=
      ((hM j).1 (u p) (mem_ball_zero_iff.mpr (hNear p hp))).differentiableAt
    change ev (simonScaledEulerFlux (k-1) M (fun _ => 0) (u p, T.baseInput D e hm p)) = _
    exact (congrArg (fun z => ev (simonScaledEulerFlux (k-1) M (fun _ => 0) (u p,z))) hDerivative).trans
      (eval_simonScaledEulerFlux_of_eventuallyEq (k-1) M u hDiff hAt ev J hEq)

/-- The quadratic estimate and closed-core representation of the normalized
high base-current divergence on smooth trials. -/
theorem HasSimonGaugeModelGeometry.exists_highBaseDivergenceRemainder_mixedBounds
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
              simonHighBaseDivergenceRemainder v hk T.center T.label T.field p (D.index i) x
                (EuclideanSpace.single c 1) := by
  obtain ⟨V, K, hK, δ, hδ, h, _⟩ :=
    hg.exists_highBaseDivergenceRemainder_mixedBounds_and_difference chart D hk hmin hint horder hm
  exact ⟨V, K, hK, δ, hδ, h⟩

end
end Schauder.Analyticity
