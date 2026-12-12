import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularTaylorFlux
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceCover
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTrialNorm

/-! # The angular Taylor divergence on smooth admissible trials -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

/-- The ordinary coordinate divergence of the Taylor flux density. -/
def simonHighAngularDivergenceRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (c : Fin d) (x : Vec l) : ℝ :=
  ∑ j : Fin l, lineDeriv ℝ (fun y => simonHighAngularFluxRemainder v hk i y
    (simonTranslationCovariantTrialJet A a b H p i y) j c) x (EuclideanSpace.single j 1)

variable [CompactSpace Γ]

open private fluxHolder_comp from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 1300 in
set_option cleanup.letToHave false in
/-- The chart divergence of the angular Taylor remainder has a quadratic
bound and a two-trial mixed Hölder bound, with its exact pointwise formula. -/
theorem HasSimonGaugeModelGeometry.exists_highAngularDivergenceRemainder_mixedBounds_and_difference
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s) (hm : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n →
          Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)),
      ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
        (∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm s α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, ∀ i c x, x ∈ ball (D.center i) (D.radius i) →
            (chartBesselPointEvalL hm (Nat.cast_nonneg s) x (V T p i c)).re =
              simonHighAngularDivergenceRemainder v hk T.center T.label T.field p (D.index i) c x) ∧
        ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonTranslationTrial A hs k n R) (B Δ : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm s α ≤ (B : ℝ≥0∞) → S.mixedSeminorm s α ≤ (B : ℝ≥0∞) →
          T.mixedDifference S s α ≤ (Δ : ℝ≥0∞) →
          cylHolder α R (fun p => V T p - V S p) ≤ ENNReal.ofReal (K * (B : ℝ) * (Δ : ℝ)) := by
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hs k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ, hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  have hm' : finrank ℝ (Vec l) < 2 * ((s + 1 : ℕ) : ℝ) := by
    push_cast
    linarith only [hm]
  obtain ⟨r, F, hr, hF, hEval⟩ := hg.exists_translationSourceAreaLift_on_cover chart D hk hmin hint (s+1) hm'
  obtain ⟨G⟩ := exists_simonAngularFluxEstimate_of_areaLift D hs v hv hk (s+1) hm' ξ hr F hF hEval
  obtain ⟨K, hK, δ, hδ, hG⟩ :=
    G.exists_mixedBound_angularDivergence_for_triples D hs horder v hk e hm hm' ξ hξ
  obtain ⟨L, hL, hDiff⟩ := G.mixedDifference_for_triples D hs horder v hk e hm' ξ
  let divergence := D.angularFluxDivergenceArrayCLM s
  let flux {R : ℝ} (T : SimonTranslationTrial A hs k n R) (p : Point n) :=
    G.remainder (D.angularFluxInputCLM hs k n s e hm'
      ((T.label p, fderiv ℝ T.center p, p.1 • fderiv ℝ T.label p), T.lift (s+2) p,
        T.weightedGradient (s+1) p))
  let Kdiff := ‖divergence‖ * (G.bound * L^2)
  refine ⟨fun T p => divergence (flux T p), max K Kdiff, hK.trans (le_max_left _ _),
    min δ (G.radius / L), lt_min hδ (div_pos G.radius_pos hL), ?_, ?_⟩
  · intro α R T B hSmall hT
    obtain ⟨hNorm, hPoint⟩ := hG α R B (hSmall.trans_le (min_le_left _ _)) (T.sobolevHeight s) T.center T.label
      (T.angularGradient s) (T.mixedHessian s) (T.angularHessian s) (T.lift (s+2))
      (T.weightedGradient (s+1)) hT ((T.smooth_divided_sobolevHeight s).of_le (by simp))
        (fun p hp => T.lower_lift_eq_divided_sobolevHeight (by omega) hp)
        (fun _ _ => rfl) (fun p hp j => T.lower_weightedGradient_eq_rCylGradient (by omega) hp j)
        (fun _ _ _ => rfl)
    refine ⟨hNorm.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (le_max_left K Kdiff) (sq_nonneg _))), ?_⟩
    intro p hp i c x hx
    obtain ⟨χ, w, hχ, hw, hVal, hGrad⟩ := T.exists_representatives (s+2) (s+1) hp
    have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
    have hH (θ : Γ) : DifferentiableAt ℝ (fun y => T.field y θ) p :=
      (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).differentiableAt.comp p
        ((T.smoothField.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp))
    refine (hPoint p hp χ w hχ hw i c x hx).trans ?_
    apply Finset.sum_congr rfl
    intro j _
    apply Filter.EventuallyEq.lineDeriv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have hy' := closedBall_subset_simonAngularSource D i (ball_subset_closedBall hy)
    have hz := simonTranslationCovariantTrialJet_eq_triple hs T.center T.label T.field hp.1.1 χ w
      hVal hGrad hH (D.index i) hy'
    exact congrArg (fun z =>
      let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) y)
      simonAngularFluxComponent A (D.index i) y (J z - J 0 - fderiv ℝ J 0 z) j c) hz.symm
  · intro α R T S B Δ hSmall hT hS hTS
    let trial (b : Bool) : SimonTranslationTrial A hs k n R := if b then T else S
    have hSize (b : Bool) : (trial b).mixedSeminorm s α ≤ (B : ℝ≥0∞) := by
      cases b
      · exact hS
      · exact hT
    have hRadius : L * (B : ℝ) < G.radius := by
      rw [mul_comm]
      exact (lt_div_iff₀ hL).mp (hSmall.trans_le (min_le_right _ _))
    obtain ⟨_, hFlux⟩ := hDiff α R B Δ (fun b => (trial b).sobolevHeight s) (fun b => (trial b).center)
      (fun b => (trial b).label) (fun b => (trial b).angularGradient s) (fun b => (trial b).mixedHessian s)
      (fun b => (trial b).angularHessian s) (fun b => (trial b).lift (s+2))
      (fun b => (trial b).weightedGradient (s+1)) hSize hTS
      (fun b => (trial b).smoothCenter.differentiableOn (by simp))
      (fun b => (trial b).smoothLabel.differentiableOn (by simp))
      (fun b => ((trial b).smooth_divided_sobolevHeight s).of_le (by simp))
      (fun b p hp => (trial b).lower_lift_eq_divided_sobolevHeight (by omega) hp)
      (fun _ _ _ => rfl) (fun b p hp j => (trial b).lower_weightedGradient_eq_rCylGradient (by omega) hp j)
      (fun _ _ _ _ => rfl) hRadius
    have hFlux' : cylHolder α R (fun p => flux T p - flux S p) ≤
        ENNReal.ofReal ((G.bound * L^2) * (B : ℝ) * (Δ : ℝ)) := hFlux
    calc
      _ = cylHolder α R (fun p => divergence (flux T p - flux S p)) := by simp only [map_sub]
      _ ≤ ENNReal.ofReal (‖divergence‖ * ((G.bound * L^2) * (B : ℝ) * (Δ : ℝ))) :=
        fluxHolder_comp divergence α R _ hFlux'
      _ = ENNReal.ofReal (Kdiff * (B : ℝ) * (Δ : ℝ)) := by
        simp only [Kdiff, mul_assoc]
      _ ≤ ENNReal.ofReal (max K Kdiff * (B : ℝ) * (Δ : ℝ)) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right K Kdiff) B.coe_nonneg) Δ.coe_nonneg)

/-- The quadratic angular-divergence bound on the prescribed chart cover. -/
theorem HasSimonGaugeModelGeometry.exists_highAngularDivergenceRemainder_mixedBounds
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (D : AnnularChartCover A) (hv : v 0 = 0) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    (horder : 2 ≤ s) (hm : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ (V : {R : ℝ} → SimonTranslationTrial A hs k n R → Point n →
          Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)),
      ∃ K ≥ (0 : ℝ), ∃ δ > 0,
        ∀ (α : ℝ≥0) {R : ℝ} (T : SimonTranslationTrial A hs k n R) (B : ℝ≥0),
          (B : ℝ) < δ → T.mixedSeminorm s α ≤ (B : ℝ≥0∞) →
          cylHolder α R (V T) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
          ∀ p ∈ cylinder n R, ∀ i c x, x ∈ ball (D.center i) (D.radius i) →
            (chartBesselPointEvalL hm (Nat.cast_nonneg s) x (V T p i c)).re =
              simonHighAngularDivergenceRemainder v hk T.center T.label T.field p (D.index i) c x := by
  obtain ⟨V, K, hK, δ, hδ, hBounds, _⟩ :=
    hg.exists_highAngularDivergenceRemainder_mixedBounds_and_difference chart D hv hk hmin hint horder hm
  exact ⟨V, K, hK, δ, hδ, hBounds⟩

end
end Schauder.Analyticity
