import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMixed
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFlux

/-! # Quadratic base Hölder control of the actual translation-current Taylor moment -/

namespace Schauder.Analyticity

open BesselPotentialSpace MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

open private norm_le_of_cylHolder_le_at from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalTrace
open private exists_fluxInputScale from Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFlux

/-- Quadratic size and base Hölder increments of the tested Taylor current, with
constants fixed before the choice of slice, excess, cylinder and Hölder exponent. -/
def HasPhysicalTranslationMomentBound (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k=l+1) (s : ℕ)
    (j : Fin (n+1)) (w : Vec d) : Prop :=
  ∃ K ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
      {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
      (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q),
      0 < τ → τ ≤ 1 → ∀ {α : ℝ≥0}, (α : ℝ) ≤ σ → σ ≤ 1 →
      0 ≤ ε → 0 ≤ C → (∀ t, 0 ≤ Cs t) → ∀ {F : ℝ}, 0 ≤ F →
      ∀ {χ : ball (0 : Vec n) τ → SmoothNormalSection A},
      (∀ y θ, ((χ y).val θ).val = (q y).normal θ) →
      FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε) →
      let B := (18*(C+Cs s)+3*F)*ε
      B < δ →
        cylHolder α (τ/16) (fun p => simonTranslationTaylorMoment D v hk j w
          (fun i => S.realizedCovariantAreaFirstJet (D.index i) p)) ≤ ENNReal.ofReal (K*B^2)

set_option maxSynthPendingDepth 5 in
set_option maxHeartbeats 3500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 160000 in
set_option maxRecDepth 1400 in
set_option cleanup.letToHave false in
/-- The finite-cover analytic lift gives the actual integrated center-slot remainder on
a Simon slice, including its two-point increments right up to arbitrarily small radii. -/
theorem hasPhysicalTranslationMomentBound_of_areaLift (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hk : k=l+1) (s : ℕ) (hm : finrank ℝ (Vec l) < 2*((s+1 : ℕ) : ℝ))
    (j : Fin (n+1)) (w : Vec d) {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l → H^{((s+1 : ℕ):ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i, ∀ z ∈ ball 0 r, ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a,
      (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (fderiv ℝ (F i) z a)).re =
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    HasPhysicalTranslationMomentBound D hsphere v hk s j w := by
  let E := ↥(linkDegreeOneSubspace A k)
  let _ : FiniteDimensional ℝ E := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let e := Module.finBasis ℝ (SimonFluxLowJet E n d)
  obtain ⟨ξ,hξ⟩ := exists_simonFluxCoordinate_vectors (l := l) e
  obtain ⟨M,K,hK,δ,hδ,_,_,_,hM,hEst⟩ := exists_simonTranslationTaylorMoment_estimate
    D v hk hm ξ j w hr F hF hEval
  let T := D.angularFluxInputCLM hsphere k n s e hm
  obtain ⟨L,hL,hT⟩ := exists_fluxInputScale (X := SimonFluxSobolevInput A k n s)
    (Y := Fin D.count → SimonFluxCoordinate (finrank ℝ (SimonFluxLowJet E n d)) n d l →
      H^{((s+1 : ℕ) : ℝ)}(Vec l)) T
  refine ⟨K*L^2,mul_nonneg hK (sq_nonneg L),δ/L,div_pos hδ hL,?_⟩
  intro chart V Φ b bounds σ τ ε R C Cs q S hτ hτ₁ α hασ hσ₁ hε hC hCs H hH χ hχ hFrozen B hSmall
  let u := fun p : Point n => T (S.fluxSobolevInput s p)
  have hB : 0 ≤ B := mul_nonneg (add_nonneg
    (mul_nonneg (by norm_num) (add_nonneg hC (hCs s))) (mul_nonneg (by norm_num) hH)) hε
  have hLB := mul_nonneg hL.le hB
  have hSmall' : L*B < δ := (mul_comm L B).trans_lt ((lt_div_iff₀ hL).mp hSmall)
  have hRaw := S.cylHolder_fluxSobolevInput s hτ hτ₁ hασ hσ₁ hε hC hCs hH hχ hFrozen
  have hu : cylHolder α (τ/16) u ≤ ENNReal.ofReal (L*B) := hT α (τ/16) B (S.fluxSobolevInput s) hB hRaw
  have h := (hEst α (τ/16) (L*B) 0 u u hLB hSmall' le_rfl hu hu (by simp [cylHolder,cylSup])).1
  have heq p (hp : p ∈ cylinder n (τ/16)) : M (u p) = simonTranslationTaylorMoment D v hk j w
      (fun i => S.realizedCovariantAreaFirstJet (D.index i) p) := by
    let jet i x := S.realizedCovariantAreaFirstJet (D.index i) p x
    have he (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) (a) :
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i a) =
          (simonFluxJetCoordinates e (jet i x) a : ℂ) :=
      S.angularFluxInputCLM_eval D s e hm hτ hχ hp i hx a
    refine (hM (u p) ((norm_le_of_cylHolder_le_at hLB hu hp).trans_lt hSmall') (fun i x hx a => ?_)).trans ?_
    · rw [he i x hx a,Complex.ofReal_re]
    · apply simonTranslationTaylorMoment_congr D v hk j w
      intro i x hx
      change chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (u p i) x = jet i x
      simp only [chartBesselRealJet,he i x hx,Complex.ofReal_re,hξ]
  exact (cylHolder_congr α (τ/16) (fun p hp => (heq p hp).symm)).trans_le
    (h.trans_eq (by congr 1; ring))

end
end Schauder.Analyticity
