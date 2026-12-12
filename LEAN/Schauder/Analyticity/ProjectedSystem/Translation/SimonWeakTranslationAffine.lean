import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineApproximation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationAffineSmooth

/-! # The affine part of the physical translation flux on weak triples -/

namespace Schauder.Analyticity
open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace InnerProductSpace Topology
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

/-- The conical divergence of the affine terms of the full geometric area current
is precisely the Gram pairing of the scaled translation operator for every weak
mixed-space triple. The argument uses approximation only of the two-jet at the
single positive-radius point in the statement. -/
theorem HasSimonGaugeModelGeometry.weakTranslationAffine
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    (i : Fin (finrank ℝ (Vec d))) (c : Fin (n+1) → ℝ)
    (L : Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) →L[ℝ] ℝ)
    (M : Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) → ℝ)
    (hM₀ : ∀ j, M j 0 = 0) (hM' : ∀ j, HasFDerivAt (𝕜 := ℝ) (M j) 0 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hfull : ∀ j x, ‖x‖ < δ →
      (∀ a y, y ∈ closedBall (D.center a) (D.radius a) → ∀ t,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)).re : ℂ) =
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)) →
      simonWeakTranslationFullMoment D v hk hm ξ j (stdOrthonormalBasis ℝ (Vec d) i) x =
        c j + L j x + M j x)
    {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) {p : Point n} (hp : p ∈ cylinder n R) :
    let Z := D.weakTranslationDivergenceInput hs e hm T.height T.center T.label p
    (l : ℝ) * (c 0 + L 0 Z.1) + ∑ j, L j (Z.2 j) =
      ⟪stdOrthonormalBasis ℝ (Vec d) i,
        simonTranslationGramOperator A hs (p.1 • translationOp k T.center p)⟫_ℝ := by
  intro Z
  let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)
  let F (x : X × (Fin (n+1) → X)) := (l:ℝ) * (c 0 + L 0 x.1) + ∑ j, L j (x.2 j)
  have hF : Continuous F := (continuous_const.mul (continuous_const.add
    ((L 0).continuous.comp continuous_fst))).add (continuous_finsetSum _ fun j _ =>
      (L j).continuous.comp ((continuous_apply j).comp continuous_snd))
  obtain ⟨S,hZ,hmodel⟩ := T.exists_tendsto_smooth_translation_jets (hs := hs) D e hm hp
  have he (r) : F ((S r).jetInput D e hm p,(S r).baseInput D e hm p) =
      ⟪stdOrthonormalBasis ℝ (Vec d) i,simonTranslationGramOperator A hs (p.1 • translationOp k T.center p)⟫_ℝ := by
    rw [← hmodel r]
    exact hg.weakTranslationAffine_smooth hU h₀ hv chart D hk hl hcone hm e ξ hξ i c L M hM₀ hM' hδ hfull (S r) hp
  exact tendsto_nhds_unique (hF.continuousAt.tendsto.comp hZ) (tendsto_const_nhds.congr (fun r => (he r).symm))

end
end Schauder.Analyticity
