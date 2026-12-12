import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization

/-! # Real angular jets of weak translation trials on a chart core -/

namespace Schauder.Analyticity
open BesselPotentialSpace Metric Module Set
open scoped BesselPotentialSpace
noncomputable section

variable {l d n k s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1200000

/-- At a single base point smooth angular data are dense in the three Sobolev
slots of the covariant jet. The low coefficients are kept fixed. -/
theorem denseRange_simonSmoothAngularInputs (hs : ∀ θ : Γ, ‖θ.val‖=1) :
    DenseRange (fun z : SmoothNormalSection A × (Fin (n+1) → SmoothNormalSection A) =>
      (smoothLinkSobolev A hs (s+2) z.1,fun j => smoothLinkSobolev A hs (s+1) (z.2 j))) :=
  (denseRange_smoothLinkSobolev A hs (s+2)).prodMap
    (DenseRange.piMap (fun _ : Fin (n+1) => denseRange_smoothLinkSobolev A hs (s+1)))

/-- The real Sobolev fields have real point evaluations on each closed core,
including their normal angular derivative. -/
theorem AnnularChartCover.angularFluxInputCLM_eval_real (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (z : SimonFluxSobolevInput A k n s)
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (a : SimonFluxCoordinate b₀ n d l) :
    let c := chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (D.angularFluxInputCLM hs k n s e hm z i a)
    ((c.re : ℝ) : ℂ) = c := by
  let v (y : LinkSobolev A (s+2) × (Fin (n+1) → LinkSobolev A (s+1))) :=
    chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (D.angularFluxInputCLM hs k n s e hm (z.1,y) i a)
  have hv : Continuous v := (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x).continuous.comp
    ((continuous_apply a).comp ((continuous_apply i).comp
      ((D.angularFluxInputCLM hs k n s e hm).continuous.comp (continuous_const.prodMk continuous_id))))
  refine (denseRange_simonSmoothAngularInputs (n := n) (s := s) hs).induction_on z.2
    (p := fun y => ((v y).re : ℂ) = v y)
    (isClosed_eq (Complex.continuous_ofReal.comp (Complex.continuous_re.comp hv)) hv) ?_
  intro y
  dsimp only [v]
  rw [D.angularFluxInputCLM_eval_triple hs e hm z.1 y.1 y.2 i hx a,Complex.ofReal_re]

/-- A closed-core evaluator for the physical weak first jet. Its agreement
on smooth angular sections determines it on the whole angular Sobolev space. -/
def AnnularChartCover.weakTranslationJetL (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (i : Fin D.count) (x : Vec l) :
    SimonFluxSobolevInput A k n s →L[ℝ] SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l :=
  let ev := Complex.reCLM.comp ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x).restrictScalars ℝ)
  let atChart := (ContinuousLinearMap.proj i).comp (D.angularFluxInputCLM hs k n s e hm)
  ∑ t, ((ev.comp ((ContinuousLinearMap.proj t).comp atChart)).smulRight (ξ t))

theorem AnnularChartCover.weakTranslationJetL_apply (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (ξ) (i : Fin D.count) (x : Vec l) (z) :
    D.weakTranslationJetL hs e hm ξ i x z = chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ
      (D.angularFluxInputCLM hs k n s e hm z i) x := by
  simp [weakTranslationJetL,chartBesselRealJet]

theorem AnnularChartCover.weakTranslationJetL_smooth (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1) (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (ξ)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d) (u : SmoothNormalSection A)
    (w : Fin (n+1) → SmoothNormalSection A) :
    D.weakTranslationJetL hs e hm ξ i x (g,smoothLinkSobolev A hs (s+2) u,
      fun j => smoothLinkSobolev A hs (s+1) (w j)) = simonAngularFluxTripleJet g u w (D.index i) x := by
  rw [D.weakTranslationJetL_apply]
  simp only [chartBesselRealJet,D.angularFluxInputCLM_eval_triple hs e hm g u w i hx,Complex.ofReal_re,hξ]

end
end Schauder.Analyticity
