import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsCore
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! # The weighted chart input differentiates the normalized area jet -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

private theorem lowerLinkSobolevCLM_lowerLinkSobolevCLM {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) (u : LinkSobolev A c) :
    lowerLinkSobolevCLM A hab (lowerLinkSobolevCLM A hbc u) =
      lowerLinkSobolevCLM A (hab.trans hbc) u := by
  apply Subtype.ext
  rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val]
  exact lowerLinkJet_lowerLinkSobolevCLM A hab hbc u

private theorem dirDeriv_comp_clm {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {f : Point n → X} {p : Point n} (hf : DifferentiableAt ℝ f p)
    (a : Point n) :
    dirDeriv a (fun q => T (f q)) p = T (dirDeriv a f p) := by
  change fderiv ℝ (T ∘ f) p a = T (fderiv ℝ f p a)
  rw [T.fderiv_comp_left hf, ContinuousLinearMap.comp_apply]

set_option maxHeartbeats 2000000 in
/-- Differentiate the divided-height lift and the corrected base-height slots
at the orders used by chart localization. -/
private theorem weightedHeightDerivatives {R : ℝ} {p : Point n} (hp : p ∈ cylinder n R)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (zH : Point n → LinkSobolev A (s+1)) (Q : Point n → LinkSobolev A (s+3))
    (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
    (hq : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • zH y) (cylinder n R))
    (hQ : ∀ y ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (Q y) = y.1⁻¹ • zH y)
    (hG : ∀ y ∈ cylinder n R, ∀ j,
      lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G y j) =
        rCylGradient (fun t => t.1⁻¹ • zH t) y j)
    (hQD : DifferentiableAt ℝ (fun y => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (Q y)) p)
    (a : Fin (n+1)) :
    G p a = p.1 • dirDeriv (coordDir n a)
      (fun y => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (Q y)) p ∧
    ∀ j, weightedHessian zH p a j - (coordDir n j).1 •
      lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G p a) =
        p.1 • dirDeriv (coordDir n a)
          (fun y => lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G y j)) p := by
  let q (y : Point n) := y.1⁻¹ • zH y
  let K := lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega)
  let L := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ cylinder n R := hOpen.mem_nhds hp
  have hqD : ContDiffAt ℝ 2 q p := hq.contDiffAt (hOpen.mem_nhds hp)
  have hq₁ := hqD.differentiableAt (by norm_num)
  have hq₂ := (hqD.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hKQ : (fun y => K (L (Q y))) =ᶠ[𝓝 p] q :=
    hnear.mono fun y hy => (lowerLinkSobolevCLM_lowerLinkSobolevCLM _ _ _).trans (hQ y hy)
  refine ⟨?_, fun j => ?_⟩
  · apply lowerLinkSobolevCLM_injective A hsphere (show s+1 ≤ s+2 by omega)
    change K (G p a) = K (p.1 • dirDeriv (coordDir n a) (fun y => L (Q y)) p)
    rw [hG p hp a, map_smul, ← dirDeriv_comp_clm K hQD]
    change p.1 • fderiv ℝ q p (coordDir n a) = p.1 • fderiv ℝ (fun y => K (L (Q y))) p (coordDir n a)
    rw [hKQ.fderiv_eq]
  · let W (j : Fin (n+1)) (y : Point n) := rCylGradient q y j
    let ev := ContinuousLinearMap.apply ℝ (LinkSobolev A (s+1)) (coordDir n j)
    let ρ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
    have hW : DifferentiableAt ℝ (W j) p :=
      ρ.differentiableAt.smul (ev.differentiableAt.comp p hq₂)
    have hKj : (fun y => K (G y j)) =ᶠ[𝓝 p] W j :=
      hnear.mono fun y hy => hG y hy j
    have hh : dirDeriv (coordDir n j) zH =ᶠ[𝓝 p]
        (fun y => W j y + (coordDir n j).1 • q y) := by
      refine hnear.mono fun y hy => ?_
      have hyNear := hOpen.mem_nhds hy
      have hzh : zH =ᶠ[𝓝 y] fun t => t.1 • q t := by
        filter_upwards [hyNear] with t ht
        exact (smul_inv_smul₀ ht.1.1.ne' (zH t)).symm
      have hd : DifferentiableAt ℝ q y := (hq.contDiffAt hyNear).differentiableAt (by norm_num)
      have h := (ρ.hasFDerivAt (x := y)).smul hd.hasFDerivAt
      change HasFDerivAt (fun t : Point n => t.1 • q t) _ y at h
      change fderiv ℝ zH y (coordDir n j) = _
      rw [hzh.fderiv_eq]
      exact DFunLike.congr_fun h.fderiv (coordDir n j)
    change p.1 • fderiv ℝ (dirDeriv (coordDir n j) zH) p (coordDir n a) -
        (coordDir n j).1 • K (G p a) =
      p.1 • fderiv ℝ (fun y => K (G y j)) p (coordDir n a)
    rw [hh.fderiv_eq, hKj.fderiv_eq, hG p hp a]
    have hc : DifferentiableAt ℝ (fun y => (coordDir n j).1 • q y) p :=
      hq₁.const_smul (coordDir n j).1
    rw [fderiv_fun_add hW hc, fderiv_fun_const_smul hq₁ (coordDir n j).1]
    change p.1 • (fderiv ℝ (W j) p (coordDir n a) +
      (coordDir n j).1 • fderiv ℝ q p (coordDir n a)) -
      (coordDir n j).1 • (p.1 • fderiv ℝ q p (coordDir n a)) =
      p.1 • fderiv ℝ (W j) p (coordDir n a)
    rw [smul_add, smul_comm p.1 (coordDir n j).1, add_sub_cancel_right]

set_option maxHeartbeats 1600000 in
/-- On the open cylinder the weighted chart array is the actual radius-weighted
directional derivative of the normalized chart array, in the same Sobolev space.
The lift equalities identify its angular slots by injectivity of order reduction. -/
theorem AnnularChartCover.translationDivergenceBaseInput_eq_weighted_derivative
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+1)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (Q : Point n → LinkSobolev A (s+3)) (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
    {R : ℝ} {p : Point n} (hp : p ∈ cylinder n R)
    (h₀ : ContDiffAt ℝ 2 z₀ p) (h₁ : ContDiffAt ℝ 2 z₁ p)
    (hq : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • zH y) (cylinder n R))
    (hQ : ∀ y ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (Q y) = y.1⁻¹ • zH y)
    (hG : ∀ y ∈ cylinder n R, ∀ j,
      lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G y j) =
        rCylGradient (fun t => t.1⁻¹ • zH t) y j)
    (hQD : DifferentiableAt ℝ (fun y => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (Q y)) p)
    (a : Fin (n+1)) :
    DifferentiableAt ℝ (D.translationDivergenceJetInput hsphere e hm z₀ z₁ Q G) p ∧
      D.translationDivergenceBaseInput hsphere e hm zH z₀ z₁ G p a =
        p.1 • dirDeriv (coordDir n a) (D.translationDivergenceJetInput hsphere e hm z₀ z₁ Q G) p := by
  let K := lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega)
  let L := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let q (y : Point n) := y.1⁻¹ • zH y
  let low (y : Point n) := (z₁ y, fderiv ℝ z₀ y, y.1 • fderiv ℝ z₁ y)
  let u : Point n → SimonFluxSobolevInput A k n s := fun y => (low y,L (Q y),fun j => K (G y j))
  let X : SimonWeightedBaseBlocks A k n (s+1) :=
    (rCylGradient z₁ p, weightedHessian z₀ p, rSqCylHessian z₁ p, weightedHessian zH p, G p)
  let v := simonWeightedBaseInputCLM A k n (s+1) X a
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hnear : ∀ᶠ y in 𝓝 p, y ∈ cylinder n R := hOpen.mem_nhds hp
  have hq₂ := ((hq.contDiffAt (hOpen.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  let ρ := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hLowD : DifferentiableAt ℝ low p :=
    (h₁.differentiableAt (by norm_num)).prodMk
      (((h₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).prodMk
        (ρ.differentiableAt.smul ((h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)))
  have hGD (j : Fin (n+1)) : DifferentiableAt ℝ (fun y => K (G y j)) p := by
    let ev := ContinuousLinearMap.apply ℝ (LinkSobolev A (s+1)) (coordDir n j)
    have hW : DifferentiableAt ℝ (fun y => y.1 • ev (fderiv ℝ q y)) p :=
      ρ.differentiableAt.smul (ev.differentiableAt.comp p hq₂)
    exact hW.congr_of_eventuallyEq (hnear.mono fun y hy => hG y hy j)
  have hGD' := hasFDerivAt_pi.mpr (fun j => (hGD j).hasFDerivAt)
  have hu := hLowD.hasFDerivAt.prodMk (hQD.hasFDerivAt.prodMk hGD')
  have hv := weightedHeightDerivatives hp hsphere zH Q G hq hQ hG hQD a
  refine ⟨T.differentiableAt.comp p hu.differentiableAt, ?_⟩
  change T v = p.1 • dirDeriv (coordDir n a) (fun y => T (u y)) p
  rw [dirDeriv_comp_clm T hu.differentiableAt, ← map_smul]
  apply congrArg T
  have hvLow := simonWeightedBaseInputCLM_low_eq_derivative A k (s+1) z₀ z₁
    (weightedHessian zH p) (G p) h₀ h₁ a
  change v = p.1 • fderiv ℝ u p (coordDir n a)
  rw [hu.fderiv]
  refine Prod.ext hvLow (Prod.ext hv.1 ?_)
  funext j
  exact hv.2 j

set_option maxHeartbeats 900000 in
/-- Lowering the angular lifts does not change the normalized jet on a chart core. -/
theorem AnnularChartCover.translationDivergenceJetInput_eval
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (Q : Point n → LinkSobolev A (s+3)) (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
    (p : Point n) (χ : SmoothNormalSection A) (w : Fin (n+1) → SmoothNormalSection A)
    (hχ : Q p = smoothLinkSobolev A hsphere (s+3) χ)
    (hw : ∀ j, G p j = smoothLinkSobolev A hsphere (s+2) (w j))
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (t : SimonFluxCoordinate b₀ n d l) :
    chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x
      (D.translationDivergenceJetInput hsphere e hm z₀ z₁ Q G p i t) =
      (simonFluxJetCoordinates e (simonAngularFluxTripleJet
        (z₁ p,fderiv ℝ z₀ p,p.1 • fderiv ℝ z₁ p) χ w (D.index i) x) t : ℂ) := by
  let low := (z₁ p,fderiv ℝ z₀ p,p.1 • fderiv ℝ z₁ p)
  have he : lowerSimonFluxSobolevInputCLM A k n s (low,Q p,G p) =
      (low,smoothLinkSobolev A hsphere (s+2) χ,fun j => smoothLinkSobolev A hsphere (s+1) (w j)) := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change lowerLinkSobolevCLM A _ (Q p) = _
      rw [hχ, lowerLinkSobolevCLM_smoothLinkSobolev]
    · funext j
      change lowerLinkSobolevCLM A _ (G p j) = _
      rw [hw, lowerLinkSobolevCLM_smoothLinkSobolev]
  unfold translationDivergenceJetInput
  change chartBesselPointEvalL hm _ x (D.angularFluxInputCLM hsphere k n s e hm
    (lowerSimonFluxSobolevInputCLM A k n s (low,Q p,G p)) i t) = _
  rw [he]
  exact D.angularFluxInputCLM_eval_triple hsphere e hm low χ w i hx t

end
end Schauder.Analyticity
