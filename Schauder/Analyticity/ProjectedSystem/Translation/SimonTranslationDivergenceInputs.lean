import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsCore

/-! # Simultaneous mixed control of the translation divergence chart inputs -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

open private weightedHessian_eq_radial_cylGradient derivativeCoordinates_fderiv derivativeCoordinates
  from Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit
open private exists_tripleChartScale from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

private theorem gradient_sub_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : Point n → E) {p : Point n} (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) :
    cylGradient (u - v) p = cylGradient u p - cylGradient v p := by
  refine PiLp.ext fun j => ?_
  change fderiv ℝ (u - v) p (coordDir n j) = fderiv ℝ u p (coordDir n j) - fderiv ℝ v p (coordDir n j)
  rw [fderiv_sub hu hv, sub_apply]

private theorem weightedHessian_sub_at {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u v : Point n → E) {p : Point n} (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) :
    weightedHessian (u - v) p = weightedHessian u p - weightedHessian v p := by
  have huv : ContDiffAt ℝ 2 (u - v) p := hu.sub hv
  rw [weightedHessian_eq_radial_cylGradient huv,
    weightedHessian_eq_radial_cylGradient hu, weightedHessian_eq_radial_cylGradient hv]
  have hd {f : Point n → E} (hf : ContDiffAt ℝ 2 f p) :
      DifferentiableAt ℝ (cylGradient f) p := by
    rw [← derivativeCoordinates_fderiv]
    exact (derivativeCoordinates n E).differentiableAt.comp p
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hnear {f : Point n → E} (hf : ContDiffAt ℝ 2 f p) :
      ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f x := by
    exact hf.eventually (by simp) |>.mono fun _ hx => hx.differentiableAt (by simp)
  have he : cylGradient (u - v) =ᶠ[𝓝 p] cylGradient u - cylGradient v :=
    (hnear hu).mp ((hnear hv).mono fun q hq hq' => gradient_sub_at u v hq' hq)
  refine PiLp.ext fun a => ?_
  change p.1 • fderiv ℝ (cylGradient (u - v)) p (coordDir n a) =
    p.1 • fderiv ℝ (cylGradient u) p (coordDir n a) - p.1 • fderiv ℝ (cylGradient v) p (coordDir n a)
  rw [he.fderiv_eq, fderiv_sub (hd hu) (hd hv), sub_apply, smul_sub]

set_option maxHeartbeats 3500000 in
/-- The common chart order controls each jet and its weighted base derivatives
by the mixed norm at the same order, including for the difference of two triples.
The two members of each chart pair use one localization map. -/
theorem AnnularChartCover.exists_mixedBounds_divergenceInputs (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s+1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0)
      (zH : Bool → Point n → LinkSobolev A (s+1)) (z₀ : Bool → Point n → Vec d)
      (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U : Bool → Point n → LinkTensorSobolev A 1 (s+1))
      (M : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 (s+1)))
      (H : Bool → Point n → LinkTensorSobolev A 2 (s+1)) (Q : Bool → Point n → LinkSobolev A (s+3))
      (G : Bool → Point n → Fin (n+1) → LinkSobolev A (s+2)),
      (∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U b) (M b) (H b) ≤ (B : ℝ≥0∞)) →
      cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U true - U false) (M true - M false) (H true - H false) ≤ (Δ : ℝ≥0∞) →
      (∀ b, ContDiffOn ℝ 2 (z₀ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (z₁ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R)) →
      (∀ b, ∀ p ∈ cylinder n R,
        lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (Q b p) = p.1⁻¹ • zH b p) →
      (∀ b, ∀ p ∈ cylinder n R, H b p = linkTensorDerivativeCLM A hsphere 2 (s+1) (Q b p) +
        metricLinkTensorCLM A hsphere (s+1) (dirDeriv (radialDir n) (zH b) p)) →
      (∀ b, ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G b p j) =
        rCylGradient (fun y => y.1⁻¹ • zH b y) p j) →
      (∀ b, ∀ p ∈ cylinder n R, ∀ j, M b p j = linkTensorDerivativeCLM A hsphere 1 (s+1) (G b p j)) →
      let Z (b : Bool) (p : Point n) :=
        (D.translationDivergenceJetInput hsphere e hm (z₀ b) (z₁ b) (Q b) (G b) p,
          D.translationDivergenceBaseInput hsphere e hm (zH b) (z₀ b) (z₁ b) (G b) p)
      (∀ b, cylHolder α R (Z b) ≤ ENNReal.ofReal (L * (B : ℝ))) ∧
        cylHolder α R (fun p => Z true p - Z false p) ≤ ENNReal.ofReal (L * (Δ : ℝ)) := by
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let V : (Fin (n+1) → SimonFluxSobolevInput A k n s) →L[ℝ]
      (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)) :=
    ContinuousLinearMap.pi fun a => T.comp (ContinuousLinearMap.proj a)
  let L₀ := T.comp (lowerSimonFluxSobolevInputCLM A k n s)
  obtain ⟨K,hK⟩ := exists_weightedBaseInput_cylHolder_le A k n (s+1) hsphere
  obtain ⟨C₁,hC₁,h₁bound⟩ := exists_tripleChartScale L₀ (simonAngularFluxInputConstant A k n (s+1))
  obtain ⟨C₂,hC₂,h₂bound⟩ := exists_tripleChartScale V K
  refine ⟨C₁+C₂, add_pos hC₁ hC₂, ?_⟩
  intro α R B Δ zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM Z
  have bound (b : ℝ≥0) (zH : Point n → LinkSobolev A (s+1)) (z₀ : Point n → Vec d)
      (z₁ : Point n → ↥(linkDegreeOneSubspace A k)) (U : Point n → LinkTensorSobolev A 1 (s+1))
      (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 (s+1)))
      (H : Point n → LinkTensorSobolev A 2 (s+1)) (Q : Point n → LinkSobolev A (s+3))
      (G : Point n → Fin (n+1) → LinkSobolev A (s+2))
      (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (b : ℝ≥0∞))
      (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
      (hQ : ∀ p ∈ cylinder n R, lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) (Q p) = p.1⁻¹ • zH p)
      (hH : ∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 (s+1) (Q p) +
        metricLinkTensorCLM A hsphere (s+1) (dirDeriv (radialDir n) zH p))
      (hG : ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) (G p j) =
        rCylGradient (fun y => y.1⁻¹ • zH y) p j)
      (hM : ∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 (s+1) (G p j)) :
      cylHolder α R (fun p => (D.translationDivergenceJetInput hsphere e hm z₀ z₁ Q G p,
        D.translationDivergenceBaseInput hsphere e hm zH z₀ z₁ G p)) ≤
        ENNReal.ofReal ((C₁+C₂) * (b : ℝ)) := by
    have hJet := h₁bound α R b _ (cylHolder_angularFluxInput_le_of_cylMinimalXOn hsphere hs α R hX hq hQ hH hG hM)
    have hBase := h₂bound α R b _ (hK α R b zH z₀ z₁ U M H G hX hq hG hM)
    refine (cylHolder_prod_le α R _ _).trans ((add_le_add hJet hBase).trans_eq ?_)
    rw [add_mul]
    exact (ENNReal.ofReal_add (mul_nonneg hC₁.le b.2) (mul_nonneg hC₂.le b.2)).symm
  refine ⟨fun b => bound B _ _ _ _ _ _ _ _ (hX b) (hq b) (hQ b) (hH b) (hG b) (hM b), ?_⟩
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  let q (b : Bool) (p : Point n) := p.1⁻¹ • zH b p
  have hqEq : (fun p => p.1⁻¹ • (zH true - zH false) p) = q true - q false := by
    funext p
    simp only [q, Pi.sub_apply, smul_sub]
  have hzH (b : Bool) : ContDiffOn ℝ 2 (zH b) (cylinder n R) :=
    (contDiff_fst.contDiffOn.smul (hq b)).congr fun p hp => (smul_inv_smul₀ hp.1.1.ne' (zH b p)).symm
  have hQ' (p : Point n) (hp : p ∈ cylinder n R) :
      lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega) ((Q true - Q false) p) =
        p.1⁻¹ • (zH true - zH false) p := by
    simp only [Pi.sub_apply, map_sub, hQ true p hp, hQ false p hp, smul_sub]
  have hH' (p : Point n) (hp : p ∈ cylinder n R) :
      (H true - H false) p = linkTensorDerivativeCLM A hsphere 2 (s+1) ((Q true - Q false) p) +
        metricLinkTensorCLM A hsphere (s+1) (dirDeriv (radialDir n) (zH true - zH false) p) := by
    have hd (b : Bool) := ((hzH b).differentiableOn (by norm_num)).differentiableAt (hOpen.mem_nhds hp)
    simp only [Pi.sub_apply, hH true p hp, hH false p hp, dirDeriv, fderiv_sub (hd true) (hd false),
      sub_apply, map_sub]
    abel
  have hG' (p : Point n) (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
      lowerLinkSobolevCLM A (show s+1 ≤ s+2 by omega) ((G true - G false) p j) =
      rCylGradient (fun y => y.1⁻¹ • (zH true - zH false) y) p j := by
    have hd (b : Bool) := ((hq b).differentiableOn (by norm_num)).differentiableAt (hOpen.mem_nhds hp)
    rw [hqEq]
    simp only [Pi.sub_apply, map_sub, hG true p hp j, hG false p hp j]
    change p.1 • fderiv ℝ (q true) p (coordDir n j) - p.1 • fderiv ℝ (q false) p (coordDir n j) =
      p.1 • fderiv ℝ (q true - q false) p (coordDir n j)
    rw [fderiv_sub (hd true) (hd false), sub_apply, smul_sub]
  have hM' (p : Point n) (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
      (M true - M false) p j = linkTensorDerivativeCLM A hsphere 1 (s+1) ((G true - G false) p j) := by
    change M true p j - M false p j = linkTensorDerivativeCLM A hsphere 1 (s+1) (G true p j - G false p j)
    rw [hM true p hp j, hM false p hp j, map_sub]
  refine (cylHolder_congr α R ?_).trans_le
    (bound Δ _ _ _ _ _ _ _ _ hΔ (by rw [hqEq]; exact (hq true).sub (hq false)) hQ' hH' hG' hM')
  intro p hp
  have ha (b : Bool) := (h₀ b).contDiffAt (hOpen.mem_nhds hp)
  have hb (b : Bool) := (h₁ b).contDiffAt (hOpen.mem_nhds hp)
  have hh (b : Bool) := (hzH b).contDiffAt (hOpen.mem_nhds hp)
  have hb' (b : Bool) := (hb b).differentiableAt (by norm_num)
  have hA : weightedHessian (z₀ true - z₀ false) p = _ := weightedHessian_sub_at _ _ (ha true) (ha false)
  have hB : rSqCylHessian (z₁ true - z₁ false) p = rSqCylHessian (z₁ true) p - rSqCylHessian (z₁ false) p := by
    simp only [rSqCylHessian, weightedHessian_sub_at _ _ (hb true) (hb false), smul_sub]
  have hHess : weightedHessian (zH true - zH false) p = _ := weightedHessian_sub_at _ _ (hh true) (hh false)
  have hGrad : rCylGradient (z₁ true - z₁ false) p = rCylGradient (z₁ true) p - rCylGradient (z₁ false) p := by
    simp only [rCylGradient, gradient_sub_at _ _ (hb' true) (hb' false), smul_sub]
  dsimp only [Z, translationDivergenceJetInput, translationDivergenceBaseInput]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_sub]
    rw [← map_sub, ← map_sub]
    simp only [Prod.mk_sub_mk, Pi.sub_apply, fderiv_sub ((ha true).differentiableAt (by norm_num))
      ((ha false).differentiableAt (by norm_num)), fderiv_sub (hb' true) (hb' false), smul_sub]
  · let W := V.comp (simonWeightedBaseInputCLM A k n (s+1))
    let f (b : Bool) : SimonWeightedBaseBlocks A k n (s+1) :=
      (rCylGradient (z₁ b) p, weightedHessian (z₀ b) p, rSqCylHessian (z₁ b) p,
        weightedHessian (zH b) p, G b p)
    let g : SimonWeightedBaseBlocks A k n (s+1) :=
      (rCylGradient (z₁ true - z₁ false) p, weightedHessian (z₀ true - z₀ false) p,
        rSqCylHessian (z₁ true - z₁ false) p, weightedHessian (zH true - zH false) p, (G true - G false) p)
    have hg : g = f true - f false := by
      simp only [g, f, Prod.mk_sub_mk, hGrad, hA, hB, hHess, Pi.sub_apply]
    change W (f true) - W (f false) = W g
    rw [hg, map_sub]

end
end Schauder.Analyticity
