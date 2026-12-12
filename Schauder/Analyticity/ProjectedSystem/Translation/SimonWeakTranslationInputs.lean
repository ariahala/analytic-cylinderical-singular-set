import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputs
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore

/-! # Mixed bounds for the scalar translation chart jets -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal Topology

noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

private abbrev Row (n : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin (n+1) => E)
private abbrev MatrixRows (n : ℕ) (E : Type*) := Row n (Row n E)

open private weakTranslationDivided weakTranslationGradient from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputCore
open private dirDeriv_comp_clm from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputsDerivative

private abbrev WeakTranslationFields (A : LinkAtlas l Γ) (k n s : ℕ) :=
  (↥(linkDegreeOneSubspace A k) × Row n (Vec d) × Row n ↥(linkDegreeOneSubspace A k)) ×
    (MatrixRows n (Vec d) × MatrixRows n ↥(linkDegreeOneSubspace A k) ×
      MatrixRows n (LinkSobolev A (s+3))) ×
    (LinkSobolev A (s+3) × Row n (LinkSobolev A (s+3)))

private def weakTranslationFields (zH : Point n → LinkSobolev A (s+3))
    (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (p : Point n) : WeakTranslationFields A k n s :=
  ((z₁ p, cylGradient z₀ p, rCylGradient z₁ p),
    (weightedHessian z₀ p, rSqCylHessian z₁ p, weightedHessian zH p),
    (weakTranslationDivided zH p, cylGradient zH p))

private def weakTranslationGradientCLM (A : LinkAtlas l Γ) (n s : ℕ) :
    (LinkSobolev A (s+3) × Row n (LinkSobolev A (s+3))) →L[ℝ]
      (Fin (n+1) → LinkSobolev A (s+2)) := by
  let E := LinkSobolev A (s+3)
  let L := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
  let W := ContinuousLinearMap.snd ℝ E (Row n E) -
    (radialArrayCLM n E).comp (ContinuousLinearMap.fst ℝ E (Row n E))
  exact ContinuousLinearMap.pi fun j => L.comp ((PiLp.proj 2 (fun _ : Fin (n+1) => E) j).comp W)

private def weakTranslationLowJetCLM (A : LinkAtlas l Γ) (k n : ℕ) :
    (↥(linkDegreeOneSubspace A k) × Row n (Vec d) × Row n ↥(linkDegreeOneSubspace A k)) →L[ℝ]
      SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d := by
  let E := ↥(linkDegreeOneSubspace A k)
  exact (ContinuousLinearMap.fst ℝ E _).prod
    (((gradientToFDeriv n (Vec d)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      ((gradientToFDeriv n E).comp (ContinuousLinearMap.snd ℝ _ _)) |>.comp (ContinuousLinearMap.snd ℝ E _))

private def weakTranslationInputCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    WeakTranslationFields A k n s →L[ℝ]
      (SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) ×
        (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1))) := by
  let X := WeakTranslationFields A k n s
  let E := ↥(linkDegreeOneSubspace A k)
  let F := LinkSobolev A (s+3)
  let low := (ContinuousLinearMap.fst ℝ _ _ : X →L[ℝ] _)
  let high : X →L[ℝ] F × Row n F :=
    (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let hess : X →L[ℝ] MatrixRows n (Vec d) × MatrixRows n E × MatrixRows n F :=
    (ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
  let rgrad : X →L[ℝ] Row n E :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp low)
  let hess₀ := (ContinuousLinearMap.fst ℝ _ _).comp hess
  let hess₁ := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp hess)
  let L := lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega)
  let lowerHess := mapCoordinateArrayCLM (Fin (n+1)) (mapCoordinateArrayCLM (Fin (n+1)) L)
  let hessH := lowerHess.comp ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp hess))
  let G := (weakTranslationGradientCLM A n s).comp high
  let Q := (ContinuousLinearMap.fst ℝ _ _).comp high
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let V : (Fin (n+1) → SimonFluxSobolevInput A k n s) →L[ℝ]
      (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)) :=
    ContinuousLinearMap.pi fun a => T.comp (ContinuousLinearMap.proj a)
  let jet := T.comp ((lowerSimonFluxSobolevInputCLM A k n s).comp
    (((weakTranslationLowJetCLM A k n).comp low).prod (Q.prod G)))
  let base := V.comp ((simonWeightedBaseInputCLM A k n (s+1)).comp
    (rgrad.prod (hess₀.prod (hess₁.prod (hessH.prod G)))))
  exact jet.prod base

private theorem weakTranslationInputCLM_apply (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (x : WeakTranslationFields A k n s) :
    let T := D.angularFluxInputCLM hsphere k n s e hm
    let G := weakTranslationGradientCLM A n s x.2.2
    let L := lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega)
    let H := mapCoordinateArrayCLM (Fin (n+1)) (mapCoordinateArrayCLM (Fin (n+1)) L) x.2.1.2.2
    weakTranslationInputCLM D hsphere e hm x =
      (T (lowerSimonFluxSobolevInputCLM A k n s (weakTranslationLowJetCLM A k n x.1, x.2.2.1, G)),
        fun a => T (simonWeightedBaseInputCLM A k n (s+1) (x.1.2.2,x.2.1.1,x.2.1.2.1,H,G) a)) := by
  rfl

private theorem weightedHessian_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {q : Point n → E} {p : Point n} (hq : ContDiffAt ℝ 2 q p) :
    weightedHessian (L ∘ q) p = mapCoordinateArrayCLM (Fin (n+1))
      (mapCoordinateArrayCLM (Fin (n+1)) L) (weightedHessian q p) := by
  have hn : ∀ᶠ y in 𝓝 p, DifferentiableAt ℝ q y :=
    (hq.eventually (by norm_num)).mono fun _ hy => hy.differentiableAt (by norm_num)
  refine PiLp.ext fun a => PiLp.ext fun j => ?_
  have he : dirDeriv (coordDir n j) (L ∘ q) =ᶠ[𝓝 p]
      (fun y => L (dirDeriv (coordDir n j) q y)) := hn.mono fun _ hy => dirDeriv_comp_clm L hy _
  let ev := ContinuousLinearMap.apply ℝ E (coordDir n j)
  have hd : DifferentiableAt ℝ (dirDeriv (coordDir n j) q) p :=
    ev.differentiableAt.comp p ((hq.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  simp only [mapCoordinateArrayCLM_apply]
  change p.1 • fderiv ℝ (dirDeriv (coordDir n j) (L ∘ q)) p (coordDir n a) =
    L (p.1 • fderiv ℝ (dirDeriv (coordDir n j) q) p (coordDir n a))
  rw [he.fderiv_eq, map_smul]
  exact congrArg (fun v : F => p.1 • v) (dirDeriv_comp_clm L hd (coordDir n a))

set_option maxHeartbeats 2800000 in
private theorem weakTranslationDivergenceInput_eq_clm (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (zH : Point n → LinkSobolev A (s+3)) (z₀ : Point n → Vec d)
    (z₁ : Point n → ↥(linkDegreeOneSubspace A k)) {R : ℝ} {p : Point n} (hp : p ∈ cylinder n R)
    (hq : ContDiffOn ℝ 2 (fun y => y.1⁻¹ • zH y) (cylinder n R)) :
    D.weakTranslationDivergenceInput hsphere e hm zH z₀ z₁ p =
      weakTranslationInputCLM D hsphere e hm (weakTranslationFields zH z₀ z₁ p) := by
  let q := weakTranslationDivided zH
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hz : EqOn zH (fun y => y.1 • q y) (cylinder n R) := fun _ hy =>
    (smul_inv_smul₀ hy.1.1.ne' _).symm
  have hzH := ((contDiff_fst.contDiffOn.smul hq).congr hz).contDiffAt (hopen.mem_nhds hp)
  have hg : cylGradient zH p = rCylGradient q p + radialArrayCLM n _ (q p) :=
    (cylinder_jets_eq_of_radial_smul hopen hq hz hp).1
  have hG : weakTranslationGradientCLM A n s (q p,cylGradient zH p) = weakTranslationGradient zH p := by
    funext j
    change lowerLinkSobolevCLM A _ ((cylGradient zH p - radialArrayCLM n _ (q p)) j) = _
    rw [hg, add_sub_cancel_right, weakTranslationGradient]
  have hlow : weakTranslationLowJetCLM A k n (z₁ p,cylGradient z₀ p,rCylGradient z₁ p) =
      (z₁ p,fderiv ℝ z₀ p,p.1 • fderiv ℝ z₁ p) := by
    change (z₁ p,gradientToFDeriv n _ (cylGradient z₀ p),gradientToFDeriv n _ (p.1 • cylGradient z₁ p)) = _
    rw [map_smul, gradientToFDeriv_cylGradient, gradientToFDeriv_cylGradient]
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let L := lowerLinkSobolevCLM A (show s+1 ≤ s+3 by omega)
  let H := mapCoordinateArrayCLM (Fin (n+1)) (mapCoordinateArrayCLM (Fin (n+1)) L) (weightedHessian zH p)
  let G := weakTranslationGradientCLM A n s (q p,cylGradient zH p)
  let W := weakTranslationGradient zH p
  let F := weakTranslationLowJetCLM A k n (z₁ p,cylGradient z₀ p,rCylGradient z₁ p)
  let J := (z₁ p,fderiv ℝ z₀ p,p.1 • fderiv ℝ z₁ p)
  apply Eq.trans _ (weakTranslationInputCLM_apply D hsphere e hm (weakTranslationFields zH z₀ z₁ p)).symm
  refine Prod.ext ?_ ?_
  · let U := T.comp (lowerSimonFluxSobolevInputCLM A k n s)
    change U (J,q p,W) = U (F,q p,G)
    exact congrArg U (Prod.ext hlow.symm (Prod.ext rfl hG.symm))
  · funext a
    let base : SimonWeightedBaseBlocks A k n (s+1) → _ :=
      fun x => T (simonWeightedBaseInputCLM A k n (s+1) x a)
    change base (rCylGradient z₁ p, weightedHessian z₀ p,rSqCylHessian z₁ p,
        weightedHessian (L ∘ zH) p,W) =
      base (rCylGradient z₁ p,weightedHessian z₀ p,rSqCylHessian z₁ p,H,G)
    exact congrArg base (Prod.ext rfl (Prod.ext rfl (Prod.ext rfl
      (Prod.ext (weightedHessian_comp_clm L hzH) hG.symm))))


set_option maxHeartbeats 900000 in
private theorem cylHolder_weakTranslationFields_le
    (α : ℝ≥0) (R : ℝ) (B : ℝ≥0)
    {zH : Point n → LinkSobolev A (s+3)} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    {U : Point n → LinkTensorSobolev A 1 (s+3)}
    {M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 (s+3))}
    {H : Point n → LinkTensorSobolev A 2 (s+3)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞)) :
    cylHolder α R (weakTranslationFields zH z₀ z₁) ≤ (((8 : ℝ≥0) * B : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hq,hgrad,hhess,hgrad₀,hhess₀,hlabel,hgrad₁,hhess₁⟩ := cylMinimalXOn_summands_le A k α R hX
  have hgradH := (cylHolder_fst_le α R (cylGradient zH) U).trans hgrad
  have hhessH := (cylHolder_fst_le α R (weightedHessian zH)
    (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p, H p)))).trans hhess
  let lowTail (p : Point n) := (cylGradient z₀ p,rCylGradient z₁ p)
  let low (p : Point n) := (z₁ p,lowTail p)
  let hessTail (p : Point n) := (rSqCylHessian z₁ p,weightedHessian zH p)
  let hess (p : Point n) := (weightedHessian z₀ p,hessTail p)
  let high (p : Point n) := (weakTranslationDivided zH p,cylGradient zH p)
  let rest (p : Point n) := (hess p,high p)
  have hl₁ : cylHolder α R lowTail ≤ ((B+B : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hgrad₀ hgrad₁)
  have hl : cylHolder α R low ≤ ((B+(B+B) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hlabel hl₁)
  have hd₁ : cylHolder α R hessTail ≤ ((B+B : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hhess₁ hhessH)
  have hd : cylHolder α R hess ≤ ((B+(B+B) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hhess₀ hd₁)
  have hh : cylHolder α R high ≤ ((B+B : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hq hgradH)
  have hr : cylHolder α R rest ≤ (((B+(B+B))+(B+B) : ℝ≥0) : ℝ≥0∞) := by
    rw [ENNReal.coe_add]
    exact (cylHolder_prod_le α R _ _).trans (add_le_add hd hh)
  have hadd : (8 : ℝ≥0) * B = (B+(B+B)) + ((B+(B+B))+(B+B)) := by ring
  rw [hadd,ENNReal.coe_add]
  change cylHolder α R (fun p => (low p,rest p)) ≤ _
  exact (cylHolder_prod_le α R low rest).trans (add_le_add hl hr)

open private gradient_sub_at weightedHessian_sub_at from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceInputs
open private exists_tripleChartScale from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

set_option maxHeartbeats 3200000 in
/-- One scale-independent constant controls both chart inputs and their
difference in the original mixed seminorm, including when the chart order is one. -/
theorem AnnularChartCover.exists_mixedBounds_weakTranslationDivergenceInput
    (D : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0)
      (zH : Bool → Point n → LinkSobolev A (s+3)) (z₀ : Bool → Point n → Vec d)
      (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U : Bool → Point n → LinkTensorSobolev A 1 (s+3))
      (M : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 (s+3)))
      (H : Bool → Point n → LinkTensorSobolev A 2 (s+3)),
      (∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U b) (M b) (H b) ≤ (B : ℝ≥0∞)) →
      cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U true - U false) (M true - M false) (H true - H false) ≤ (Δ : ℝ≥0∞) →
      (∀ b, ContDiffOn ℝ 2 (z₀ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (z₁ b) (cylinder n R)) →
      (∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R)) →
      let Z (b : Bool) := D.weakTranslationDivergenceInput hsphere e hm (zH b) (z₀ b) (z₁ b)
      (∀ b, cylHolder α R (Z b) ≤ ENNReal.ofReal (L * (B : ℝ))) ∧
        cylHolder α R (fun p => Z true p - Z false p) ≤ ENNReal.ofReal (L * (Δ : ℝ)) := by
  let T := weakTranslationInputCLM (s := s) D hsphere e hm
  obtain ⟨L,hL,hbound⟩ := exists_tripleChartScale T 8
  refine ⟨L,hL,?_⟩
  intro α R B Δ zH z₀ z₁ U M H hX hΔ h₀ h₁ hq Z
  let f (b : Bool) := weakTranslationFields (zH b) (z₀ b) (z₁ b)
  let g := weakTranslationFields (zH true - zH false) (z₀ true - z₀ false) (z₁ true - z₁ false)
  have he (b : Bool) : EqOn (Z b) (T ∘ f b) (cylinder n R) :=
    fun _ hp => weakTranslationDivergenceInput_eq_clm D hsphere e hm _ _ _ hp (hq b)
  refine ⟨fun b => (cylHolder_congr α R (he b)).trans_le
    (hbound α R B (f b) (cylHolder_weakTranslationFields_le α R B (hX b))),?_⟩
  refine (cylHolder_congr α R (v := T ∘ g) ?_).trans_le
    (hbound α R Δ g (cylHolder_weakTranslationFields_le α R Δ hΔ))
  intro p hp
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hnear := hopen.mem_nhds hp
  have hc (b : Bool) := (h₀ b).contDiffAt hnear
  have hl (b : Bool) := (h₁ b).contDiffAt hnear
  have hh (b : Bool) : ContDiffAt ℝ 2 (zH b) p := by
    apply ContDiffOn.contDiffAt _ hnear
    exact (contDiff_fst.contDiffOn.smul (hq b)).congr
      (fun _ hy => (smul_inv_smul₀ hy.1.1.ne' _).symm)
  have hF : g p = f true p - f false p := by
    dsimp only [g, f, weakTranslationFields, weakTranslationDivided]
    simp only [rCylGradient,rSqCylHessian,Prod.mk_sub_mk,Pi.sub_apply,smul_sub,
      gradient_sub_at _ _ ((hc true).differentiableAt (by norm_num)) ((hc false).differentiableAt (by norm_num)),
      gradient_sub_at _ _ ((hl true).differentiableAt (by norm_num)) ((hl false).differentiableAt (by norm_num)),
      gradient_sub_at _ _ ((hh true).differentiableAt (by norm_num)) ((hh false).differentiableAt (by norm_num)),
      weightedHessian_sub_at _ _ (hc true) (hc false),
      weightedHessian_sub_at _ _ (hl true) (hl false),
      weightedHessian_sub_at _ _ (hh true) (hh false)]
  change Z true p - Z false p = T (g p)
  rw [he true hp, he false hp]
  change T (f true p) - T (f false p) = T (g p)
  rw [hF, map_sub]

end
end Schauder.Analyticity
