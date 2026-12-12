import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit

/-! # Mixed control of the radius-weighted base derivatives of an area jet -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

noncomputable section

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5
set_option maxRecDepth 1200
set_option synthInstance.maxHeartbeats 180000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private abbrev Row (n : ℕ) (E : Type*) := PiLp 2 (fun _ : Fin (n+1) => E)
private abbrev MatrixRows (n : ℕ) (E : Type*) := Row n (Row n E)

/-- The four already weighted gradient and Hessian blocks and the lifted
first base derivative of divided height. -/
abbrev SimonWeightedBaseBlocks (A : LinkAtlas l Γ) (k n s : ℕ) :=
  Row n ↥(linkDegreeOneSubspace A k) × MatrixRows n (Vec d) ×
    MatrixRows n ↥(linkDegreeOneSubspace A k) × MatrixRows n (LinkSobolev A s) ×
      (Fin (n+1) → LinkSobolev A (s+1))

/-- For the derivative in direction `a`, the new divided height is
`r ∂a(h/r)`. Subtracting its radial contribution from the last array
lets the chart reconstruction recover the unmodified row of `r D²h`. -/
def simonWeightedBaseInputCLM (A : LinkAtlas l Γ) (k n s : ℕ) :
    SimonWeightedBaseBlocks A k n s →L[ℝ]
      (Fin (n+1) → SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d ×
        LinkSobolev A (s+1) × (Fin (n+1) → LinkSobolev A s)) := by
  let X := SimonWeightedBaseBlocks A k n s
  let E := ↥(linkDegreeOneSubspace A k)
  let grad : X →L[ℝ] Row n E := ContinuousLinearMap.fst ℝ _ _
  let S : X →L[ℝ] MatrixRows n (Vec d) × MatrixRows n E × MatrixRows n (LinkSobolev A s) ×
      (Fin (n+1) → LinkSobolev A (s+1)) := ContinuousLinearMap.snd ℝ _ _
  let hA : X →L[ℝ] MatrixRows n (Vec d) := (ContinuousLinearMap.fst ℝ _ _).comp S
  let T : X →L[ℝ] MatrixRows n E × MatrixRows n (LinkSobolev A s) ×
      (Fin (n+1) → LinkSobolev A (s+1)) := (ContinuousLinearMap.snd ℝ _ _).comp S
  let hB : X →L[ℝ] MatrixRows n E := (ContinuousLinearMap.fst ℝ _ _).comp T
  let V : X →L[ℝ] MatrixRows n (LinkSobolev A s) × (Fin (n+1) → LinkSobolev A (s+1)) :=
    (ContinuousLinearMap.snd ℝ _ _).comp T
  let hh : X →L[ℝ] MatrixRows n (LinkSobolev A s) := (ContinuousLinearMap.fst ℝ _ _).comp V
  let gg : X →L[ℝ] (Fin (n+1) → LinkSobolev A (s+1)) := (ContinuousLinearMap.snd ℝ _ _).comp V
  let P (a : Fin (n+1)) := (ContinuousLinearMap.proj (R := ℝ) a).comp gg
  let row {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (a : Fin (n+1)) :
      Row n Y →L[ℝ] Y := PiLp.proj 2 _ a
  let L := lowerLinkSobolevCLM A (show s ≤ s+1 by omega)
  exact ContinuousLinearMap.pi fun a =>
    (((row (Y := E) a).comp grad).prod (((gradientToFDeriv n (Vec d)).comp ((row (Y := Row n (Vec d)) a).comp hA)).prod
      ((coordDir n a).1 • (gradientToFDeriv n E).comp grad +
        (gradientToFDeriv n E).comp ((row (Y := Row n E) a).comp hB)))).prod
      ((P a).prod (ContinuousLinearMap.pi fun m =>
        (row (Y := LinkSobolev A s) m).comp ((row (Y := Row n (LinkSobolev A s)) a).comp hh) - (coordDir n m).1 • L.comp (P a)))

theorem simonWeightedBaseInputCLM_apply (A : LinkAtlas l Γ) (k n s : ℕ)
    (X : SimonWeightedBaseBlocks A k n s) (a : Fin (n+1)) :
    simonWeightedBaseInputCLM A k n s X a =
      ((X.1 a, gradientToFDeriv n _ (X.2.1 a),
        (coordDir n a).1 • gradientToFDeriv n _ X.1 + gradientToFDeriv n _ (X.2.2.1 a)),
        X.2.2.2.2 a, fun m => X.2.2.2.1 a m -
          (coordDir n m).1 • lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (X.2.2.2.2 a)) := rfl

open private cylHolder_array_of_component_bound from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxMixedNorm

set_option maxHeartbeats 950000 in
/-- At mixed order `s` the angular value of the weighted derivative has order
`s+1` and its remaining base array has order `s`. This estimate works at
every natural order, including zero. -/
theorem exists_weightedBaseInput_cylHolder_le (A : LinkAtlas l Γ) (k n s : ℕ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ K : ℝ≥0, ∀ (α : ℝ≥0) (R : ℝ) (B : ℝ≥0)
      (zH : Point n → LinkSobolev A s) (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
      (U : Point n → LinkTensorSobolev A 1 s)
      (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s) (G : Point n → Fin (n+1) → LinkSobolev A (s+1)),
      cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞) →
      ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R) →
      (∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
        rCylGradient (fun y => y.1⁻¹ • zH y) p j) →
      (∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j)) →
      cylHolder α R (fun p => simonWeightedBaseInputCLM A k n s
        (rCylGradient z₁ p, weightedHessian z₀ p, rSqCylHessian z₁ p, weightedHessian zH p, G p)) ≤
        ((K * B : ℝ≥0) : ℝ≥0∞) := by
  let T := simonWeightedBaseInputCLM A k n s
  let C := mixedHeightSobolevRecoveryConstant A s
  refine ⟨‖T‖₊ * (4 + 12*C),?_⟩
  intro α R B zH z₀ z₁ U M H G hX hq hG hM
  obtain ⟨_,_,hh,_,ha,_,hb,hbb⟩ := cylMinimalXOn_summands_le A k α R hX
  let S := C * ((B+B)+B)
  have hg := cylHolder_array_of_component_bound α R G (S+S)
    (cylHolder_weightedBaseHeight_le_of_cylMinimalXOn hsphere k α R hX hq hG hM)
  have hHess := (cylHolder_fst_le α R (weightedHessian zH)
    (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p,H p)))).trans hh
  let f (p : Point n) : SimonWeightedBaseBlocks A k n s :=
    (rCylGradient z₁ p,weightedHessian z₀ p,rSqCylHessian z₁ p,weightedHessian zH p,G p)
  have hf : cylHolder α R f ≤ (((4 + 12*C) * B : ℝ≥0) : ℝ≥0∞) := by
    have hHG := (cylHolder_prod_le α R (weightedHessian zH) G).trans (add_le_add hHess hg)
    have hBG := (cylHolder_prod_le α R (rSqCylHessian z₁) _).trans (add_le_add hbb hHG)
    have hAG := (cylHolder_prod_le α R (weightedHessian z₀) _).trans (add_le_add ha hBG)
    refine (cylHolder_prod_le α R (rCylGradient z₁) _).trans ((add_le_add hb hAG).trans_eq ?_)
    simp only [← ENNReal.coe_add, ENNReal.coe_inj, S]
    ring
  exact (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R f).trans
    ((mul_le_mul_right hf _).trans_eq (by simp only [ENNReal.coe_mul,mul_assoc]))

/-- Chart localization at one lower angular order is bounded simultaneously
in every base direction, with the same operator for every trial triple. -/
theorem AnnularChartCover.cylHolder_weightedBaseChartInput_le (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ L : ℝ≥0, ∀ (α : ℝ≥0) (R : ℝ) (f : Point n → Fin (n+1) → SimonFluxSobolevInput A k n s),
      cylHolder α R (fun p a => D.angularFluxInputCLM hsphere k n s e hm (f p a)) ≤
        (L : ℝ≥0∞) * cylHolder α R f := by
  let T := D.angularFluxInputCLM hsphere k n s e hm
  let V : (Fin (n+1) → SimonFluxSobolevInput A k n s) →L[ℝ]
      (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)) :=
    ContinuousLinearMap.pi fun a => T.comp (ContinuousLinearMap.proj a)
  exact ⟨‖V‖₊,fun α R f => cylHolder_comp_clm_le V (B := ‖V‖₊) le_rfl α R f⟩

open private weightedHessian_eq_radial_cylGradient derivativeCoordinates_fderiv derivativeCoordinates
  from Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationPhysicalDerivativeLimit

private theorem gradientToFDeriv_weightedHessian_row
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Point n → E)
    {p : Point n} (hf : ContDiffAt ℝ 2 f p) (a : Fin (n+1)) :
    gradientToFDeriv n E (weightedHessian f p a) = p.1 • dirDeriv (coordDir n a) (fderiv ℝ f) p := by
  let T := gradientToFDeriv n E
  have hGrad : DifferentiableAt ℝ (cylGradient f) p := by
    rw [← derivativeCoordinates_fderiv]
    exact (derivativeCoordinates n E).differentiableAt.comp p
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have heq : T ∘ cylGradient f = fderiv ℝ f := funext (gradientToFDeriv_cylGradient f)
  rw [weightedHessian_eq_radial_cylGradient hf, ← heq, dirDeriv,T.fderiv_comp_left hGrad]
  change T (p.1 • fderiv ℝ (cylGradient f) p (coordDir n a)) =
    p.1 • T (fderiv ℝ (cylGradient f) p (coordDir n a))
  exact map_smul T _ _

private theorem weightedLowJetDerivative {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (z₀ : Point n → Y) (z₁ : Point n → E)
    {p : Point n} (h₀ : ContDiffAt ℝ 2 z₀ p) (h₁ : ContDiffAt ℝ 2 z₁ p) (a : Fin (n+1)) :
    (rCylGradient z₁ p a, gradientToFDeriv n Y (weightedHessian z₀ p a),
      (coordDir n a).1 • gradientToFDeriv n E (rCylGradient z₁ p) +
        gradientToFDeriv n E (rSqCylHessian z₁ p a)) =
      p.1 • dirDeriv (coordDir n a) (fun y => (z₁ y, fderiv ℝ z₀ y, y.1 • fderiv ℝ z₁ y)) p := by
  let F := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hA := (h₀.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hB := (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hD := (h₁.differentiableAt (by norm_num)).hasFDerivAt.prodMk
    (hA.hasFDerivAt.prodMk (F.hasFDerivAt.smul hB.hasFDerivAt))
  let V := coordDir n a
  have he := congrArg (fun L : Point n →L[ℝ] (E × (Point n →L[ℝ] Y) × (Point n →L[ℝ] E)) => L V) hD.fderiv
  change dirDeriv V (fun y => (z₁ y, fderiv ℝ z₀ y, y.1 • fderiv ℝ z₁ y)) p =
    (fderiv ℝ z₁ p V, fderiv ℝ (fderiv ℝ z₀) p V, p.1 • fderiv ℝ (fderiv ℝ z₁) p V + V.1 • fderiv ℝ z₁ p) at he
  rw [he]
  simp only [rCylGradient,rSqCylHessian,PiLp.smul_apply,map_smul,gradientToFDeriv_cylGradient,
    gradientToFDeriv_weightedHessian_row z₀ h₀,gradientToFDeriv_weightedHessian_row z₁ h₁,
    Prod.smul_mk,smul_add,V,dirDeriv]
  change (_, _, (coordDir n a).1 • (p.1 • fderiv ℝ z₁ p) + _) = (_, _, _)
  rw [smul_comm (coordDir n a).1 p.1]
  exact Prod.ext (by rfl) (Prod.ext (by rfl) (add_comm _ _))

set_option maxHeartbeats 1200000 in
/-- The lower three slots of the reconstructed array are exactly the radius
times the derivative of `(B, DA, r DB)` in the chosen base direction. -/
theorem simonWeightedBaseInputCLM_low_eq_derivative
    (A : LinkAtlas l Γ) (k s : ℕ) (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (H : MatrixRows n (LinkSobolev A s)) (G : Fin (n+1) → LinkSobolev A (s+1))
    {p : Point n} (h₀ : ContDiffAt ℝ 2 z₀ p) (h₁ : ContDiffAt ℝ 2 z₁ p) (a : Fin (n+1)) :
    (simonWeightedBaseInputCLM A k n s (rCylGradient z₁ p,weightedHessian z₀ p,rSqCylHessian z₁ p,H,G) a).1 =
      p.1 • dirDeriv (coordDir n a)
        (fun y => (z₁ y, fderiv ℝ z₀ y, y.1 • fderiv ℝ z₁ y)) p := by
  rw [simonWeightedBaseInputCLM_apply]
  exact weightedLowJetDerivative z₀ z₁ h₀ h₁ a

private def subtractRadialSection (u v : SmoothNormalSection A) (c : ℝ) : SmoothNormalSection A := by
  refine ⟨fun θ => u.val θ - c • v.val θ,?_⟩
  intro i m
  simpa only [Submodule.coe_sub, Submodule.coe_smul] using
    (u.property i m).sub ((v.property i m).const_smul c)

set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 1000000 in
/-- At Sobolev order `s+1`, chart evaluation of the weighted input gives the
angular value and normal derivative of the lifted `r ∂a(h/r)`. Its base
height slot is exactly the reconstructed row of `r D²h`. -/
theorem AnnularChartCover.weightedBaseInput_eval (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (X : SimonWeightedBaseBlocks A k n (s+1)) (a : Fin (n+1))
    (χ : SmoothNormalSection A) (hess : Fin (n+1) → SmoothNormalSection A)
    (hχ : X.2.2.2.2 a = smoothLinkSobolev A hsphere (s+2) χ)
    (hh : ∀ m, X.2.2.2.1 a m = smoothLinkSobolev A hsphere (s+1) (hess m))
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (t : SimonFluxCoordinate b₀ n d l) :
    let u := simonWeightedBaseInputCLM A k n (s+1) X a
    let θ := A.param (D.index i) x
    let N := (sphericalNormalFiber Γ θ).starProjection
    let jet : SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l :=
      (u.1.1, u.1.2.1, u.1.2.2, (χ.val θ).val,
        ∑ m, (simonBaseCoordinate n m).smulRight (((hess m).val θ).val),
        N.comp (fderiv ℝ (fun y => (χ.val (A.param (D.index i) y)).val) x))
    chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x
      (D.angularFluxInputCLM hsphere k n s e hm u i t) = (simonFluxJetCoordinates e jet t : ℂ) := by
  intro u θ N jet
  let g (m : Fin (n+1)) := subtractRadialSection (hess m) χ (coordDir n m).1
  have hg (m : Fin (n+1)) : smoothLinkSobolev A hsphere (s+1) (g m) =
      smoothLinkSobolev A hsphere (s+1) (hess m) - (coordDir n m).1 • smoothLinkSobolev A hsphere (s+1) χ := by
    simpa only [one_smul,neg_smul,sub_eq_add_neg] using smoothLinkSobolev_linear_combination
      A hsphere (s+1) (hess m) χ (g m) 1 (-(coordDir n m).1)
      (fun θ => by simp only [g,subtractRadialSection,one_smul,neg_smul,sub_eq_add_neg])
  have hu : u = (u.1,smoothLinkSobolev A hsphere (s+2) χ,
      fun m => smoothLinkSobolev A hsphere (s+1) (g m)) := by
    refine Prod.ext (by rfl) ?_
    refine Prod.ext hχ ?_
    funext m
    change X.2.2.2.1 a m - (coordDir n m).1 • lowerLinkSobolevCLM A _ (X.2.2.2.2 a) = _
    rw [hh,hχ,lowerLinkSobolevCLM_smoothLinkSobolev]
    exact (hg m).symm
  calc
    _ = chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x
        (D.angularFluxInputCLM hsphere k n s e hm
          (u.1,smoothLinkSobolev A hsphere (s+2) χ,fun m => smoothLinkSobolev A hsphere (s+1) (g m)) i t) :=
      congrArg (fun z => chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x
        (D.angularFluxInputCLM hsphere k n s e hm z i t)) hu
    _ = _ := by
      rw [D.angularFluxInputCLM_eval_triple hsphere e hm u.1 χ g i hx t]
      simp only [simonAngularFluxTripleJet,g,subtractRadialSection,Submodule.coe_sub,Submodule.coe_smul,
        sub_add_cancel,jet,θ,N]


end
end Schauder.Analyticity
