import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRemainderJetOrder

/-! # Full-order chart inputs from the scalar and tensor entries of the weak norm -/

namespace Schauder.Analyticity
open Metric Module Set
open scoped BesselPotentialSpace ENNReal NNReal
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800
set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 120000

open private WeakTranslationFields weakTranslationFields weakTranslationLowJetCLM cylHolder_weakTranslationFields_le
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationInputs
open private weakFields_sub from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighInputsChart
open private cylHolder_snd_le_of_L2_pair from Schauder.Analyticity.Deduction.SpineTraces.HighModeTraceSobolevRecovery
open private exists_tripleChartScale from Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

private abbrev Row (n : ℕ) (F : Type) := PiLp 2 (fun _ : Fin (n+1) => F)
private abbrev SharpFields (A : LinkAtlas l Γ) (k n s : ℕ) :=
  WeakTranslationFields A k n s ×
    (Row n (LinkTensorSobolev A 1 (s+3)) × LinkTensorSobolev A 2 (s+3))

private def sharpFields {R : ℝ} (T : SimonWeakTranslationTrial A k n (s+3) R) (p : Point n) :
    SharpFields A k n s :=
  (weakTranslationFields T.height T.center T.label p, T.mixedHessian p, T.angularHessian p)

private theorem sharpFields_bound (α : ℝ≥0) {R : ℝ} {B : ℝ≥0}
    {h : Point n → LinkSobolev A (s+3)} {a : Point n → Vec d}
    {b : Point n → ↥(linkDegreeOneSubspace A k)} {U M H}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) h a b U M H ≤ (B : ℝ≥0∞)) :
    cylHolder α R (fun p => (weakTranslationFields h a b p,M p,H p)) ≤
      (((10:ℝ≥0)*B : ℝ≥0):ℝ≥0∞) := by
  obtain ⟨_,_,h₂,_⟩ := cylMinimalXOn_summands_le A k α R hX
  have hh := (cylHolder_snd_le_of_L2_pair α R (weightedHessian h)
    (fun p => WithLp.toLp 2 (M p, WithLp.toLp 2 (M p,H p)))).trans h₂
  have hM := (cylHolder_fst_le α R M (fun p => WithLp.toLp 2 (M p,H p))).trans hh
  have hH := (cylHolder_snd_le_of_L2_pair α R M H).trans
    ((cylHolder_snd_le_of_L2_pair α R M (fun p => WithLp.toLp 2 (M p,H p))).trans hh)
  refine (cylHolder_prod_le α R _ _).trans ((add_le_add (cylHolder_weakTranslationFields_le α R B hX)
    ((cylHolder_prod_le α R M H).trans (add_le_add hM hH))).trans_eq ?_)
  exact_mod_cast (show (8:ℝ≥0)*B+(B+B)=10*B by ring)

/-- The strong divided-height and mixed first-derivative lifts determine
the upper first-jet array and the base derivative arrays linearly from the
eight entries of the original mixed norm. -/
private def sharpChartInputCLM (D : AnnularChartCover A) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+3:ℕ):ℝ)) (hm' : finrank ℝ (Vec l) < 2*((s+4:ℕ):ℝ))
    (Q : (LinkSobolev A (s+3) × LinkSobolev A (s+3) × LinkTensorSobolev A 2 (s+3))
        →L[ℝ] LinkSobolev A (s+5))
    (G : (LinkSobolev A (s+3) × LinkTensorSobolev A 1 (s+3)) →L[ℝ] LinkSobolev A (s+4)) :
    SharpFields A k n s →L[ℝ]
      ((SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+3) ×
        (Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+3))) ×
        SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+4)) := by
  let X := SharpFields A k n s
  let F := LinkSobolev A (s+3)
  let E := ↥(linkDegreeOneSubspace A k)
  let M := LinkTensorSobolev A 1 (s+3)
  let A₀ := (ContinuousLinearMap.fst ℝ _ _ : X →L[ℝ] WeakTranslationFields A k n s)
  let A₁ := (ContinuousLinearMap.snd ℝ _ _ : X →L[ℝ] _)
  let low := (ContinuousLinearMap.fst ℝ _ _).comp A₀
  let high : X →L[ℝ] F × Row n F :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp A₀)
  let hess : X →L[ℝ] Row n (Row n (Vec d)) × Row n (Row n E) × Row n (Row n F) :=
    (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp A₀)
  let rgrad : X →L[ℝ] Row n E :=
    (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp low)
  let hess₀ := (ContinuousLinearMap.fst ℝ _ _).comp hess
  let hess₁ := (ContinuousLinearMap.fst ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp hess)
  let hessH := (ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp hess)
  let q := (ContinuousLinearMap.fst ℝ F (Row n F)).comp high
  let dh := (ContinuousLinearMap.snd ℝ F (Row n F)).comp high
  let m := (ContinuousLinearMap.fst ℝ (Row n M) _).comp A₁
  let H := (ContinuousLinearMap.snd ℝ (Row n M) _).comp A₁
  let q' := Q.comp (q.prod (((PiLp.proj 2 _ 0).comp dh).prod H))
  let dg := dh - (radialArrayCLM n F).comp q
  let g' := ContinuousLinearMap.pi fun j : Fin (n+1) =>
    G.comp (((PiLp.proj 2 _ j).comp dg).prod ((PiLp.proj 2 _ j).comp m))
  let T := D.angularFluxInputCLM hs k n (s+2) e hm
  let T' := D.angularFluxInputCLM hs k n (s+3) e hm'
  let V := ContinuousLinearMap.pi fun j : Fin (n+1) => T.comp (ContinuousLinearMap.proj j)
  let u := ((weakTranslationLowJetCLM A k n).comp low).prod (q'.prod g')
  let z := T.comp ((lowerSimonFluxSobolevInputCLM A k n (s+2)).comp u)
  let dz := V.comp ((simonWeightedBaseInputCLM A k n (s+3)).comp
    (rgrad.prod (hess₀.prod (hess₁.prod (hessH.prod g')))))
  exact (z.prod dz).prod (T'.comp u)

private theorem exists_mixedBounds_sharpFields_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : SharpFields A k n s →L[ℝ] F) :
    ∃ C > (0:ℝ), ∀ (α : ℝ≥0) {R : ℝ} (T S : SimonWeakTranslationTrial A k n (s+3) R)
      (B Δ : ℝ≥0), T.mixedSeminorm α ≤ (B:ℝ≥0∞) → S.mixedSeminorm α ≤ (B:ℝ≥0∞) →
      T.mixedDifference S α ≤ (Δ:ℝ≥0∞) →
      cylHolder α R (fun p => L (sharpFields T p)) ≤ ENNReal.ofReal (C*(B:ℝ)) ∧
      cylHolder α R (fun p => L (sharpFields S p)) ≤ ENNReal.ofReal (C*(B:ℝ)) ∧
      cylHolder α R (fun p => L (sharpFields T p) - L (sharpFields S p)) ≤ ENNReal.ofReal (C*(Δ:ℝ)) := by
  obtain ⟨C,hC,h⟩ := exists_tripleChartScale L 10
  refine ⟨C,hC,?_⟩
  intro α R T S B Δ hT hS hΔ
  refine ⟨h α R B (sharpFields T) (sharpFields_bound α hT),
    h α R B (sharpFields S) (sharpFields_bound α hS),?_⟩
  let f (p : Point n) := (weakTranslationFields (T.height-S.height) (T.center-S.center) (T.label-S.label) p,
    (T.mixedHessian-S.mixedHessian) p,(T.angularHessian-S.angularHessian) p)
  have he (p : Point n) (hp : p ∈ cylinder n R) : sharpFields T p - sharpFields S p = f p := by
    exact Prod.ext (weakFields_sub T S hp).symm rfl
  rw [cylHolder_congr α R (u := fun p => L (sharpFields T p) - L (sharpFields S p)) (v := L ∘ f)
    (fun p hp => (map_sub L _ _).symm.trans (congrArg L (he p hp)))]
  exact h α R Δ f (sharpFields_bound α hΔ)

end
end Schauder.Analyticity
