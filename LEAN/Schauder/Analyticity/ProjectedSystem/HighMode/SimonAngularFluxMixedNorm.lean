import Schauder.Analyticity.ProjectedSystem.HighMode.SimonMixedBaseAngularHeightJets
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedSourceRemainder
import Schauder.Estimates.Translation.Trace.GradientSpineTrace

/-! # Recovery of the full angular-flux input from the mixed solution norm -/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal ContDiff

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The finite array of lifted base derivatives inherits the componentwise norm and
Hölder increments. The two summands are estimated independently. -/
private theorem cylHolder_array_of_component_bound {E I : Type*} [NormedAddCommGroup E] [Fintype I]
    (α : ℝ≥0) (R : ℝ) (u : Point n → I → E) (B : ℝ≥0)
    (h : ∀ i, cylHolder α R (fun p => u p i) ≤ (B : ℝ≥0∞)) :
    cylHolder α R u ≤ ((B + B : ℝ≥0) : ℝ≥0∞) := by
  apply cylHolder_le_of_pointwise α R u B B
  · intro p hp
    apply (pi_norm_le_iff_of_nonneg B.2).2
    intro i
    have hsup : cylSup R (fun q => u q i) ≤ (B : ℝ≥0∞) :=
      (le_self_add : cylSup R (fun q => u q i) ≤ cylHolder α R (fun q => u q i)).trans (h i)
    exact (norm_le_toReal_cylSup (hsup.trans_lt ENNReal.coe_lt_top) hp).trans
      (ENNReal.toReal_mono ENNReal.coe_ne_top hsup)
  · intro p hp q hq
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg B.2 (Real.rpow_nonneg
      (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))).2
    exact fun i => norm_sub_of_cylHolder_le (h i) hp hq

private def gradientRecoveryNorm (n : ℕ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℝ≥0 :=
  ‖gradientToFDeriv n E‖₊

private theorem cylHolder_fderiv_of_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ≥0) (R : ℝ) (f : Point n → E) (w : Point n → ℝ) {B : ℝ≥0}
    (h : cylHolder α R (fun p => w p • cylGradient f p) ≤ (B : ℝ≥0∞)) :
    cylHolder α R (fun p => w p • fderiv ℝ f p) ≤ ((gradientRecoveryNorm n E * B : ℝ≥0) : ℝ≥0∞) := by
  let T := gradientToFDeriv n E
  have hbound := (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R
    (fun p => w p • cylGradient f p)).trans (mul_le_mul_right h _)
  simpa only [T, gradientRecoveryNorm, Function.comp_def, map_smul, gradientToFDeriv_cylGradient,
    ENNReal.coe_mul] using hbound

/-- A radius-independent recovery constant for the joint first-order flux input. -/
def simonAngularFluxInputConstant (A : LinkAtlas l Γ) (k n s : ℕ) : ℝ≥0 :=
  (1 + gradientRecoveryNorm n (Vec d) + gradientRecoveryNorm n ↥(linkDegreeOneSubspace A k)) +
    (2 * linkSobolevSecondDerivativeRecoveryConstant A s * (1 + 2 * (1 + d)) +
      12 * mixedHeightSobolevRecoveryConstant A s)

set_option maxHeartbeats 600000 in
/-- For an arbitrary triple, the paper's mixed norm controls the joint input of
the angular flux. The height and mixed Hessian hypotheses identify the Sobolev lifts
with the derivatives of that triple. No angular flux estimate occurs among the inputs. -/
theorem cylHolder_angularFluxInput_le_of_cylMinimalXOn (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs : 2 ≤ s) (α : ℝ≥0) (R : ℝ) {B : ℝ≥0}
    {zH : Point n → LinkSobolev A s} {z₀ : Point n → Vec d}
    {z₁ : Point n → ↥(linkDegreeOneSubspace A k)} {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s} {Q : Point n → LinkSobolev A (s+2)}
    {G : Point n → Fin (n+1) → LinkSobolev A (s+1)}
    (hX : cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞))
    (hq : ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R))
    (hLower : ∀ p ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q p) = p.1⁻¹ • zH p)
    (hHessian : ∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
      metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p))
    (hBase : ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
      rCylGradient (fun y => y.1⁻¹ • zH y) p j)
    (hMixed : ∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j)) :
    cylHolder α R (fun p => ((z₁ p, fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p), Q p, G p)) ≤
      ((simonAngularFluxInputConstant A k n s * B : ℝ≥0) : ℝ≥0∞) := by
  let E := ↥(linkDegreeOneSubspace A k)
  obtain ⟨_,_,_,ha,_,hb,hdb,_⟩ := cylMinimalXOn_summands_le A k α R hX
  have hA := cylHolder_fderiv_of_coordinates α R z₀ (fun _ => 1) (B := B)
    (by simpa only [one_smul] using ha)
  simp only [one_smul] at hA
  have hD := cylHolder_fderiv_of_coordinates α R z₁ (fun p => p.1) (B := B) hdb
  have hQ := cylHolder_highNormalized_le_of_cylMinimalXOn A hsphere hs k α R hX hLower hHessian
  let S := mixedHeightSobolevRecoveryConstant A s * ((B+B)+B)
  have hG := cylHolder_array_of_component_bound α R G (S+S)
    (cylHolder_weightedBaseHeight_le_of_cylMinimalXOn hsphere k α R hX hq hBase hMixed)
  let A₀ := fun p => ((z₁ p, fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p))
  have hLow := (cylHolder_prod_le α R z₁ (fun p => (fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p))).trans
    (add_le_add hb ((cylHolder_prod_le α R (fderiv ℝ z₀) (fun p => p.1 • fderiv ℝ z₁ p)).trans
      (add_le_add hA hD)))
  have hHigh := (cylHolder_prod_le α R Q G).trans (add_le_add hQ hG)
  refine (cylHolder_prod_le α R A₀ (fun p => (Q p,G p))).trans ((add_le_add hLow hHigh).trans_eq ?_)
  simp only [← ENNReal.coe_add, ENNReal.coe_inj, S, simonAngularFluxInputConstant]
  ring

end

end Schauder.Analyticity
