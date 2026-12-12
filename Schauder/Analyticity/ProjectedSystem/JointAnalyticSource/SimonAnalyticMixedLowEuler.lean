import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxRemainder

/-! # Analyticity of the weighted Euler flux on normalized jets -/

namespace Schauder.Analyticity

open scoped ContDiff

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The scaled current divergence is jointly analytic in the jet and its
independent weighted derivatives wherever the moments are analytic near zero. -/
theorem analyticAt_simonScaledEulerFlux [CompleteSpace F] (m : ℕ) (C : Fin (n+1) → E → F) (S : E → F)
    (hC : ∀ j, AnalyticAt ℝ (C j) 0) (hS : AnalyticAt ℝ S 0) :
    AnalyticAt ℝ (simonScaledEulerFlux m C S) 0 := by
  let Z := E × (Fin (n+1) → E)
  let fst := ContinuousLinearMap.fst ℝ E (Fin (n+1) → E)
  let dir (j : Fin (n+1)) : Z →L[ℝ] E :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin (n+1) → E))
  have hFirst : ContDiffAt ℝ ω (fun z : Z => C 0 z.1) 0 :=
    (hC 0).contDiffAt.comp (0 : Z) fst.contDiff.contDiffAt
  have hSource : ContDiffAt ℝ ω (fun z : Z => S z.1) 0 :=
    hS.contDiffAt.comp (0 : Z) fst.contDiff.contDiffAt
  have hTerm (j : Fin (n+1)) : ContDiffAt ℝ ω (fun z : Z => fderiv ℝ (C j) z.1 (z.2 j)) 0 :=
    ((hC j).fderiv.contDiffAt.comp (0 : Z) fst.contDiff.contDiffAt).clm_apply (dir j).contDiff.contDiffAt
  exact (((hFirst.const_smul (m : ℝ)).add (ContDiffAt.sum fun j _ => hTerm j)).sub hSource).analyticAt

/-- Testing translation currents in a finite basis and applying the inverse Gram
map preserves the vanishing value and differential of the weighted divergence. -/
theorem analytic_flat_simonTestedEulerFlux {ι : Type*} [Fintype ι]
    (T : (ι → ℝ) →L[ℝ] F) (m : ℕ) (M : Fin (n+1) → ι → E → ℝ)
    (hM : ∀ j i, AnalyticAt ℝ (M j i) 0 ∧ M j i 0 = 0 ∧ fderiv ℝ (M j i) 0 = 0) :
    let Q := fun z => T (fun i => simonScaledEulerFlux m (fun j => M j i) (fun _ => 0) z)
    AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) Q 0 0 := by
  intro Q
  let L (i : ι) := simonScaledEulerFlux m (fun j => M j i) (fun _ => 0)
  have hL (i : ι) : AnalyticAt ℝ (L i) 0 :=
    analyticAt_simonScaledEulerFlux m _ _ (fun j => (hM j i).1) analyticAt_const
  have hL₀ (i : ι) : L i 0 = 0 := by
    simp [L, simonScaledEulerFlux, (hM 0 i).2.1]
  have hL₁ (i : ι) : fderiv ℝ (L i) 0 = 0 := by
    apply ContinuousLinearMap.ext
    intro x
    rw [fderiv_simonScaledEulerFlux_zero m (fun j => M j i) (fun _ => 0)
      (fun j => (hM j i).1.contDiffAt) (differentiableAt_const 0)]
    simp [fun j => (hM j i).2.2]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun z i => L i z) 0 0 := by
    apply hasFDerivAt_pi''
    intro i
    simpa only [ContinuousLinearMap.comp_zero, ← hL₁ i] using (hL i).differentiableAt.hasFDerivAt
  refine ⟨(T.analyticAt _).comp (AnalyticAt.pi hL), ?_, ?_⟩
  · change T (fun i => L i 0) = 0
    simp only [hL₀, ← Pi.zero_def, map_zero]
  · change HasFDerivAt (𝕜 := ℝ) (T ∘ fun z i => L i z) 0 0
    simpa only [ContinuousLinearMap.comp_zero] using T.hasFDerivAt.comp 0 hd

/-- Subtracting the full affine part commutes with the minus sign of the
degree-one source and leaves a vanishing first jet at the model. -/
theorem analytic_flat_neg_taylorRemainder {f : E → F} (hf : AnalyticAt ℝ f 0) :
    let Q := fun z => -(f z - f 0 - fderiv ℝ f 0 z)
    AnalyticAt ℝ Q 0 ∧ Q 0 = 0 ∧ HasFDerivAt (𝕜 := ℝ) Q 0 0 := by
  intro Q
  refine ⟨((hf.sub analyticAt_const).sub ((fderiv ℝ f 0).analyticAt 0)).neg, ?_, ?_⟩
  · simp only [Q, sub_self, map_zero, neg_zero]
  · change HasFDerivAt (𝕜 := ℝ) (fun z => -(f z - f 0 - fderiv ℝ f 0 z)) 0 0
    simpa only [sub_self, neg_zero] using ((hf.differentiableAt.hasFDerivAt.sub_const (f 0)).fun_sub
      (fderiv ℝ f 0).hasFDerivAt).fun_neg

end Schauder.Analyticity
