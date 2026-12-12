import Schauder.Analyticity.ProjectedSystem.AreaVariation.RadialPowerDivergence
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedSourceRemainder

/-! # Model subtraction in the scaled Euler flux -/

namespace Schauder.Analyticity

open scoped ContDiff ENNReal NNReal

noncomputable section

variable {E F W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- The scaled Euler expression in the base directions. At a realized first
jet the second component stores `r ∂ⱼ jet`. The radial exponent is `k - 1`
for the height and translation fluxes, and `k` for the label flux. -/
def simonScaledEulerFlux (m : ℕ) (C : Fin (n+1) → E → F) (S : E → F)
    (z : E × (Fin (n+1) → E)) : F :=
  (m : ℝ) • C 0 z.1 + (∑ j, fderiv ℝ (C j) z.1 (z.2 j)) - S z.1

/-- At fixed first jet the contribution of the weighted jet derivatives
is affine, with linear coefficient given by the derivative of each current. -/
theorem simonScaledEulerFlux_add_weightedDerivatives (m : ℕ) (C : Fin (n+1) → E → F)
    (S : E → F) (z : E) (u v : Fin (n+1) → E) :
    simonScaledEulerFlux m C S (z, u + v) =
      simonScaledEulerFlux m C S (z, u) + (∑ j, fderiv ℝ (C j) z (v j)) := by
  simp only [simonScaledEulerFlux, Pi.add_apply, map_add, Finset.sum_add_distrib]
  abel

/-- The independent jet expression gives the normalized divergence of the
realized current, with the radius multiplying just the base derivatives. -/
theorem simonScaledEulerFlux_eq_currentBalance (m : ℕ) (C : Fin (n+1) → E → F)
    (S : E → F) (u : Point n → E) {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hC : ∀ j, DifferentiableAt ℝ (C j) (u p)) :
    simonScaledEulerFlux m C S (u p, fun j => p.1 • dirDeriv (coordDir n j) u p) =
      (m : ℝ) • C 0 (u p) + p.1 • (∑ j, dirDeriv (coordDir n j) (C j ∘ u) p) - S (u p) := by
  suffices h : (∑ j, fderiv ℝ (C j) (u p) (p.1 • dirDeriv (coordDir n j) u p)) =
      p.1 • (∑ j, dirDeriv (coordDir n j) (C j ∘ u) p) by
    rw [simonScaledEulerFlux, ← h]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, dirDeriv, dirDeriv, ((hC j).hasFDerivAt.comp p hu.hasFDerivAt).fderiv]
  rfl

/-- In a scalar test direction the normalized expression restores exactly
the physical weighted flux divergence and the matching source weight. -/
theorem radialPower_mul_simonScaledEulerFlux (m : ℕ) (C : Fin (n+1) → E → ℝ)
    (S : E → ℝ) (u : Point n → E) {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hC : ∀ j, DifferentiableAt ℝ (C j) (u p)) :
    p.1^m * simonScaledEulerFlux m C S (u p, fun j => p.1 • dirDeriv (coordDir n j) u p) =
      p.1 * (∑ j, dirDeriv (coordDir n j) (fun q => q.1^m * C j (u q)) p) -
        p.1^m * S (u p) := by
  rw [simonScaledEulerFlux_eq_currentBalance m C S u hu hC, mul_sub]
  exact congrArg (fun t : ℝ => t - p.1^m * S (u p))
    (radial_mul_divergence_pow m (fun j => C j ∘ u) p (fun j => (hC j).comp p hu)).symm

/-- The differentiated flux is jointly smooth in the first jet and the
independent weighted base derivatives. -/
theorem contDiffAt_simonScaledEulerFlux (m : ℕ) (C : Fin (n+1) → E → F) (S : E → F)
    (hC : ∀ j, ContDiffAt ℝ 3 (C j) 0) (hS : ContDiffAt ℝ 2 S 0) :
    ContDiffAt ℝ 2 (simonScaledEulerFlux m C S) 0 := by
  let Z := E × (Fin (n+1) → E)
  let fst := ContinuousLinearMap.fst ℝ E (Fin (n+1) → E)
  let dir (j : Fin (n+1)) : Z →L[ℝ] E :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin (n+1) → E))
  have hFirst : ContDiffAt ℝ 2 (fun z : Z => C 0 z.1) 0 :=
    ((hC 0).of_le (by norm_num)).comp (0 : Z) fst.contDiff.contDiffAt
  have hSource : ContDiffAt ℝ 2 (fun z : Z => S z.1) 0 :=
    hS.comp (0 : Z) fst.contDiff.contDiffAt
  have hTerm (j : Fin (n+1)) :
      ContDiffAt ℝ 2 (fun z : Z => fderiv ℝ (C j) z.1 (z.2 j)) 0 :=
    (((hC j).fderiv_right_succ (n := 2)).comp (0 : Z) fst.contDiff.contDiffAt).clm_apply
      (dir j).contDiff.contDiffAt
  exact ((hFirst.const_smul (m : ℝ)).add (ContDiffAt.sum fun j _ => hTerm j)).sub hSource

/-- At the model an infinitesimal weighted derivative is paired only with
the model differential of each current. -/
theorem fderiv_simonScaledEulerFlux_zero (m : ℕ) (C : Fin (n+1) → E → F) (S : E → F)
    (hC : ∀ j, ContDiffAt ℝ 2 (C j) 0) (hS : DifferentiableAt ℝ S 0)
    (z : E × (Fin (n+1) → E)) :
    fderiv ℝ (simonScaledEulerFlux m C S) 0 z =
      (m : ℝ) • fderiv ℝ (C 0) 0 z.1 + (∑ j, fderiv ℝ (C j) 0 (z.2 j)) -
        fderiv ℝ S 0 z.1 := by
  let Z := E × (Fin (n+1) → E)
  let fst := ContinuousLinearMap.fst ℝ E (Fin (n+1) → E)
  let dir (j : Fin (n+1)) : Z →L[ℝ] E :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.snd ℝ E (Fin (n+1) → E))
  have hFirst : HasFDerivAt (fun z : Z => C 0 z.1) ((fderiv ℝ (C 0) 0).comp fst) 0 :=
    ((hC 0).differentiableAt (by simp)).hasFDerivAt.comp (0 : Z) fst.hasFDerivAt
  have hSource : HasFDerivAt (fun z : Z => S z.1) ((fderiv ℝ S 0).comp fst) 0 :=
    hS.hasFDerivAt.comp (0 : Z) fst.hasFDerivAt
  have hTerm (j : Fin (n+1)) :
      HasFDerivAt (fun z : Z => fderiv ℝ (C j) z.1 (z.2 j))
        ((fderiv ℝ (C j) 0).comp (dir j)) 0 := by
    have h := ((hC j).fderiv_right_succ (n := 1)).differentiableAt (by simp)
    have hCoeff : HasFDerivAt (fun z : Z => fderiv ℝ (C j) z.1)
        ((fderiv ℝ (fderiv ℝ (C j)) 0).comp fst) 0 :=
      h.hasFDerivAt.comp (0 : Z) fst.hasFDerivAt
    have hDir : HasFDerivAt (fun z : Z => z.2 j) (dir j) 0 := (dir j).hasFDerivAt
    simpa only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, ContinuousLinearMap.flip_apply,
      map_zero, add_zero] using hCoeff.clm_apply hDir
  have hSum := HasFDerivAt.sum (u := Finset.univ) fun j _ => hTerm j
  have hTotal := ((hFirst.const_smul (m : ℝ)).add hSum).sub hSource
  have hTotal' : HasFDerivAt (simonScaledEulerFlux m C S)
      ((m : ℝ) • (fderiv ℝ (C 0) 0).comp fst + (∑ j, (fderiv ℝ (C j) 0).comp (dir j)) -
        (fderiv ℝ S 0).comp fst) 0 := by
    refine hTotal.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
    simp only [simonScaledEulerFlux, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
  rw [hTotal'.fderiv]
  simp only [sub_apply, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    fst, dir, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply]

/-- Subtracting the model value and derivative of the complete expression
leaves the flux and source remainders with their exact normalized coefficients. -/
theorem simonScaledEulerFlux_taylorRemainder_eq (m : ℕ) (C : Fin (n+1) → E → F) (S : E → F)
    (hC : ∀ j, ContDiffAt ℝ 2 (C j) 0) (hS : DifferentiableAt ℝ S 0)
    (z : E × (Fin (n+1) → E)) :
    simonScaledEulerFlux m C S z - simonScaledEulerFlux m C S 0 -
        fderiv ℝ (simonScaledEulerFlux m C S) 0 z =
      (m : ℝ) • (C 0 z.1 - C 0 0 - fderiv ℝ (C 0) 0 z.1) +
        (∑ j, simonDifferentiatedJetRemainder (C j) (z.1, z.2 j)) -
        (S z.1 - S 0 - fderiv ℝ S 0 z.1) := by
  rw [fderiv_simonScaledEulerFlux_zero m C S hC hS]
  simp only [simonScaledEulerFlux, simonDifferentiatedJetRemainder,
    sub_apply, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, map_zero,
    Finset.sum_const_zero, add_zero, Finset.sum_sub_distrib, smul_sub]
  abel

/-- On a realized base jet the differentiated terms in the Taylor remainder
are the weighted base derivatives of the current remainders. -/
theorem simonScaledEulerFlux_taylorRemainder_eq_currentBalance (m : ℕ)
    (C : Fin (n+1) → E → F) (S : E → F)
    (hC : ∀ j, ContDiffAt ℝ 2 (C j) 0) (hS : DifferentiableAt ℝ S 0)
    (u : Point n → E) {p : Point n} (hu : DifferentiableAt ℝ u p)
    (hCurr : ∀ j, DifferentiableAt ℝ (C j) (u p)) :
    let z := (u p, fun j => p.1 • dirDeriv (coordDir n j) u p)
    let R := fun (f : E → F) (e : E) => f e - f 0 - fderiv ℝ f 0 e
    simonScaledEulerFlux m C S z - simonScaledEulerFlux m C S 0 -
        fderiv ℝ (simonScaledEulerFlux m C S) 0 z =
      (m : ℝ) • R (C 0) (u p) + p.1 • (∑ j, dirDeriv (coordDir n j) (R (C j) ∘ u) p) -
        R S (u p) := by
  intro z R
  rw [simonScaledEulerFlux_taylorRemainder_eq m C S hC hS, Finset.smul_sum]
  have h (j : Fin (n+1)) :
      p.1 • dirDeriv (coordDir n j) (R (C j) ∘ u) p =
        simonDifferentiatedJetRemainder (C j) (z.1, z.2 j) :=
    smul_fderiv_comp_simonTaylorRemainder (C j) u hu (hCurr j) p.1 (coordDir n j)
  simp_rw [h]
  rfl

variable [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- Finite Euler flux contractions of a chart covector have a quadratic
two-point estimate after model subtraction. The fixed linear functional can
evaluate at one chart point or integrate against a fixed angular weight. The
directions select the independent current and source slots. -/
theorem exists_scaledEulerFlux_covectorRemainder_cylHolder_le
    (m : ℕ) (J : E → E →L[ℝ] W) (hJ : ContDiffAt ℝ 3 J 0)
    (L : W →L[ℝ] F) (curr : Fin (n+1) → E) (source : E) :
    let C := fun j u => L (J u (curr j))
    let S := fun u => L (J u source)
    let Q := simonScaledEulerFlux m C S
    let rem := fun u => Q u - Q 0 - fderiv ℝ Q 0 u
    ∃ K ≥ 0, ∃ ρ > 0, ∀ {N : ℕ} (α : ℝ≥0) (R B D : ℝ)
      (u v : Point N → E × (Fin (n+1) → E)),
      0 ≤ B → B < ρ → 0 ≤ D →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
      cylHolder α R (fun x => u x - v x) ≤ ENNReal.ofReal D →
      cylHolder α R (fun x => rem (u x) - rem (v x)) ≤ ENNReal.ofReal (3*K*B*D) := by
  intro C S Q rem
  have hMoment (w : E) : ContDiffAt ℝ 3 (fun u => L (J u w)) 0 :=
    L.contDiff.contDiffAt.comp 0
      ((ContinuousLinearMap.apply ℝ W w).contDiff.contDiffAt.comp 0 hJ)
  exact exists_taylorRemainder_cylHolder_le_of_contDiffAt
    (contDiffAt_simonScaledEulerFlux m C S (fun j => hMoment (curr j))
      ((hMoment source).of_le (by norm_num)))

end

end Schauder.Analyticity
