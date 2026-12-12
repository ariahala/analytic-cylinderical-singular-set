import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Schauder.Estimates.Translation.Trace.TraceMollifierSmooth

namespace Schauder

open MeasureTheory

noncomputable section

variable {n : ℕ}

/-- A trace profile dilated by `r`, with an additional weight of order `j`. -/
def scaledTraceProfile (j : ℕ) (ψ : Vec n → ℝ) (r : ℝ) (x : Vec n) : ℝ :=
  (r ^ (n + j))⁻¹ * ψ (r⁻¹ • x)

/-- At order zero, the normalized bump profile is the primitive trace kernel. -/
theorem scaledTraceProfile_zero_eq_traceMollifyKernel
    (φ : ContDiffBump (0 : Vec n)) (r : ℝ) (x : Vec n) :
    scaledTraceProfile 0 (φ.normed volume) r x = traceMollifyKernel φ r x := by
  have hdim : Module.finrank ℝ (Vec n) = n := by
    change Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n
    simp
  simp only [scaledTraceProfile, traceMollifyKernel, Nat.add_zero, hdim]

private theorem inv_pow_succ (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    (r ^ (k + 1))⁻¹ = (r ^ k)⁻¹ * r⁻¹ := by
  rw [pow_succ]
  field_simp [hr, pow_ne_zero k hr]

private theorem hasDerivAt_inv_pow (k : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun s : ℝ => (s ^ k)⁻¹) (-(k : ℝ) * (r ^ (k + 1))⁻¹) r := by
  have hpow : (id : ℝ → ℝ) ^ k = fun s : ℝ => s ^ k := by
    funext s
    simp only [Pi.pow_apply, id_eq]
  have hp : HasDerivAt (fun s : ℝ => s ^ k) ((k : ℝ) * r ^ (k - 1)) r := by
    have h := (hasDerivAt_id r).pow k
    rw [hpow] at h
    simpa using h
  convert hp.inv (pow_ne_zero k hr) using 1
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one]
    simp only [pow_succ]
    field_simp [hr, pow_ne_zero k hr] <;> ring

/-- The radial derivative raises the scaling order and differentiates the profile
along the negative radial direction. -/
theorem deriv_scaledTraceProfile (j : ℕ) {ψ : Vec n → ℝ} {r : ℝ} (hr : 0 < r)
    (x : Vec n) (hψ : DifferentiableAt ℝ ψ (r⁻¹ • x)) :
    deriv (fun s => scaledTraceProfile j ψ s x) r =
      scaledTraceProfile (j + 1)
        (fun z => -((n : ℝ) + (j : ℝ)) * ψ z - fderiv ℝ ψ z z) r x := by
  have hinv : HasDerivAt (fun s : ℝ => s⁻¹) (-r⁻¹ * r⁻¹) r := by
    simpa [inv_pow_succ 1 hr.ne'] using hasDerivAt_inv_pow 1 hr.ne'
  have harg : HasDerivAt (fun s : ℝ => s⁻¹ • x) ((-r⁻¹) • (r⁻¹ • x)) r := by
    rw [smul_smul]
    exact hinv.smul_const x
  have hcomp : HasDerivAt (fun s : ℝ => ψ (s⁻¹ • x))
      ((-r⁻¹) * fderiv ℝ ψ (r⁻¹ • x) (r⁻¹ • x)) r := by
    simpa only [Function.comp_def, map_smul, smul_eq_mul] using
      hψ.hasFDerivAt.comp_hasDerivAt r harg
  have hweight := hasDerivAt_inv_pow (n + j) hr.ne'
  simp only [scaledTraceProfile, ← Nat.add_assoc]
  calc
    deriv (fun s => (s ^ (n + j))⁻¹ * ψ (s⁻¹ • x)) r = _ :=
      (hweight.mul hcomp).deriv
    _ = _ := by
      rw [inv_pow_succ (n + j) hr.ne', Nat.cast_add]
      ring

/-- The tangential derivative raises the scaling order and differentiates the
profile in the given spatial direction. -/
theorem fderiv_scaledTraceProfile_apply (j : ℕ) {ψ : Vec n → ℝ} {r : ℝ}
    (hr : 0 < r) (x v : Vec n) (hψ : DifferentiableAt ℝ ψ (r⁻¹ • x)) :
    fderiv ℝ (scaledTraceProfile j ψ r) x v =
      scaledTraceProfile (j + 1) (fun z => fderiv ℝ ψ z v) r x := by
  let L : Vec n →L[ℝ] Vec n := r⁻¹ • ContinuousLinearMap.id ℝ (Vec n)
  let A : ℝ →L[ℝ] ℝ := (r ^ (n + j))⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have harg : HasFDerivAt (fun y : Vec n => r⁻¹ • y) L x := L.hasFDerivAt
  have hprofile : HasFDerivAt (scaledTraceProfile j ψ r)
      (A.comp ((fderiv ℝ ψ (r⁻¹ • x)).comp L)) x :=
    A.hasFDerivAt.comp x (hψ.hasFDerivAt.comp x harg)
  rw [hprofile.fderiv]
  simp only [A, L, ContinuousLinearMap.comp_apply, smul_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_eq_mul, scaledTraceProfile,
    ← Nat.add_assoc, inv_pow_succ (n + j) hr.ne', mul_assoc]

end

end Schauder
