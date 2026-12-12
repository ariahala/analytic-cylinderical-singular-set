import Schauder.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

namespace Schauder

open MeasureTheory
open scoped BigOperators ContDiff

noncomputable section

/-- The tangential derivative of the mollifier profile in a fixed direction. -/
def traceTangentKernel {n : ℕ} (v : Vec n) (ψ : Vec n → ℝ) (x : Vec n) : ℝ :=
  fderiv ℝ ψ x v

/-- The scale derivative kernel, with the extra normalization of order `j`. -/
def traceScaleKernel {n : ℕ} (j : ℕ) (ψ : Vec n → ℝ) (x : Vec n) : ℝ :=
  -((n : ℝ) + (j : ℝ)) * ψ x - fderiv ℝ ψ x x

variable {n : ℕ} {ψ : Vec n → ℝ}

private theorem smooth_traceTangentKernel (hs : ContDiff ℝ ∞ ψ) (v : Vec n) :
    ContDiff ℝ ∞ (traceTangentKernel v ψ) :=
  (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- A tangential kernel is smooth, compactly supported, and has zero integral. -/
theorem traceTangentKernel_properties {n : ℕ} {ψ : Vec n → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (v : Vec n) :
    ContDiff ℝ ∞ (traceTangentKernel v ψ) ∧ HasCompactSupport (traceTangentKernel v ψ) ∧
    (∫ x, traceTangentKernel v ψ x) = 0 := by
  have hSmooth := smooth_traceTangentKernel hs v
  have hSupport : HasCompactSupport (traceTangentKernel v ψ) := hc.fderiv_apply ℝ v
  have hψ : Integrable ψ := hs.continuous.integrable_of_hasCompactSupport hc
  have hKernel : Integrable (fun x => fderiv ℝ ψ x v) :=
    hSmooth.continuous.integrable_of_hasCompactSupport hSupport
  refine ⟨hSmooth, hSupport, ?_⟩
  have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Vec n => (1 : ℝ)) (g := ψ) (v := v)
    (by simp)
    (by simpa only [one_mul] using hKernel)
    (by simpa only [one_mul] using hψ)
    (fun _ _ => by fun_prop)
    (fun x _ => hs.differentiable (by simp) x)
  change (∫ x, fderiv ℝ ψ x v) = 0
  simpa using hParts

private theorem compactSupport_mul_profile {g : Vec n → ℝ}
    (hg : HasCompactSupport g) (a : Vec n → ℝ) :
    HasCompactSupport (fun x => a x * g x) := by
  apply HasCompactSupport.of_support_subset_isCompact hg
  intro x hx
  by_contra hOutside
  have hgx : g x = 0 := image_eq_zero_of_notMem_tsupport hOutside
  apply hx
  change a x * g x = 0
  rw [hgx, mul_zero]

private theorem traceEuler_eq_sum (x : Vec n) :
    fderiv ℝ ψ x x =
      ∑ i : Fin n, x i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  calc
    fderiv ℝ ψ x x = fderiv ℝ ψ x (∑ i, b.repr x i • b i) :=
      congrArg (fun y => fderiv ℝ ψ x y) (b.sum_repr x).symm
    _ = _ := by simp [b, map_sum, EuclideanSpace.basisFun_repr, smul_eq_mul]

private theorem integrable_traceEulerTerm (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Fin n) :
    Integrable (fun x => x i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i)) := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  have hCoord : Continuous (fun x : Vec n => x i) := (EuclideanSpace.proj i).continuous
  have hDeriv : Continuous (fun x => fderiv ℝ ψ x e) :=
    (smooth_traceTangentKernel hs e).continuous
  exact (hCoord.mul hDeriv).integrable_of_hasCompactSupport
    (compactSupport_mul_profile (hc.fderiv_apply ℝ e) (fun x : Vec n => x i))

private theorem integral_traceEulerTerm (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (i : Fin n) :
    (∫ x, x i * fderiv ℝ ψ x (EuclideanSpace.basisFun (Fin n) ℝ i)) = -∫ x, ψ x := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ i
  let c : Vec n →L[ℝ] ℝ := EuclideanSpace.proj i
  have hCoordDeriv (x : Vec n) : fderiv ℝ c x e = 1 := by
    rw [ContinuousLinearMap.fderiv]
    simp [c, e, EuclideanSpace.basisFun_apply]
  have hψ : Integrable ψ := hs.continuous.integrable_of_hasCompactSupport hc
  have hProd : Integrable (fun x => c x * ψ x) :=
    (c.continuous.mul hs.continuous).integrable_of_hasCompactSupport
      (compactSupport_mul_profile hc (fun x => c x))
  have hParts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := c) (g := ψ) (v := e)
    (by simpa only [hCoordDeriv, one_mul] using hψ)
    (integrable_traceEulerTerm hs hc i) hProd
    (fun _ _ => c.differentiableAt)
    (fun x _ => hs.differentiable (by simp) x)
  change (∫ x, c x * fderiv ℝ ψ x e) = -∫ x, ψ x
  simpa only [hCoordDeriv, one_mul] using hParts

private theorem integral_traceEuler (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    (∫ x, fderiv ℝ ψ x x) = -(n : ℝ) * ∫ x, ψ x := by
  simp_rw [traceEuler_eq_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_traceEulerTerm hs hc i)]
  simp_rw [integral_traceEulerTerm hs hc]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_neg, neg_mul]

/-- The scale kernel is smooth and compactly supported; its integral is `-j` times the
integral of the profile. -/
theorem traceScaleKernel_properties {n : ℕ} {ψ : Vec n → ℝ} (hs : ContDiff ℝ ∞ ψ)
    (hc : HasCompactSupport ψ) (j : ℕ) :
    ContDiff ℝ ∞ (traceScaleKernel j ψ) ∧ HasCompactSupport (traceScaleKernel j ψ) ∧
    (∫ x, traceScaleKernel j ψ x) = -(j : ℝ) * ∫ x, ψ x := by
  have hEulerSmooth : ContDiff ℝ ∞ (fun x : Vec n => fderiv ℝ ψ x x) :=
    (hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_id
  have hEulerSupport : HasCompactSupport (fun x : Vec n => fderiv ℝ ψ x x) := by
    apply HasCompactSupport.of_support_subset_isCompact hc
    intro x hx
    by_contra hOutside
    have hZero : fderiv ℝ ψ x = 0 :=
      image_eq_zero_of_notMem_tsupport
        (fun hIn => hOutside (tsupport_fderiv_subset ℝ hIn))
    apply hx
    change fderiv ℝ ψ x x = 0
    rw [hZero, zero_apply]
  refine ⟨(contDiff_const.mul hs).sub hEulerSmooth,
    (compactSupport_mul_profile hc (fun _ => -((n : ℝ) + (j : ℝ)))).sub hEulerSupport,
    ?_⟩
  have hψ : Integrable ψ := hs.continuous.integrable_of_hasCompactSupport hc
  have hEuler : Integrable (fun x : Vec n => fderiv ℝ ψ x x) :=
    hEulerSmooth.continuous.integrable_of_hasCompactSupport hEulerSupport
  change (∫ x, -((n : ℝ) + (j : ℝ)) * ψ x - fderiv ℝ ψ x x) = _
  rw [integral_sub (hψ.const_mul _) hEuler, integral_const_mul, integral_traceEuler hs hc]
  ring

end

end Schauder
