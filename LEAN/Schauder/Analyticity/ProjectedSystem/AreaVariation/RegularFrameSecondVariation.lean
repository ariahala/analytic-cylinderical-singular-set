import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartJacobianVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyInverseMetricVariation

/-! # Second variation of the Gram area density at an orthonormal frame -/

namespace Schauder.Analyticity

open Filter
open scoped Topology InnerProductSpace

open private hasDerivAt_det_from_entries from Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartJacobianVariation

variable {N : ℕ}

/-- Jacobi's formula for the positive square root of a matrix determinant
in scalar parameter coordinates. -/
theorem hasDerivAt_sqrt_det_of_entries {G : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (B i j) t) (hp : 0 < (G t).det) :
    HasDerivAt (fun s => Real.sqrt (G s).det)
      (Real.sqrt (G t).det * ((G t)⁻¹ * B).trace / 2) t := by
  apply ((hasDerivAt_det_from_entries hG hp.ne'.isUnit).sqrt hp.ne').congr_deriv
  field_simp [(Real.sqrt_pos.mpr hp).ne']
  nlinarith only [Real.sq_sqrt hp.le,
    congrArg (fun z => z * ((G t)⁻¹ * B).trace) (Real.sq_sqrt hp.le)]

private theorem hasDerivAt_trace_mul_of_entries
    {L R : ℝ → Matrix (Fin N) (Fin N) ℝ} {L' R' : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hL : ∀ i j, HasDerivAt (fun s => L s i j) (L' i j) t)
    (hR : ∀ i j, HasDerivAt (fun s => R s i j) (R' i j) t) :
    HasDerivAt (fun s => (L s * R s).trace) (L' * R t + L t * R').trace t := by
  have h := HasDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) =>
    HasDerivAt.fun_sum fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) => (hL i j).mul (hR j i)
  simpa only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.add_apply,
    Finset.sum_add_distrib,Pi.mul_apply] using! h

/-- At the identity Gram matrix, the second derivative of its area density
depends on the traces of the first and second metric variations. -/
theorem hasDerivAt_deriv_sqrt_det_of_eq_one
    {G B : ℝ → Matrix (Fin N) (Fin N) ℝ} {C : Matrix (Fin N) (Fin N) ℝ}
    (hg : G 0 = 1)
    (hG : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j, HasDerivAt (fun s => G s i j) (B t i j) t)
    (hB : ∀ i j, HasDerivAt (fun t => B t i j) (C i j) 0) :
    HasDerivAt (deriv (fun t => Real.sqrt (G t).det))
      (((B 0).trace)^2/4 + (C.trace - (B 0 * B 0).trace)/2) 0 := by
  have h₀ := hG.self_of_nhds
  have hp : 0 < (G 0).det := by simp [hg]
  have hd := hasDerivAt_sqrt_det_of_entries h₀ hp
  have hpos := (hasDerivAt_det_from_entries h₀ hp.ne'.isUnit).continuousAt.eventually_const_lt hp
  have hInv (i j : Fin N) := hasDerivAt_inverseMatrix_apply_of_entries h₀ hp.ne' i j
  have htrace := hasDerivAt_trace_mul_of_entries hInv hB
  have hprod := (hd.mul htrace).div_const 2
  apply (hprod.congr_of_eventuallyEq _).congr_deriv
  · simp only [hg, inv_one, one_mul, mul_one, Matrix.det_one,Real.sqrt_one, Matrix.neg_mul, Matrix.trace_add,Matrix.trace_neg]
    ring
  · filter_upwards [hG,hpos] with t ht htpos
    exact (hasDerivAt_sqrt_det_of_entries ht htpos).deriv

/-- The Gram Hessian in an arbitrary affine frame direction at an orthonormal
frame. The mixed matrix records the tangential strain of the variation. -/
theorem hasDerivAt_deriv_affineFrameArea {D : ℕ} (F H : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1) :
    let K : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ
    HasDerivAt (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun i => F i+t • H i)).det))
      (K.trace^2/4 + (Matrix.gram ℝ H).trace - (K*K).trace/2) 0 := by
  intro K
  let w (t : ℝ) (i : Fin N) := F i+t • H i
  let G (t : ℝ) := Matrix.gram ℝ (w t)
  let B (t : ℝ) : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪w t i,H j⟫_ℝ + ⟪H i,w t j⟫_ℝ
  let Q := Matrix.gram ℝ H
  have hw (t : ℝ) (i : Fin N) : HasDerivAt (fun s => w s i) (H i) t := by
    simpa [w] using (hasDerivAt_id t).smul_const (H i) |>.const_add (F i)
  have hG (t : ℝ) (i j : Fin N) : HasDerivAt (fun s => G s i j) (B t i j) t :=
    (hw t i).inner ℝ (hw t j)
  have hB (i j : Fin N) : HasDerivAt (fun s => B s i j) ((Q+Q) i j) 0 := by
    have h₁ := (hw 0 i).inner ℝ (hasDerivAt_const 0 (H j))
    have h₂ := (hasDerivAt_const 0 (H i)).inner ℝ (hw 0 j)
    simpa only [Pi.add_apply,inner_zero_left,inner_zero_right,add_zero,zero_add,Matrix.add_apply,
      Matrix.gram_apply,Q,B] using! h₁.add h₂
  have hg : G 0 = 1 := by simpa [G,w] using hF
  have h := hasDerivAt_deriv_sqrt_det_of_eq_one hg (Eventually.of_forall hG) hB
  have h₀ : B 0 = K := by ext i j; simp [B,K,w]
  apply h.congr_deriv
  rw [h₀, Matrix.trace_add]
  dsimp only [Q]
  ring

/-- If every frame velocity is orthogonal to the original frame, the area
Hessian is exactly the sum of its squared norms. -/
theorem hasDerivAt_deriv_affineFrameArea_of_normal {D : ℕ}
    (F H : Fin N → Vec D) (hF : Matrix.gram ℝ F = 1)
    (hH : ∀ i j, ⟪F i,H j⟫_ℝ = 0) :
    HasDerivAt (deriv (fun t : ℝ => Real.sqrt (Matrix.gram ℝ (fun i => F i+t • H i)).det))
      (∑ i, ‖H i‖^2) 0 := by
  apply (hasDerivAt_deriv_affineFrameArea F H hF).congr_deriv
  let K : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪F i,H j⟫_ℝ+⟪H i,F j⟫_ℝ
  have hK : K = 0 := by
    ext i j
    change ⟪F i,H j⟫_ℝ + ⟪H i,F j⟫_ℝ = 0
    have he : ⟪H i,F j⟫_ℝ = ⟪F j,H i⟫_ℝ := real_inner_comm _ _
    rw [hH i j,he,hH j i,add_zero]
  change K.trace^2/4 + (Matrix.gram ℝ H).trace - (K*K).trace/2 = _
  simp [hK, Matrix.trace,Matrix.gram_apply]

end Schauder.Analyticity
