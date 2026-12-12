import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonSliceEmbeddingModelEstimates
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonSliceRegularImage

/-! # The base derivative of the transverse reconstruction error -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Error of the reconstructed transverse component from the original
conical coordinate, at the same radius and link angle. -/
noncomputable def simonSliceTransverseError {B : Type*} (v : B → NormalSection Γ)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × B) (θ : Γ) (p : Point n) : Vec d :=
  (simonSlicePoint v V G p θ).1 - p.1 • θ.val

/-- Chain rule for the radial and axial derivatives of the reconstruction,
using the actual direction and transport. The coefficient of the label
derivative in the third term is the physical height. -/
theorem SimonSliceEmbeddingModelBounds.baseDerivative_le
    {C : AnnularChartCover A} {r K : ℝ} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (h : SimonSliceEmbeddingModelBounds C v r K)
    (V : Point n → C(Γ,Vec d)) (G : Point n → Vec d × ↥(linkDegreeOneSubspace A k))
    (θ : Γ) {p : Point n} (hp : 0 ≤ p.1) (hb : (G p).2 ∈ closedBall 0 r)
    (hg : DifferentiableAt ℝ G p) (hh : DifferentiableAt ℝ (fun z => V z θ) p) :
    let dA := ‖fderiv ℝ (Prod.fst ∘ G) p‖
    let dB := ‖fderiv ℝ (Prod.snd ∘ G) p‖
    let b := (G p).2
    DifferentiableAt ℝ (simonSliceTransverseError v V G θ) p ∧
    ‖fderiv ℝ (simonSliceTransverseError v V G θ) p‖ ≤
      dA + (p.1*(K*dB)+K*‖b‖) +
        ((1+K*‖b‖)*‖fderiv ℝ (fun z => V z θ) p‖+(K*dB)*‖V p θ‖) := by
  intro dA dB b
  let A₀ := Prod.fst ∘ G
  let B := Prod.snd ∘ G
  let Δ := fun a => linkDirection (v a) θ - θ.val
  let T := fun a => linkPolarNormalTransportAt (v a) θ
  let u := fun z => V z θ
  have heq : simonSliceTransverseError v V G θ =
      (fun z : Point n => A₀ z + z.1 • Δ (B z) + T (B z) (u z)) := by
    funext z
    simp only [simonSliceTransverseError,simonSlicePoint,A₀,B,Δ,T,u,Function.comp_apply,smul_sub]
    abel
  have hD : DifferentiableAt ℝ Δ b ∧ DifferentiableAt ℝ T b := by
    obtain ⟨i,x,hx,hθ⟩ := C.covers θ
    have hx' : x ∈ closedBall (C.center i) (2*C.radius i) := (closedBall_subset_closedBall
      (by linarith only [(C.good i).1] : C.radius i ≤ 2*C.radius i)) (ball_subset_closedBall hx)
    subst θ
    have hd := ((h.direction i).smooth b hb x hx').comp b (contDiffAt_id.prodMk contDiffAt_const)
    have ht := ((h.transport i).smooth b hb x hx').comp b (contDiffAt_id.prodMk contDiffAt_const)
    refine ⟨hd.differentiableAt (by simp),?_⟩
    have ht' : DifferentiableAt ℝ (fun a => linkPolarNormalTransportAt (v a) (A.param (C.index i) x)-1) b :=
      ht.differentiableAt (by simp)
    simpa only [sub_add_cancel] using ht'.add_const (1 : Vec d →L[ℝ] Vec d)
  let DA := fderiv ℝ A₀ p
  let DB := fderiv ℝ B p
  let DΔ := (fderiv ℝ Δ b).comp DB
  let DT := (fderiv ℝ T b).comp DB
  let Du := fderiv ℝ u p
  let R := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have hDA : HasFDerivAt A₀ DA p := hg.fst.hasFDerivAt
  have hDB : HasFDerivAt B DB p := hg.snd.hasFDerivAt
  have hdΔ : HasFDerivAt (Δ ∘ B) DΔ p := hD.1.hasFDerivAt.comp p hDB
  have hdT : HasFDerivAt (T ∘ B) DT p := hD.2.hasFDerivAt.comp p hDB
  have hR : HasFDerivAt Prod.fst R p := hasFDerivAt_fst
  have hDu : HasFDerivAt u Du p := hh.hasFDerivAt
  have htotal : HasFDerivAt (simonSliceTransverseError v V G θ)
      ((DA + (p.1 • DΔ + R.smulRight (Δ b))) + ((T b).comp Du + DT.flip (u p))) p := by
    rw [heq]
    exact (hDA.add (hR.smul hdΔ)).add (hdT.clm_apply hDu)
  refine ⟨htotal.differentiableAt,?_⟩
  rw [htotal.fderiv]
  have hΔ : ‖DΔ‖ ≤ K*dB := by
    refine ((fderiv ℝ Δ b).opNorm_comp_le DB).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg DB))
    simpa only [Δ,fderiv_sub_const] using h.direction_parameter_derivative_le hb θ
  have hDT : ‖DT‖ ≤ K*dB := ((fderiv ℝ T b).opNorm_comp_le DB).trans
    (mul_le_mul_of_nonneg_right (h.transport_parameter_derivative_le hb θ) (norm_nonneg DB))
  have hscalar : ‖p.1 • DΔ‖ ≤ p.1*(K*dB) := by
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left hΔ hp
  have hr : ‖R.smulRight (Δ b)‖ ≤ K*‖b‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ..)).trans
      (h.direction_error_le hb θ)
  have hTu := ((T b).opNorm_comp_le Du).trans
    (mul_le_mul_of_nonneg_right (h.transport_norm_le hb θ) (norm_nonneg _))
  have hDtU : ‖DT.flip (u p)‖ ≤ (K*dB)*‖V p θ‖ := by
    refine (DT.flip.le_opNorm _).trans ?_
    rw [ContinuousLinearMap.opNorm_flip]
    exact mul_le_mul_of_nonneg_right hDT (norm_nonneg _)
  apply (norm_add_le _ _).trans
  exact add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
    ((norm_add_le _ _).trans (add_le_add hscalar hr))))
    ((norm_add_le _ _).trans (add_le_add hTu hDtU))

end Schauder.Analyticity
