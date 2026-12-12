import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.Ring

/-! # The differentiated implicit equation and stability of its solve -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

/-- Differentiating a local zero graph gives the equation for the derivative
of its solved coordinate, with the two partial derivatives written explicitly. -/
theorem implicitGraph_fderiv_right_comp_eq_neg_left
    {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {F : E × X → Y} {g : E → X} {t : E} {DF : E × X →L[ℝ] Y} {V : E →L[ℝ] X}
    (hF : HasFDerivAt F DF (t, g t)) (hg : HasFDerivAt g V t)
    (hzero : (fun s => F (s, g s)) =ᶠ[𝓝 t] (fun _ => 0)) :
    (DF.comp (inr ℝ E X)).comp V = -(DF.comp (inl ℝ E X)) := by
  let G := (ContinuousLinearMap.id ℝ E).prod V
  have hG : HasFDerivAt (fun s => (s, g s)) G t := (hasFDerivAt_id t).prodMk hg
  have hcomp : HasFDerivAt (fun s => F (s, g s)) (DF.comp G) t := hF.comp t hG
  have hderiv : DF.comp G = 0 :=
    (hcomp.congr_of_eventuallyEq hzero.symm).unique (hasFDerivAt_const (0 : Y) t)
  ext v
  change DF (0, V v) = -DF (v, 0)
  have hsum : DF (0, V v) + DF (v, 0) = 0 := by
    rw [← map_add]
    simpa only [Prod.mk_add_mk, zero_add, add_zero, G, comp_apply, ContinuousLinearMap.prod_apply, id_apply,
      zero_apply] using congrArg (fun M : E →L[ℝ] Y => M v) hderiv
  exact eq_neg_of_add_eq_zero_left hsum

/-- Compare an already solved linear equation with the model inverse.
Closeness to the model controls the error without choosing an inverse
for the perturbed operator. -/
theorem norm_sub_modelInverse_le_of_operator_and_rhs_bounds
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (A : X →L[ℝ] Y) (L : X ≃L[ℝ] Y) {x : X} {b b₀ : Y} {ε δ : ℝ}
    (hx : A x = b) (hA : ‖A - (L : X →L[ℝ] Y)‖ ≤ ε) (hb : ‖b - b₀‖ ≤ δ)
    (hsmall : ‖(L.symm : Y →L[ℝ] X)‖ * ε < 1) :
    ‖x - L.symm b₀‖ ≤
      (‖(L.symm : Y →L[ℝ] X)‖ * (ε * ‖L.symm b₀‖ + δ)) /
        (1 - ‖(L.symm : Y →L[ℝ] X)‖ * ε) := by
  let x₀ := L.symm b₀
  let K := ‖(L.symm : Y →L[ℝ] X)‖
  let M := A - (L : X →L[ℝ] Y)
  have hK : 0 ≤ K := norm_nonneg _
  have hε : 0 ≤ ε := (norm_nonneg _).trans hA
  have hEq : L (x - x₀) = (b - b₀) - M x := by
    have hmodel : L x₀ = b₀ := L.apply_symm_apply b₀
    rw [map_sub, hmodel]
    change L x - b₀ = (b - b₀) - (A x - L x)
    rw [hx]
    abel
  have hxnorm : ‖x‖ ≤ ‖x - x₀‖ + ‖x₀‖ := by
    calc
      ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
  have hMx : ‖M x‖ ≤ ε * (‖x - x₀‖ + ‖x₀‖) := by
    calc
      ‖M x‖ ≤ ‖M‖ * ‖x‖ := M.le_opNorm x
      _ ≤ ε * ‖x‖ := mul_le_mul_of_nonneg_right hA (norm_nonneg x)
      _ ≤ ε * (‖x - x₀‖ + ‖x₀‖) := mul_le_mul_of_nonneg_left hxnorm hε
  have hfirst : ‖x - x₀‖ ≤ K * (δ + ε * (‖x - x₀‖ + ‖x₀‖)) := by
    calc
      ‖x - x₀‖ ≤ K * ‖L (x - x₀)‖ := by
        simpa only [K, ContinuousLinearEquiv.coe_coe, L.symm_apply_apply] using
          (L.symm : Y →L[ℝ] X).le_opNorm (L (x - x₀))
      _ = K * ‖(b - b₀) - M x‖ := by rw [hEq]
      _ ≤ K * (‖b - b₀‖ + ‖M x‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) hK
      _ ≤ K * (δ + ε * (‖x - x₀‖ + ‖x₀‖)) :=
        mul_le_mul_of_nonneg_left (add_le_add hb hMx) hK
  change ‖x - x₀‖ ≤ K * (ε * ‖x₀‖ + δ) / (1 - K * ε)
  apply (le_div_iff₀ (sub_pos.mpr hsmall)).mpr
  calc
    ‖x - x₀‖ * (1 - K * ε) = ‖x - x₀‖ - K * (ε * ‖x - x₀‖) := by ring
    _ ≤ K * (δ + ε * (‖x - x₀‖ + ‖x₀‖)) - K * (ε * ‖x - x₀‖) :=
      sub_le_sub_right hfirst _
    _ = K * (ε * ‖x₀‖ + δ) := by ring

end Schauder.Analyticity
