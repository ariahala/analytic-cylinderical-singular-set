import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Lifting a continuous differential through an injective linear map -/

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped Interval Topology

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A continuous candidate differential in the stronger norm is the Fréchet
differential if its image under an injective bounded linear map differentiates
the image of the function. Integrating on segments recovers the increments
before applying the small-remainder criterion. -/
theorem hasFDerivAt_of_injective_comp
    (L : E →L[ℝ] F) (hi : Function.Injective L)
    {U : Set X} (hU : IsOpen U) {u : X → E} {D : X → X →L[ℝ] E}
    (hD : ContinuousOn D U) (hLu : ∀ x ∈ U, HasFDerivAt (L ∘ u) (L.comp (D x)) x)
    {x : X} (hx : x ∈ U) : HasFDerivAt u (D x) x := by
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hNear := hD.continuousAt (hU.mem_nhds hx)
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (hU.mem_nhds hx) (hNear (ball_mem_nhds (D x) hε)))
  filter_upwards [ball_mem_nhds x hr] with y hy
  let v := y-x
  let γ (t : ℝ) := x + t • v
  have hPath (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : γ t ∈ ball x r := by
    have hv : ‖v‖ < r := by simpa only [dist_eq_norm] using mem_ball.mp hy
    rw [mem_ball, dist_eq_norm]
    change ‖x + t • v - x‖ < r
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans_lt hv
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hMap : MapsTo γ (Icc 0 1) U := fun t ht => (hBall (hPath t ht)).1
  have hCont : ContinuousOn (fun t => D (γ t) v) (Icc 0 1) :=
    (hD.comp hγ.continuousOn hMap).clm_apply continuousOn_const
  have hInt := hCont.intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have hFT : ∫ t in (0:ℝ)..1, L (D (γ t) v) = L (u y) - L (u x) := by
    have hDer (t : ℝ) (ht : t ∈ uIcc (0:ℝ) 1) :
        HasDerivAt (fun t => L (u (γ t))) (L (D (γ t) v)) t := by
      have hγ' : HasDerivAt γ v t := by
        simpa only [γ, id_eq, one_smul] using ((hasDerivAt_id' t).smul_const v).const_add x
      exact (hLu _ (hMap (by simpa only [uIcc_of_le (zero_le_one : (0:ℝ) ≤ 1)] using ht))).comp_hasDerivAt t hγ'
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hDer
      ((L.continuous.comp_continuousOn hCont).intervalIntegrable_of_Icc zero_le_one)
    simpa only [γ, v, one_smul, zero_smul, add_zero, add_sub_cancel] using h
  have heq : u y-u x = ∫ t in (0:ℝ)..1, D (γ t) v := by
    apply hi
    rw [map_sub, ← L.intervalIntegral_comp_comm hInt, hFT]
  have hRest : u y-u x-D x v = ∫ t in (0:ℝ)..1, (D (γ t)-D x) v := by
    rw [heq]
    simp only [sub_apply, intervalIntegral.integral_sub hInt intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, one_smul]
  have hBound : ‖u y-u x-D x v‖ ≤ ε*‖v‖ := by
    rw [hRest]
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1)
      (f := fun t => (D (γ t)-D x) v) (C := ε*‖v‖) (fun t ht => by
        have ht' : t ∈ Ioc (0:ℝ) 1 := by simpa only [uIoc_of_le zero_le_one] using ht
        have hclose : ‖D (γ t)-D x‖ < ε :=
          dist_eq_norm (D (γ t)) (D x) ▸ mem_ball.mp (hBall (hPath t ⟨ht'.1.le, ht'.2⟩)).2
        exact ((D (γ t)-D x).le_opNorm v).trans (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg _)))
    simpa only [sub_zero, abs_one, mul_one] using h
  exact hBound

end Schauder
