module

public import Schauder.Estimates.Exceptional.ExceptionalEulerDecay
public import Schauder.Estimates.Exceptional.ExceptionalEulerDuhamel
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Contraction for the frequency-localized exceptional equation

This is the logarithmic-time ODE argument, applied pointwise in the tangential index.
The forcing is bounded in terms of the supremum of the solution on each slice.
-/

public section

namespace Schauder

open Filter MeasureTheory NormedSpace Set
open scoped Topology

private noncomputable def sliceSup {X : Type*} (u : ℝ → X → ℝ) (I : Set ℝ) : ℝ :=
  sSup (insert 0 {v | ∃ t ∈ I, ∃ x, ‖u t x‖ = v})

private theorem sliceSup_le {X : Type*} {u : ℝ → X → ℝ} {I : Set ℝ} {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ t ∈ I, ∀ x, ‖u t x‖ ≤ M) : sliceSup u I ≤ M := by
  apply csSup_le (insert_nonempty _ _)
  rintro v (rfl | ⟨t, ht, x, rfl⟩)
  · exact hM
  · exact hb t ht x

private theorem sliceSup_nonneg_and_bound {X : Type*} {u : ℝ → X → ℝ} {I : Set ℝ}
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ t ∈ I, ∀ x, ‖u t x‖ ≤ B) :
    0 ≤ sliceSup u I ∧ ∀ t ∈ I, ∀ x, ‖u t x‖ ≤ sliceSup u I := by
  have hS : BddAbove (insert 0 {v | ∃ t ∈ I, ∃ x, ‖u t x‖ = v}) := by
    refine ⟨B, ?_⟩
    rintro v (rfl | ⟨t, ht, x, rfl⟩)
    · exact hB
    · exact hb t ht x
  refine ⟨le_csSup hS (mem_insert _ _), fun t ht x ↦ ?_⟩
  exact le_csSup hS (mem_insert_of_mem _ ⟨t, ht, x, rfl⟩)

private theorem norm_exp_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : E →L[ℝ] E} {K δ : ℝ} (hK : 0 ≤ K)
    (hdecay : ∀ r ≥ 0, ‖exp (r • A)‖ ≤ K * Real.exp (-δ * r))
    {r F : ℝ} (hr : 0 ≤ r) {v : E} (hv : ‖v‖ ≤ F) :
    ‖exp (r • A) v‖ ≤ K * Real.exp (-δ * r) * F :=
  (ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul (hdecay r hr) hv (norm_nonneg _) (by positivity))

/-- A bounded past cannot sustain a solution of the stable exceptional Euler
equation if the forcing is bounded by `L exp (2t)` times the supremum on
each slice. After contraction at sufficiently negative time, an exponential
weight gives contraction up to any later finite time. -/
theorem exceptionalEuler_eq_zero_of_slice_bound {X : Type*} {k c L : ℝ}
    (hk : 0 < k) (hc : 0 < c) (hL : 0 ≤ L) {u v f : ℝ → X → ℝ}
    (hu : ∀ t x, HasDerivAt (fun s ↦ u s x) (v t x) t)
    (hv : ∀ t x, HasDerivAt (fun s ↦ v s x)
      (-c * u t x - k * v t x + f t x) t)
    (hf : ∀ x, Continuous (fun t ↦ f t x))
    (hstrip : ∀ T, ∃ B ≥ 0, ∀ t ≤ T, ∀ x, ‖(u t x, v t x)‖ ≤ B)
    (hforce : ∀ t M, 0 ≤ M → (∀ x, ‖u t x‖ ≤ M) →
      ∀ x, ‖f t x‖ ≤ L * Real.exp (2 * t) * M) :
    ∀ t x, u t x = 0 := by
  let A := exceptionalEulerGenerator k c
  obtain ⟨K, δ, hK, hδ, hdecay⟩ := exceptionalEulerGenerator_exp_decay hk hc
  have hODE (s : ℝ) (x : X) :
      HasDerivAt (fun t ↦ (u t x, v t x)) (A (u s x, v s x) + (0, f s x)) s := by
    simpa only [A, exceptionalEulerGenerator_apply, Prod.mk_add_mk, add_zero] using
      HasDerivAt.prodMk (hu s x) (hv s x)
  have hF (x : X) : Continuous (fun t ↦ ((0 : ℝ), f t x)) :=
    continuous_const.prodMk (hf x)
  have hcontract (T γ : ℝ) (hγ : 0 ≤ γ)
      (hsmall : K * (L * Real.exp (2 * T)) / (δ + γ) < 1)
      (hweighted : ∃ W ≥ 0, ∀ s ≤ T, ∀ x, ‖Real.exp (-γ * s) * u s x‖ ≤ W) :
      ∀ t ≤ T, ∀ x, u t x = 0 := by
    let U : ℝ → X → ℝ := fun s x ↦ Real.exp (-γ * s) * u s x
    let M := sliceSup U (Iic T)
    let C := L * Real.exp (2 * T)
    obtain ⟨W, hW, hWbd⟩ := hweighted
    obtain ⟨hM, hbound⟩ := sliceSup_nonneg_and_bound (u := U) (I := Iic T) hW hWbd
    obtain ⟨B, hB, hBnd⟩ := hstrip T
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hδγ : 0 < δ + γ := add_pos_of_pos_of_nonneg hδ hγ
    have hforceT (s : ℝ) (hs : s ≤ T) (x : X) {F : ℝ} (hF : 0 ≤ F)
        (hU : ∀ y, ‖u s y‖ ≤ F) : ‖((0 : ℝ), f s x)‖ ≤ C * F := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _)]
      refine (hforce s F hF hU x).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hs])) hL) hF
    have hval (s : ℝ) (hs : s ≤ T) (x : X) : ‖u s x‖ ≤ Real.exp (γ * s) * M := by
      have hE : Real.exp (γ * s) * Real.exp (-γ * s) = 1 := by
        rw [← Real.exp_add, show γ * s + -γ * s = 0 by ring, Real.exp_zero]
      have h := mul_le_mul_of_nonneg_left (hbound s hs x) (Real.exp_nonneg (γ * s))
      simpa only [U, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), ← mul_assoc, hE,
        one_mul] using h
    have hphase (t : ℝ) (ht : t ≤ T) (x : X) :
        ‖(u t x, v t x)‖ ≤ (K * C * M / (δ + γ)) * Real.exp (γ * t) := by
      rw [eq_integral_Iic_exp_sub_apply_of_bounded_past A hK.le hδ hdecay hB
        (mul_nonneg hC hB) (fun s _ ↦ hODE s x) (fun s hs ↦ hBnd s (hs.trans ht) x)
        (hF x).continuousOn
        (fun s hs ↦ hforceT s (hs.trans ht) x hB fun y ↦
          (norm_fst_le (u s y, v s y)).trans (hBnd s (hs.trans ht) y))]
      let D := K * C * M * Real.exp (-δ * t)
      calc
        _ ≤ ∫ s in Iic t, D * Real.exp ((δ + γ) * s) := by
          apply norm_integral_le_of_norm_le ((integrableOn_exp_mul_Iic hδγ t).const_mul D)
          filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Iic] with s hs
          have h := norm_exp_apply_le hK.le hdecay (sub_nonneg.mpr hs)
            (hforceT s (hs.trans ht) x (by positivity) (hval s (hs.trans ht)))
          refine h.trans_eq ?_
          dsimp [D]
          rw [show -δ * (t - s) = -δ * t + δ * s by ring, Real.exp_add,
            show (δ + γ) * s = δ * s + γ * s by ring, Real.exp_add]
          ring
        _ = _ := by
          rw [integral_const_mul, integral_exp_mul_Iic hδγ]
          dsimp [D]
          calc
            _ = (K * C * M / (δ + γ)) *
                (Real.exp (-δ * t) * Real.exp ((δ + γ) * t)) := by ring
            _ = _ := by rw [← Real.exp_add, show -δ * t + (δ + γ) * t = γ * t by ring]
    have hwval (t : ℝ) (ht : t ≤ T) (x : X) : ‖U t x‖ ≤ K * C * M / (δ + γ) := by
      have h := mul_le_mul_of_nonneg_left
        ((norm_fst_le (u t x, v t x)).trans (hphase t ht x)) (Real.exp_nonneg (-γ * t))
      have hE : Real.exp (-γ * t) * Real.exp (γ * t) = 1 := by
        rw [← Real.exp_add, show -γ * t + γ * t = 0 by ring, Real.exp_zero]
      rw [show Real.exp (-γ * t) * ((K * C * M / (δ + γ)) * Real.exp (γ * t)) =
        (K * C * M / (δ + γ)) * (Real.exp (-γ * t) * Real.exp (γ * t)) by ring,
        hE, mul_one] at h
      simpa only [U, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)] using h
    have hcon : M ≤ (K * C / (δ + γ)) * M :=
      (sliceSup_le (by positivity : 0 ≤ K * C * M / (δ + γ)) hwval).trans_eq (by ring)
    have hM0 : M = 0 := by
      change K * C / (δ + γ) < 1 at hsmall
      nlinarith only [hcon, hM, hsmall]
    exact fun t ht x ↦ norm_le_zero_iff.mp (by simpa only [hM0, mul_zero] using hval t ht x)
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (2 * t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atBot (by norm_num) tendsto_id)
  have hsmall : ∀ᶠ T : ℝ in atBot, K * (L * Real.exp (2 * T)) / δ < 1 := by
    have ht : Tendsto (fun T : ℝ ↦ K * (L * Real.exp (2 * T)) / δ) atBot (𝓝 0) := by
      simpa only [mul_zero, zero_div] using ((hexp.const_mul L).const_mul K).div_const δ
    exact ht.eventually_lt_const zero_lt_one
  obtain ⟨T₀, hT₀⟩ := hsmall.exists
  have hpast : ∀ t ≤ T₀, ∀ x, u t x = 0 := by
    apply hcontract T₀ 0 le_rfl (by simpa only [add_zero] using hT₀)
    obtain ⟨B, hB, hBnd⟩ := hstrip T₀
    refine ⟨B, hB, fun t ht x ↦ ?_⟩
    simpa only [neg_zero, zero_mul, Real.exp_zero, one_mul] using
      (norm_fst_le (u t x, v t x)).trans (hBnd t ht x)
  intro t x
  let γ := K * (L * Real.exp (2 * t))
  have hγ : 0 ≤ γ := by dsimp [γ]; positivity
  have hγsmall : γ / (δ + γ) < 1 :=
    (div_lt_one (add_pos_of_pos_of_nonneg hδ hγ)).mpr (lt_add_of_pos_left _ hδ)
  apply hcontract t γ hγ hγsmall _ t le_rfl x
  obtain ⟨B, hB, hBnd⟩ := hstrip t
  refine ⟨Real.exp (-γ * T₀) * B, by positivity, fun s hs y ↦ ?_⟩
  by_cases hs₀ : s ≤ T₀
  · simpa only [hpast s hs₀ y, mul_zero, norm_zero] using
      mul_nonneg (Real.exp_nonneg (-γ * T₀)) hB
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hE : Real.exp (-γ * s) ≤ Real.exp (-γ * T₀) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_of_not_ge hs₀) (neg_nonpos.mpr hγ))
  exact mul_le_mul hE ((norm_fst_le (u s y, v s y)).trans (hBnd s hs y))
    (norm_nonneg _) (Real.exp_nonneg _)

end Schauder
