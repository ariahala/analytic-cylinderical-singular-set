import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestriction
import Schauder.Geometry.Link.Spectral.LinkHighSobolevCompletion

/-! Extend the weighted tangent eigenfield correspondence to the high
sphere Sobolev completion. -/

namespace Schauder

open scoped InnerProductSpace ENNReal

open private exists_lp_equiv_of_bounded_finset_lifts
  from Schauder.Geometry.Link.Spectral.LinkHighSobolevCompletion

set_option maxHeartbeats 900000 in
/-- Bounds for the coefficient sums and the lifts of finite sequences give
inverse bounded maps between the high Sobolev space and the weighted
coefficient space. -/
theorem exists_hmSobolev_coeff_equiv (P : LinkAtlas 2 hmSphere) {s : ℕ}
    (hinj : Function.Injective (lowerHmSobolevCLM P (Nat.zero_le s)))
    {I : Type*} (b : HilbertBasis I ℝ (HmSobolev P 0)) (w : I → ℝ) (hw : ∀ i, 0 < w i)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ (u : HmSobolev P s) (F : Finset I),
      ∑ i ∈ F, (w i * ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ) ^ 2 ≤
        (C * ‖u‖) ^ 2)
    (hlift : ∀ (F : Finset I) (c : I → ℝ), ∃ u : HmSobolev P s,
      hmLowerJet P (Nat.zero_le s) u.val = ∑ i ∈ F, (c i / w i) • (b i).val ∧
        ‖u‖ ≤ D * Real.sqrt (∑ i ∈ F, (c i) ^ 2)) :
    ∃ E : HmSobolev P s ≃L[ℝ] lp (fun _ : I => ℝ) 2,
      (∀ u i, E u i = w i * ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ) ∧
      ‖E.toContinuousLinearMap‖ ≤ C ∧ ‖E.symm.toContinuousLinearMap‖ ≤ D := by
  classical
  let V := lowerHmSobolevCLM P (Nat.zero_le s)
  let coef (u : HmSobolev P s) (i : I) : ℝ := w i * b.repr (V u) i
  have hform (u : HmSobolev P s) (i : I) :
      coef u i = w i * ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ := by
    change w i * b.repr (V u) i = _
    rw [b.repr_apply_apply, ← lowerHmSobolevCLM_val]
    rfl
  have htwo : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hbnd (u : HmSobolev P s) (F : Finset I) :
      ∑ i ∈ F, ‖coef u i‖ ^ (2 : ℝ≥0∞).toReal ≤ (C * ‖u‖) ^ (2 : ℝ≥0∞).toReal := by
    simpa only [hform, ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      using hcoeff u F
  let L : HmSobolev P s →ₗ[ℝ] lp (fun _ : I => ℝ) 2 :=
    { toFun := fun u => ⟨coef u, memℓp_gen' (hbnd u)⟩
      map_add' := fun u v => by
        apply lp.ext
        funext i
        change w i * b.repr (V (u + v)) i = w i * b.repr (V u) i + w i * b.repr (V v) i
        rw [map_add, map_add, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := fun a u => by
        apply lp.ext
        funext i
        change w i * b.repr (V (a • u)) i = a * (w i * b.repr (V u) i)
        rw [map_smul, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_left_comm] }
  have hL (u : HmSobolev P s) : ‖L u‖ ≤ C * ‖u‖ :=
    lp.norm_le_of_forall_sum_le htwo (mul_nonneg hC (norm_nonneg u)) (hbnd u)
  let T := L.mkContinuous C hL
  have hTapply (u : HmSobolev P s) (i : I) : T u i = coef u i := rfl
  have hinjT : Function.Injective T := by
    intro u v huv
    apply hinj
    apply b.repr.injective
    apply lp.ext
    funext i
    apply mul_left_cancel₀ (hw i).ne'
    exact congrArg (fun a : lp (fun _ : I => ℝ) 2 => a i) huv
  have hfin (F : Finset I) (c : I → ℝ) : ∃ u : HmSobolev P s,
      T u = ∑ i ∈ F, lp.single 2 i (c i) ∧ ‖u‖ ≤ D * ‖∑ i ∈ F, lp.single 2 i (c i)‖ := by
    obtain ⟨u, hu, hn⟩ := hlift F c
    have hVu : V u = ∑ i ∈ F, (c i / w i) • b i := by
      apply Subtype.ext
      rw [show (V u).val = hmLowerJet P (Nat.zero_le s) u.val from lowerHmSobolevCLM_val P _ u]
      change hmLowerJet P (Nat.zero_le s) u.val =
        (hmHighSobolevSubspace P 0).subtype (∑ i ∈ F, (c i / w i) • b i)
      rw [map_sum, hu]
      exact Finset.sum_congr rfl fun _ _ => rfl
    refine ⟨u, ?_, ?_⟩
    · apply lp.ext
      funext i
      change w i * b.repr (V u) i = (∑ j ∈ F, lp.single 2 j (c j)) i
      rw [hVu, map_sum, lp.coeFn_sum, Finset.sum_apply, Finset.mul_sum,
        lp.coeFn_sum, Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, b.repr_self, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases h : i = j
      · subst j
        rw [lp.single_apply_self, lp.single_apply_self, mul_one, mul_div_cancel₀ _ (hw i).ne']
      · rw [lp.single_apply_ne _ _ _ h, lp.single_apply_ne _ _ _ h, mul_zero, mul_zero]
    · have hsq : ‖∑ i ∈ F, lp.single 2 i (c i)‖ ^ 2 = ∑ i ∈ F, (c i) ^ 2 := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
          using lp.norm_sum_single htwo c F
      rwa [← hsq, Real.sqrt_sq (norm_nonneg _)] at hn
  let _ : CompleteSpace (HmSobolev P s) := (isClosed_hmHighSobolevSubspace P s).completeSpace_coe
  obtain ⟨E, hE, hinv⟩ := exists_lp_equiv_of_bounded_finset_lifts T hinjT hD hfin
  refine ⟨E, ?_, ?_, hinv⟩
  · intro u i
    change E.toContinuousLinearMap u i = _
    rw [hE, hTapply, hform]
  · rw [hE]
    exact L.mkContinuous_norm_le hC hL

end Schauder
