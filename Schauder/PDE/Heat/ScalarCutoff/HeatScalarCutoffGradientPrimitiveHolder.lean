import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffNearPairTimeIntegral
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- Finitely many directional moments control the unit-time Hessian moment
uniformly in its first direction on the unit ball. -/
private theorem exists_heatScalarCutoff_unitHessianMoment_bound
    {d : ℕ} (v : Vec d) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ u : Vec d, ‖u‖ ≤ 1 →
      (∫ z : Vec d, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z u v‖) ≤ H := by
  classical
  let b := Module.finBasis ℝ (Vec d)
  let c (i : Fin (Module.finrank ℝ (Vec d))) : Vec d →L[ℝ] ℝ :=
    (b.coord i).toContinuousLinearMap
  let T (z : Vec d) := fderiv ℝ (fderiv ℝ (heatKernel 1)) z
  let W (i : Fin (Module.finrank ℝ (Vec d))) (z : Vec d) :=
    ‖c i‖ * ‖T z (b i) v‖
  have hW (i : Fin (Module.finrank ℝ (Vec d))) : Integrable (W i) :=
    (integrable_heatKernel_directional_hessian zero_lt_one (b i) v).norm.const_mul _
  have hsum (s : Finset (Fin (Module.finrank ℝ (Vec d)))) :
      Integrable (fun z => ∑ i ∈ s, W i z) ∧
        (∫ z, ∑ i ∈ s, W i z) = ∑ i ∈ s, ∫ z, W i z := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      refine ⟨(hW i).add ih.1, ?_⟩
      rw [integral_add (hW i) ih.1, ih.2]
  let H := ∑ i, ∫ z, W i z
  refine ⟨H, Finset.sum_nonneg (fun i _ =>
    integral_nonneg (fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))), ?_⟩
  intro u hu
  have hcoord (i : Fin (Module.finrank ℝ (Vec d))) : ‖b.repr u i‖ ≤ ‖c i‖ := by
    change ‖c i u‖ ≤ ‖c i‖
    exact ((c i).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have hpoint (z : Vec d) : ‖T z u v‖ ≤ ∑ i, W i z := by
    have hexpand : T z u v = ∑ i, b.repr u i • T z (b i) v := by
      calc
        T z u v = T z (∑ i, b.repr u i • b i) v :=
          congrArg (fun w => T z w v) (b.sum_repr u).symm
        _ = _ := by
          simp only [map_sum, map_smul, ContinuousLinearMap.sum_apply,
            ContinuousLinearMap.smul_apply]
    rw [hexpand]
    calc
      _ ≤ ∑ i, ‖b.repr u i • T z (b i) v‖ := norm_sum_le _ _
      _ ≤ ∑ i, W i z := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hcoord i) (norm_nonneg _)
  have huT : Integrable (fun z => ‖T z u v‖) :=
    (integrable_heatKernel_directional_hessian zero_lt_one u v).norm
  exact (integral_mono huT (hsum Finset.univ).1 hpoint).trans_eq (hsum Finset.univ).2

/-- The square-time directional gradient primitive is spatially Hölder,
with a constant independent of the target dimension and the source. -/
theorem norm_heatScalarCutoff_gradientPrimitive_sub_le_holder
    (d : ℕ) (v : EuclideanSpace ℝ (Fin d)) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : ℕ} {S : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin q)} {M : ℝ≥0},
        AEStronglyMeasurable S volume → (∀ᵐ z ∂volume, ‖S z‖ ≤ (M : ℝ)) →
        ∀ x y : EuclideanSpace ℝ (Fin d),
          let P (p : EuclideanSpace ℝ (Fin d)) :=
            ∫ s in Ioc (0 : ℝ) 1,
              (2 * s) • (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (p - z) v • S z)
          ‖P x - P y‖ ≤ C * (M : ℝ) * ‖x - y‖ ^ α := by
  obtain ⟨H, hH₀, hH⟩ := exists_heatScalarCutoff_unitHessianMoment_bound v
  let J := ∫ z : Vec d, ‖fderiv ℝ (heatKernel 1) z‖
  let A := 2 * ‖v‖ * J
  let C := 2 * A + (2 * H) / (1 - α)
  have hA₀ : 0 ≤ A :=
    mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (integral_nonneg fun _ => norm_nonneg _)
  have hden : 0 < 1 - α := sub_pos.mpr hα₁
  have hAC : 2 * A ≤ C :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg zero_le_two hH₀) hden.le)
  have hC₀ : 0 ≤ C := (mul_nonneg zero_le_two hA₀).trans hAC
  refine ⟨C, hC₀, ?_⟩
  intro q S M hS hM x y
  let G (p : Vec d) (s : ℝ) :=
    (2 * s) • (∫ z, fderiv ℝ (heatKernel (s ^ 2)) (p - z) v • S z)
  let P (p : Vec d) := ∫ s in Ioc (0 : ℝ) 1, G p s
  let r := ‖x - y‖
  change ‖P x - P y‖ ≤ C * (M : ℝ) * r ^ α
  -- The extra endpoint has zero volume, so the open-strip estimates also
  -- hold on the half-closed strip used by the primitive.
  have hstrip : Ioo (0 : ℝ) 1 ∪ ({1} : Set ℝ) = Ioc 0 1 := by
    ext s
    simp only [mem_union, mem_Ioo, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro (hs | rfl)
      · exact ⟨hs.1, hs.2.le⟩
      · exact ⟨zero_lt_one, le_rfl⟩
    · intro hs
      rcases lt_or_eq_of_le hs.2 with hlt | heq
      · exact Or.inl ⟨hs.1, hlt⟩
      · exact Or.inr heq
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) ({1} : Set ℝ) :=
    Set.disjoint_left.2 fun _ hs ht => hs.2.ne (Set.mem_singleton_iff.mp ht)
  have hnull : (volume : Measure ℝ).restrict ({1} : Set ℝ) = 0 :=
    Measure.restrict_eq_zero.mpr (measure_singleton _)
  have hsingle (p : Vec d) :
      IntegrableOn (G p) (Ioc (0 : ℝ) 1) ∧
        (∫ s in Ioc (0 : ℝ) 1, ‖G p s‖) ≤ A * (M : ℝ) := by
    have h := integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime hS hM p v
    change IntegrableOn (G p) (Ioo (0 : ℝ) 1) ∧
      (∫ s in Ioo (0 : ℝ) 1, ‖G p s‖) ≤ 2 * (M : ℝ) * ‖v‖ * J at h
    have hend : IntegrableOn (G p) ({1} : Set ℝ) := by
      simp [IntegrableOn, hnull]
    rw [← hstrip]
    refine ⟨h.1.union hend, ?_⟩
    rw [setIntegral_union hdisj (measurableSet_singleton (1 : ℝ)) h.1.norm hend.norm,
      hnull, integral_zero_measure, add_zero]
    calc
      _ ≤ 2 * (M : ℝ) * ‖v‖ * J := h.2
      _ = A * (M : ℝ) := by dsimp only [A]; ring
  have hP (p : Vec d) : ‖P p‖ ≤ A * (M : ℝ) :=
    (norm_integral_le_integral_norm (G p)).trans (hsingle p).2
  by_cases hxy : x = y
  · rw [hxy, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hC₀ M.coe_nonneg) (Real.rpow_nonneg (norm_nonneg _) _)
  have hr₀ : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  have hlarge (hr : 1 ≤ r) : ‖P x - P y‖ ≤ C * (M : ℝ) * r ^ α := by
    calc
      _ ≤ ‖P x‖ + ‖P y‖ := norm_sub_le _ _
      _ ≤ A * (M : ℝ) + A * (M : ℝ) := add_le_add (hP x) (hP y)
      _ = (2 * A) * (M : ℝ) := by ring
      _ ≤ C * (M : ℝ) := mul_le_mul_of_nonneg_right hAC M.coe_nonneg
      _ ≤ C * (M : ℝ) * r ^ α := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left
          (Real.one_le_rpow hr hα₀.le) (mul_nonneg hC₀ M.coe_nonneg)
  by_cases hr₁ : r ≤ 1
  · rcases lt_or_eq_of_le hr₁ with hlt | heq
    · let u : Vec d := r⁻¹ • (x - y)
      let K := ∫ z : Vec d, ‖fderiv ℝ (fderiv ℝ (heatKernel 1)) z u v‖
      have hu : ‖u‖ ≤ 1 := by
        change ‖r⁻¹ • (x - y)‖ ≤ 1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr₀.le)]
        change r⁻¹ * r ≤ 1
        rw [inv_mul_cancel₀ hr₀.ne']
      have hcoef :
          2 * (2 * (M : ℝ) * ‖v‖ * J) + (2 * (M : ℝ) * K) / (1 - α) ≤
            C * (M : ℝ) := by
        calc
          _ ≤ 2 * (2 * (M : ℝ) * ‖v‖ * J) + (2 * (M : ℝ) * H) / (1 - α) :=
            add_le_add (le_refl _) (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hH u hu) (mul_nonneg zero_le_two M.coe_nonneg))
              hden.le)
          _ = _ := by dsimp only [C, A]; ring
      have hnear :
          (∫ s in Ioc (0 : ℝ) 1, ‖G x s - G y s‖) ≤
            (2 * (2 * (M : ℝ) * ‖v‖ * J) + (2 * (M : ℝ) * K) / (1 - α)) * r ^ α :=
        (integrableOn_and_integral_norm_heatScalarCutoff_nearPair
          hS hM x y v hα₀ hα₁ hr₀ hlt).2
      have hsub : P x - P y = ∫ s in Ioc (0 : ℝ) 1, (G x s - G y s) :=
        (integral_sub (hsingle x).1 (hsingle y).1).symm
      calc
        _ = ‖∫ s in Ioc (0 : ℝ) 1, (G x s - G y s)‖ := congrArg norm hsub
        _ ≤ ∫ s in Ioc (0 : ℝ) 1, ‖G x s - G y s‖ :=
          norm_integral_le_integral_norm (fun s => G x s - G y s)
        _ ≤ _ := hnear.trans (mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr₀.le _))
    · exact hlarge heq.ge
  · exact hlarge (lt_of_not_ge hr₁).le

end Schauder
