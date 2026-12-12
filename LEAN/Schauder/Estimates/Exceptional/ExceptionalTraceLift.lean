import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLifting

/-! Removal of the source trace for an exceptional scalar mode. -/

namespace Schauder

open scoped ENNReal NNReal

/-- The mollified trace divided by the positive zeroth-order coefficient
leaves a source with zero trace. Both the lift and the new source are
controlled by the original forcing norm. -/
theorem exists_exceptional_trace_lift (k n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
      {f : Point n → ℝ} (hf : cylHolder α 1 f < ⊤),
      let M := (cylHolder α 1 f).toReal
      ∃ F : Vec n → ℝ,
        let S := traceMollify (standardTraceBump n) F
        let lift := fun p => c⁻¹ * S p
        let g := fun p => f p - S p - c⁻¹ * normalizedSuperlinearBase k S p
        (∀ y ∈ Metric.ball (0 : Vec n) 1, has_spine_value 1 f y (F y)) ∧
        HolderWith (cylHolder α 1 f).toNNReal α F ∧
        ContDiffOn ℝ 2 lift (cylinder n 1) ∧
        (∀ p ∈ cylinder n 1, normalizedSuperlinearBase k lift p + c * lift p = f p - g p) ∧
        (∀ p ∈ cylinder n 1, ‖lift p‖ ≤ 2 * c⁻¹ * M) ∧
        (∀ p ∈ cylinder n 1, ‖lift p - F p.2 / c‖ ≤ c⁻¹ * M * p.1 ^ (α : ℝ)) ∧
        (∀ p q, ‖lift p - lift q‖ ≤ c⁻¹ * M * jointDist p q ^ (α : ℝ)) ∧
        (∀ p ∈ cylinder n 1, ‖g p‖ ≤ C * M * p.1 ^ (α : ℝ)) ∧
        (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
          ‖g p - g q‖ ≤ C * M * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨B, hB⟩ := exists_normalizedSuperlinearBase_traceMollify_bounds k n
  have hci : 0 ≤ c⁻¹ := (inv_pos.mpr hc).le
  refine ⟨2 + c⁻¹ * B, by positivity, ?_⟩
  intro α hα hα₁ f hf M
  obtain ⟨F, htrace, hFnorm, hFholder, hSholder, hSapprox, _, hres⟩ :=
    exists_regularized_forcing_trace hα hα₁ hf
  let S := traceMollify (standardTraceBump n) F
  let T := normalizedSuperlinearBase k S
  let lift := fun p => c⁻¹ * S p
  let g := fun p => f p - S p - c⁻¹ * T p
  let A : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hA : A ∘ S = lift := rfl
  have hS : ContDiffOn ℝ 2 S (cylinder n 1) :=
    ((traceMollify_contDiffOn (standardTraceBump n) le_rfl
      (hFholder.continuous hα)).of_le (by simp)).mono (Set.prod_mono_right (Set.subset_univ _))
  have hLift : ContDiffOn ℝ 2 lift (cylinder n 1) := by
    rw [← hA]
    exact A.contDiff.comp_contDiffOn hS
  obtain ⟨hTp, hTi⟩ := hB hα hFholder
  have hscale (x : ℝ) : ‖c⁻¹ * x‖ = c⁻¹ * ‖x‖ := by
    rw [norm_mul, Real.norm_of_nonneg hci]
  have hSp (p : Point n) (hp : p ∈ cylinder n 1) : ‖S p‖ ≤ 2 * M := by
    have hrad : p.1 ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hp.1.1.le hp.1.2.le α.coe_nonneg
    calc
      ‖S p‖ ≤ ‖S p - F p.2‖ + ‖F p.2‖ := by
        simpa only [sub_add_cancel] using norm_add_le (S p - F p.2) (F p.2)
      _ ≤ M * p.1 ^ (α : ℝ) + M :=
        add_le_add (hSapprox p.1 hp.1.1.le p.2) (hFnorm p.2)
      _ ≤ 2 * M := by
        have h := mul_le_mul_of_nonneg_left hrad (show 0 ≤ M from ENNReal.toReal_nonneg)
        linarith only [h]
  refine ⟨F, htrace, hFholder, hLift, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    change normalizedSuperlinearBase k lift p + c * lift p = f p - g p
    have hAt := hS.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hp)
    rw [← hA, normalizedSuperlinearBase_comp_clm A k hAt, hA]
    change c⁻¹ * T p + c * (c⁻¹ * S p) = f p - (f p - S p - c⁻¹ * T p)
    rw [← mul_assoc c, mul_inv_cancel₀ hc.ne', one_mul]
    ring
  · intro p hp
    change ‖c⁻¹ * S p‖ ≤ _
    rw [hscale]
    calc
      _ ≤ c⁻¹ * (2 * M) := mul_le_mul_of_nonneg_left (hSp p hp) hci
      _ = _ := by ring
  · intro p hp
    change ‖c⁻¹ * S p - F p.2 / c‖ ≤ _
    rw [div_eq_inv_mul, ← mul_sub, hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSapprox p.1 hp.1.1.le p.2) hci
  · intro p q
    change ‖c⁻¹ * S p - c⁻¹ * S q‖ ≤ _
    rw [← mul_sub, hscale, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hSholder p q) hci
  · intro p hp
    have hT : ‖T p‖ ≤ (B : ℝ) * M * p.1 ^ (α : ℝ) := by
      simpa only [ENNReal.coe_toNNReal_eq_toReal] using hTp p hp
    calc
      ‖g p‖ ≤ ‖f p - S p‖ + c⁻¹ * ‖T p‖ := by
        rw [← hscale]
        exact norm_sub_le _ _
      _ ≤ 2 * M * p.1 ^ (α : ℝ) + c⁻¹ * (B * M * p.1 ^ (α : ℝ)) :=
        add_le_add (hres p hp) (mul_le_mul_of_nonneg_left hT hci)
      _ = _ := by ring
  · intro p hp q hq
    let D := jointDist p q ^ (α : ℝ)
    have hT : ‖T p - T q‖ ≤ (B : ℝ) * M * D := by
      simpa only [ENNReal.coe_toNNReal_eq_toReal] using hTi p hp q hq
    have he : g p - g q = (f p - f q) - (S p - S q) - c⁻¹ * (T p - T q) := by
      dsimp [g]
      ring
    rw [he]
    calc
      _ ≤ ‖f p - f q‖ + ‖S p - S q‖ + c⁻¹ * ‖T p - T q‖ := by
        rw [← hscale]
        exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ ≤ M * D + M * D + c⁻¹ * (B * M * D) :=
        add_le_add (add_le_add (norm_sub_le_cylHolder_mul hα hα₁ hf hp hq) (hSholder p q))
          (mul_le_mul_of_nonneg_left hT hci)
      _ = _ := by change _ = (2 + c⁻¹ * B) * M * D; ring

end Schauder
