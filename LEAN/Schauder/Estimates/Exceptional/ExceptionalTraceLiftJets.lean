import Schauder.Estimates.Exceptional.ExceptionalTraceLift
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-! The weighted jets of the exceptional trace lifting. -/

namespace Schauder

open scoped NNReal

open private rCylGradient_comp_clm rSqCylHessian_comp_clm rCylGradient_component
  rSqCylHessian_component from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-- Every weighted derivative of order one or two of the scalar trace lift
has radial decay and a joint Hölder bound. -/
theorem exists_exceptional_trace_lift_jet_bounds (n : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {H α : ℝ≥0} (hα : 0 < α) {F : Vec n → ℝ},
      HolderWith H α F →
      let lift := fun p => c⁻¹ * traceMollify (standardTraceBump n) F p
      (∀ p ∈ cylinder n 1, ‖rCylGradient lift p‖ + ‖rSqCylHessian lift p‖ ≤
        C * H * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
        ‖rCylGradient lift p - rCylGradient lift q‖ +
          ‖rSqCylHessian lift p - rSqCylHessian lift q‖ ≤
        C * H * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨a, b, hjet⟩ := exists_traceMollify_weighted_coordinate_bounds n
  let C := (∑ i, c⁻¹ * (a i : ℝ)) + ∑ i, ∑ j, c⁻¹ * (b i j : ℝ)
  have hci : 0 ≤ c⁻¹ := inv_nonneg.mpr hc.le
  refine ⟨C, by positivity, ?_⟩
  intro H α hα F hF lift
  let S := traceMollify (standardTraceBump n) F
  let A : ℝ →L[ℝ] ℝ := c⁻¹ • ContinuousLinearMap.id ℝ ℝ
  have hlift : lift = A ∘ S := rfl
  have hS : ContDiffOn ℝ 2 S (cylinder n 1) :=
    ((traceMollify_contDiffOn (standardTraceBump n) le_rfl
      (hF.continuous hα)).of_le (by simp)).mono (Set.prod_mono_right (Set.subset_univ _))
  have hAt (p : Point n) (hp : p ∈ cylinder n 1) : ContDiffAt ℝ 2 S p :=
    hS.contDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds hp)
  have h₁ (p : Point n) (hp : p ∈ cylinder n 1) (i : Fin (n + 1)) :
      rCylGradient lift p i = c⁻¹ * rCylGradient S p i := by
    rw [hlift, rCylGradient_comp_clm A ((hAt p hp).differentiableAt (by decide))]
    rfl
  have h₂ (p : Point n) (hp : p ∈ cylinder n 1) (i j : Fin (n + 1)) :
      rSqCylHessian lift p i j = c⁻¹ * rSqCylHessian S p i j := by
    rw [hlift, rSqCylHessian_comp_clm A (hAt p hp)]
    rfl
  obtain ⟨hJ₁, hJ₁', hJ₂, hJ₂'⟩ := hjet hα hF
  have hscale {x B D : ℝ} (h : ‖x‖ ≤ B * (H * D)) :
      ‖c⁻¹ * x‖ ≤ (c⁻¹ * B) * (H * D) := by
    rw [norm_mul, Real.norm_of_nonneg hci, mul_assoc]
    exact mul_le_mul_of_nonneg_left h hci
  have hsum (u : PiLp 2 (fun _ : Fin (n + 1) => ℝ))
      (v : PiLp 2 (fun _ : Fin (n + 1) => PiLp 2 (fun _ : Fin (n + 1) => ℝ))) (D : ℝ)
      (hu : ∀ i, ‖u i‖ ≤ (c⁻¹ * a i) * (H * D))
      (hv : ∀ i j, ‖v i j‖ ≤ (c⁻¹ * b i j) * (H * D)) :
      ‖u‖ + ‖v‖ ≤ C * H * D := by
    change _ ≤ ((∑ i, c⁻¹ * (a i : ℝ)) + ∑ i, ∑ j, c⁻¹ * (b i j : ℝ)) * H * D
    rw [mul_assoc, add_mul, Finset.sum_mul, Finset.sum_mul]
    apply add_le_add
    · exact (norm_piLp_two_le_sum u).trans (Finset.sum_le_sum fun i _ => hu i)
    · apply (norm_piLp_two_le_sum v).trans
      apply Finset.sum_le_sum
      intro i _
      rw [Finset.sum_mul]
      exact (norm_piLp_two_le_sum (v i)).trans (Finset.sum_le_sum fun j _ => hv i j)
  constructor
  · intro p hp
    apply hsum
    · intro i
      rw [h₁ p hp i]
      exact hscale (by simpa only [rCylGradient_component] using hJ₁ i p hp)
    · intro i j
      rw [h₂ p hp i j]
      exact hscale (by simpa only [rSqCylHessian_component] using hJ₂ i j p hp)
  · intro p hp q hq
    apply hsum
    · intro i
      change ‖rCylGradient lift p i - rCylGradient lift q i‖ ≤ _
      rw [h₁ p hp i, h₁ q hq i, ← mul_sub]
      exact hscale (by simpa only [rCylGradient_component] using hJ₁' i p q hp hq)
    · intro i j
      change ‖rSqCylHessian lift p i j - rSqCylHessian lift q i j‖ ≤ _
      rw [h₂ p hp i j, h₂ q hq i j, ← mul_sub]
      exact hscale (by simpa only [rSqCylHessian_component] using hJ₂' i j p q hp hq)

end Schauder
