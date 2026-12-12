import Schauder.PDE.Radial.Lifting.RadialLiftSourceIntegrability
import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- Hölder decay at the radial spine gives an integrable source on the flat unit ball. -/
theorem integrableOn_flatRadialLift_div_radius
    (k n d : ℕ) (hk : 1 ≤ k) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    (M : ℝ≥0) (G : Vec k × Vec n → Vec d) :
    let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let D := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    AEStronglyMeasurable G (volume.restrict D) →
      (∀ p ∈ D, p.1 ≠ 0 → ‖G p‖ ≤ (M : ℝ) * ‖p.1‖ ^ (α : ℝ)) →
      IntegrableOn (fun x : Vec (k + n) => ‖(A x).1‖⁻¹ • G (A x))
        (Metric.ball (0 : Vec (k + n)) 1) := by
  intro A D hG hbound
  let f : Vec k × Vec n → Vec d := fun p => ‖p.1‖⁻¹ • G p
  have hf : IntegrableOn f D :=
    integrableOn_radialLift_div_radius k n d hk α hα₀ hα₁ 1 zero_lt_one M G hG hbound
  obtain ⟨hAvol, hAsq⟩ :
      MeasurePreserving A ∧ ∀ x, ‖x‖ ^ 2 = ‖(A x).1‖ ^ 2 + ‖(A x).2‖ ^ 2 :=
    finAddEquivProd_volume_and_norm k n
  have hEmb : MeasurableEmbedding A :=
    A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpull : IntegrableOn (f ∘ A) (A ⁻¹' D) :=
    (hAvol.integrableOn_comp_preimage hEmb).2 hf
  change IntegrableOn (f ∘ A) (Metric.ball (0 : Vec (k + n)) 1)
  refine hpull.mono_set ?_
  intro x hx
  have hxnorm : ‖x‖ < 1 := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  have hrad : ‖(A x).1‖ ≤ ‖x‖ :=
    le_of_sq_le_sq (by rw [hAsq x]; exact le_add_of_nonneg_right (sq_nonneg _)) (norm_nonneg _)
  have htan : ‖(A x).2‖ ≤ ‖x‖ :=
    le_of_sq_le_sq (by rw [hAsq x]; exact le_add_of_nonneg_left (sq_nonneg _)) (norm_nonneg _)
  change (A x).1 ∈ Metric.ball (0 : Vec k) 1 ∧
    (A x).2 ∈ Metric.ball (0 : Vec n) 1
  simpa only [Metric.mem_ball, dist_zero_right] using
    And.intro (hrad.trans_lt hxnorm) (htan.trans_lt hxnorm)

end Schauder
