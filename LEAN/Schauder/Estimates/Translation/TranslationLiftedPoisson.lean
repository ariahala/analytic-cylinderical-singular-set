import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian
import Schauder.PDE.Radial.Lifting.FlatRadialLiftRegularity
import Schauder.PDE.Radial.Coordinates.FlatRadialSpineData
import Schauder.PDE.Radial.Lifting.FlatRadialSourceIntegrability
import Schauder.PDE.Radial.Coordinates.WeakPoissonAcrossRadialSpine

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ContDiff NNReal

/-- The radial lift of the corrected solution satisfies the flat weak Poisson
equation with the integrable source divided by radius. -/
theorem translation_lifted_weakPoisson {k n m : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (M K : ℝ≥0)
    (v g : Point n → Vec (k + m))
    (hv : ContDiffOn ℝ 2 v (cylinder n 1))
    (hbound : ∀ p ∈ cylinder n 1, ‖v p‖ ≤ (M : ℝ))
    (hEq : ∀ p ∈ cylinder n 1, translationOp k v p = p.1⁻¹ • g p) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let D : Set (Vec k × Vec n) := Metric.ball 0 1 ×ˢ Metric.ball 0 1
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let G (p : Vec k × Vec n) : Vec (k + m) := if p.1 = 0 then 0 else g (‖p.1‖, p.2)
    let F (x : Vec (k + n)) : Vec (k + m) := ‖(L x).1‖⁻¹ • G (L x)
    let u (x : Vec (k + n)) : Vec (k + m) := v (‖(L x).1‖, (L x).2)
    AEStronglyMeasurable G (volume.restrict D) →
    (∀ p ∈ D, p.1 ≠ 0 → ‖G p‖ ≤ (K : ℝ) * ‖p.1‖ ^ (α : ℝ)) →
    AEStronglyMeasurable u (volume.restrict B) ∧
    (∀ᵐ x ∂volume.restrict B, ‖u x‖ ≤ (M : ℝ)) ∧
    ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ B →
      (∫ x in B, (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ φ) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) • u x) =
      ∫ x in B, φ x • F x := by
  intro L D B G F u hG hGdecay
  let U : Set (Vec (k + n)) := B \ {x | (L x).1 = 0}
  have hreg := flatRadialLift_contDiffOn_and_mem_cylinder (k := k) v hv
  have hum := flatRadialSpine_aestronglyMeasurable_and_bound hk u (M : ℝ)
    hreg.2.continuousOn (fun x hx => hbound _ (hreg.1 x hx))
  have hF : IntegrableOn F B :=
    integrableOn_flatRadialLift_div_radius k n (k + m) (by omega)
      α hα hα₁ K G hG hGdecay
  refine ⟨hum.1, hum.2, ?_⟩
  intro φ hφ hφc hφB
  apply weakPoisson_of_bounded_offAxis_classical hk hφ hφc hφB hum.1
    ⟨M, fun x hx => hbound _ (hreg.1 x hx)⟩ hreg.2 hF
  intro x hx
  let p : Point n := (‖(L x).1‖, (L x).2)
  have hp : p ∈ cylinder n 1 := hreg.1 x (show x ∈ U from hx)
  change (∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single i 1)
    (EuclideanSpace.single i 1)) = F x
  calc
    _ = translationOp k v p := sum_secondFDeriv_flatRadialLift_eq_translationOp hk hn v hv x hp
    _ = p.1⁻¹ • g p := hEq p hp
    _ = F x := by simp only [p, F, G, ite_eq_right (show (L x).1 ≠ 0 from hx.2)]

end Schauder
