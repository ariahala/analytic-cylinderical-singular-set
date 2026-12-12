import Schauder.Analyticity.Foundations.SharedAnalysis.HilbertClosedBallImage
import Schauder.Analysis.Holder.CylinderHolderBound

/-!
# Retain higher Sobolev lifts when lower-order jets converge
-/

namespace Schauder.Analyticity

open Filter
open scoped ENNReal NNReal Topology

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ}

/-- Uniform value and increment bounds on Hilbert lifts pass to the unique
higher-order lift of the pointwise lower-order limit. -/
theorem exists_cylHolder_hilbert_lift_of_tendsto (L : H →L[ℝ] F)
    (hL : Function.Injective L) (α A B : ℝ≥0) (R : ℝ)
    (u : ℕ → Point n → H) (f : Point n → F)
    (hA : ∀ i p, p ∈ cylinder n R → ‖u i p‖ ≤ (A : ℝ))
    (hB : ∀ i p, p ∈ cylinder n R → ∀ q, q ∈ cylinder n R →
      ‖u i p - u i q‖ ≤ (B : ℝ) * jointDist p q ^ (α : ℝ))
    (hLim : ∀ p ∈ cylinder n R, Tendsto (fun i => L (u i p)) atTop (𝓝 (f p))) :
    ∃ g : Point n → H, (∀ p ∈ cylinder n R, L (g p) = f p) ∧
      cylHolder α R g ≤ ((A + B : ℝ≥0) : ℝ≥0∞) := by
  classical
  have hl (p : cylinder n R) : ∃ a : H, ‖a‖ ≤ (A : ℝ) ∧ L a = f p :=
    exists_hilbert_lift_of_tendsto L (fun i => hA i p p.property) (hLim p p.property)
  choose v hv using hl
  let g (p : Point n) := if hp : p ∈ cylinder n R then v ⟨p, hp⟩ else 0
  have hVal (p : Point n) (hp : p ∈ cylinder n R) : ‖g p‖ ≤ (A : ℝ) ∧ L (g p) = f p := by
    dsimp only [g]
    rw [dif_pos hp]
    exact hv ⟨p, hp⟩
  refine ⟨g, fun p hp => (hVal p hp).2, ?_⟩
  refine cylHolder_le_of_pointwise α R g A B (fun p hp => (hVal p hp).1) ?_
  intro p hp q hq
  have hd : Tendsto (fun i => L (u i p - u i q)) atTop (𝓝 (f p - f q)) := by
    simp only [map_sub]
    exact (hLim p hp).sub (hLim q hq)
  obtain ⟨w, hwB, hwL⟩ :=
    exists_hilbert_lift_of_tendsto L (fun i => hB i p hp q hq) hd
  have he : g p - g q = w := by
    apply hL
    rw [map_sub, (hVal p hp).2, (hVal q hq).2, hwL]
  rwa [he]

end Schauder.Analyticity
