import Schauder.PDE.Interior.InteriorBoundedRepresentative

namespace Schauder

open MeasureTheory Set
open scoped NNReal ContDiff

/-- The unit-ball test identity for the interior divergence estimate. -/
def UnitBallWeakDivergence {n m : ℕ} (u : Vec n → Vec m) (A : Fin n → Vec n → Vec m) : Prop :=
  let Ω : Set (Vec n) := Metric.ball 0 1
  ∀ φ : Vec n → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      (∫ x in Ω, (∑ i : Fin n,
        fderiv ℝ (fun z => fderiv ℝ φ z (e i)) x (e i)) • u x) =
        -∑ i : Fin n, ∫ x in Ω, fderiv ℝ φ x (e i) • A i x

/-- The weak equation depends only on the restricted almost-everywhere class of the solution. -/
theorem weakDivergence_unitBall_congr_ae {n m : ℕ} {u w : Vec n → Vec m}
    {A : Fin n → Vec n → Vec m}
    (he : w =ᵐ[volume.restrict (Metric.ball 0 1)] u) (hu : UnitBallWeakDivergence u A) :
    UnitBallWeakDivergence w A := by
  dsimp only [UnitBallWeakDivergence] at hu ⊢
  intro φ hφ hc hs
  refine Eq.trans ?_ (hu φ hφ hc hs)
  apply integral_congr_ae
  filter_upwards [he] with x hx
  rw [hx]

/-- Choose a pointwise bounded, globally integrable representative satisfying the same tests. -/
theorem exists_bounded_unitBall_weakDivergence_representative {n m : ℕ}
    (u : Vec n → Vec m) (A : Fin n → Vec n → Vec m) (B : ℝ≥0)
    (hu : AEStronglyMeasurable u (volume.restrict (Metric.ball 0 1)))
    (hb : ∀ᵐ x ∂volume.restrict (Metric.ball 0 1), ‖u x‖ ≤ (B : ℝ))
    (hweak : UnitBallWeakDivergence u A) :
    ∃ w : Vec n → Vec m, StronglyMeasurable w ∧ Integrable w ∧
      w =ᵐ[volume.restrict (Metric.ball 0 1)] u ∧
      (∀ x ∉ Metric.ball 0 1, w x = 0) ∧ (∀ x, ‖w x‖ ≤ (B : ℝ)) ∧
      UnitBallWeakDivergence w A := by
  obtain ⟨w, hw, hi, he, hz, hB⟩ :=
    exists_stronglyMeasurable_bounded_unitBall_representative u B hu hb
  exact ⟨w, hw, hi, he, hz, hB, weakDivergence_unitBall_congr_ae he hweak⟩

end Schauder
