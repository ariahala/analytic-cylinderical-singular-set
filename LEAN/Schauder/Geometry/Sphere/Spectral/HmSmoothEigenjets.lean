import Schauder.HarmonicMapFixedEstimate

/-! Smooth eigenvectors for the shifted harmonic-map angular operator. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

/-- High value jets represented by a smooth tangent eigenfield at order two. -/
def hmSmoothEigenjets (P : LinkAtlas 2 hmSphere) (μ : ℝ) : Set (HmSobolev P 0) :=
  {v | ∃ (u : HmSobolev P 2) (U : hmSphere → Vec 3),
    hmLowerJet P (Nat.zero_le 2) u.val = v.val ∧
    has_hm_angular_image P (s := 0) u (μ • v) ∧
    (∀ θ : hmSphere, ⟪U θ, θ.val⟫_ℝ = 0) ∧
    (∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => U ((P.param i) p)) (P.param i).source) ∧
    ∀ t : LinkJetIndex P 2, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (u.val t) p = hmWeightedJet P U t p}

end Schauder
