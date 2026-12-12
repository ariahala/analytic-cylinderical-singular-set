import Schauder.Geometry.Link.Jacobi.LinkJacobi

/-!
# Superlinear spectral subspace of the link

Use the order-zero chart realization for the angular L² inner product.
The superlinear projection is the orthogonal projection onto the closed
linear span of the smooth Jacobi eigenmodes above the threshold `k - 1`.
-/

namespace Schauder

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Order-zero chart representatives of smooth sections solving
`-𝒥Γ u = μ u`. Equality in each chart component is almost everywhere. -/
def linkEigenJets (A : LinkAtlas l Γ) (μ : ℝ) : Set (LinkJetL2 A 0) :=
  {v | ∃ u : SmoothNormalSection A, satisfies_link_eigen_equation A μ u ∧
    ∀ t : LinkJetIndex A 0, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p}

/-- Closed span in the order-zero Hilbert space of the modes whose
eigenvalues are strictly greater than `k - 1`. -/
def superlinearSubspace (A : LinkAtlas l Γ) (k : ℕ) :
    Submodule ℝ (LinkJetL2 A 0) :=
  (Submodule.span ℝ
    {v : LinkJetL2 A 0 | ∃ μ : ℝ, (k : ℝ) - 1 < μ ∧ v ∈ linkEigenJets A μ}
  ).topologicalClosure

/-- The L² spectral projection `Π_>`, expressed in the ambient order-zero
chart space. Returning the ambient value allows the condition `Π_> q = q`
to be stated as an equality in that space. -/
def superlinearProjection (A : LinkAtlas l Γ) (k : ℕ) (v : LinkJetL2 A 0) :
    LinkJetL2 A 0 := by
  classical
  let S := superlinearSubspace A k
  have hS : IsClosed (S : Set (LinkJetL2 A 0)) := isClosed_closure
  letI : CompleteSpace S := hS.completeSpace_coe
  exact (S.orthogonalProjectionOnto v).val

/-- Positive indicial exponents coming from nonzero superlinear eigenmodes. -/
def superlinearExponents (A : LinkAtlas l Γ) (k : ℕ) : Set ℝ :=
  {γ | 0 < γ ∧ ∃ μ : ℝ, (k : ℝ) - 1 < μ ∧
    (∃ v ∈ linkEigenJets A μ, v ≠ 0) ∧
    γ * (γ + (k : ℝ)) = μ - ((k : ℝ) - 1)}

/-- The manuscript's minimum condition defining the spectral exponent
`α_sp` for the superlinear subspace. -/
def is_spectral_exponent (A : LinkAtlas l Γ) (k : ℕ) (αsp : ℝ) : Prop :=
  IsLeast (superlinearExponents A k) αsp

end

end Schauder
