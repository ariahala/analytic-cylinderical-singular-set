import Schauder.Analyticity.Foundations.ModelCone.Cylinders

/-!
# Directional integrability and coordinates on the nearby links

The parameter space is the degree-one normal Jacobi eigenspace with its angular
L² norm. This amounts to using the fixed isometry I₁ of the manuscript to identify
the coefficient space V₁ with E₁.
-/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Convergence of smooth normal graph heights to zero in the compact-open C²
topology. The atlas is finite and the link compact. On each compact subset
of a chart this tests the uniform ambient chart derivatives of orders 0, 1, 2. -/
def tendsToZeroC2 {X : Type*} (A : LinkAtlas l Γ)
    (w : X → SmoothNormalSection A) (F : Filter X) : Prop :=
  ∀ (i : Fin A.count) (K : Set (Vec l)), IsCompact K → K ⊆ (A.param i).source →
    ∀ j : ℕ, j ≤ 2 → ∀ η : ℝ, 0 < η → ∀ᶠ x in F, ∀ p ∈ K,
      ‖iteratedFDeriv ℝ j (fun q => ((w x).val (A.param i q)).val) p‖ < η

/-- The spherical normal graph is embedded and its radial cone is a
multiplicity-one minimal cone with isolated singularity at the vertex. -/
def isMinimalLinkGraph (A : LinkAtlas l Γ) (v : SmoothNormalSection A) : Prop :=
  Topology.IsEmbedding (linkDirection v.val) ∧
    (∀ (i : Fin A.count) p, p ∈ (A.param i).source →
      Function.Injective (fderiv ℝ (fun q => linkDirection v.val (A.param i q)) p)) ∧
    ∃ B : LinkAtlas l (range (linkDirection v.val)), is_minimal_cone_link B

/-- Directional integrability of all degree-one normal Jacobi fields. Express the
integrating family in the spherical normal-graph gauge near t = 0, as in the
proof of the analytic link-family lemma. Its initial normal velocity at θ is
ϕ(θ), so the associated variation at radius r is rϕ(θ). The last clause records
the corresponding first variation of the angular L² projection (equation
`integrating-link-curve`). -/
def DegreeOneIntegrable (A : LinkAtlas l Γ) (k : ℕ) : Prop :=
  ∀ φ : SmoothNormalSection A, satisfies_link_eigen_equation A ((k : ℝ) - 1) φ →
    ∃ w : ℝ → SmoothNormalSection A,
      (w 0).val = 0 ∧
      (∀ t ∈ Ioo (-1 : ℝ) 1, isMinimalLinkGraph A (w t)) ∧
      tendsToZeroC2 A w (𝓝 0) ∧
      (∀ θ : Γ, HasDerivAt (fun t => ((w t).val θ).val) (φ.val θ).val 0) ∧
      ∃ (b : ℝ → ↥(linkDegreeOneSubspace A k)) (ζ : ↥(linkDegreeOneSubspace A k)),
        normalizedLinkParameter A k φ ζ ∧
        (∀ t ∈ Ioo (-1 : ℝ) 1, normalizedLinkParameter A k (w t) (b t)) ∧
        HasDerivAt b ζ 0

/-- Local spherical normal-graph coordinates. The height is defined on the
parameter domain. The orthogonal projection fixes the parameter uniquely and
C² convergence at the origin selects the local branch. Existence from
directional integrability and analytic dependence are mathematical obligations. -/
structure NormalizedLinkChart (A : LinkAtlas l Γ) (k : ℕ) where
  domain : Set ↥(linkDegreeOneSubspace A k)
  isOpen_domain : IsOpen domain
  zero_mem : 0 ∈ domain
  height : domain → SmoothNormalSection A
  height_zero : (height ⟨0, zero_mem⟩).val = 0
  parameter : ∀ b : domain, normalizedLinkParameter A k (height b) b.val
  minimal : ∀ b : domain, isMinimalLinkGraph A (height b)
  height_tendsto : tendsToZeroC2 A height (𝓝 (⟨0, zero_mem⟩ : domain))

end

end Schauder.Analyticity
