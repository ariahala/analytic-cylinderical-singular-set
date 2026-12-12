import Schauder.Geometry.Link.Charts.MinimalLink

/-!
# Radial cones and their vertex

The radial cone over a spherical link consists of the positive rays through
the link together with the origin. Smoothness is tested on the cone as an
embedded subset of the ambient Euclidean space, using local parametrizations
of dimension one greater than that of the link.
-/

namespace Schauder

variable {d : ℕ}

/-- The radial cone over `Γ`, including its vertex. -/
def radialCone (Γ : Set (Vec d)) : Set (Vec d) :=
  insert 0 {x | ∃ (r : ℝ) (θ : Γ), 0 < r ∧ x = r • θ.val}

/-- A point of an embedded set has a smooth `k`-dimensional parametrization
if it lies in the target of an open partial homeomorphism whose ambient
coordinate map is smooth and has injective differential on its source. -/
def is_smooth_embedded_point (k : ℕ) {S : Set (Vec d)} (x : S) : Prop :=
  ∃ e : OpenPartialHomeomorph (Vec k) S,
    x ∈ e.target ∧
    (∀ a : ℕ,
      ContDiffOn ℝ a (fun p : Vec k => (e p).val) e.source) ∧
    (∀ p : Vec k, p ∈ e.source →
      Function.Injective (fderiv ℝ (fun q : Vec k => (e q).val) p))

/-- The radial cone over an `l`-dimensional link has an isolated singularity
at its vertex: every nonzero point is smooth of dimension `l + 1`, and the
vertex is not smooth of that dimension. -/
def has_isolated_cone_vertex (l : ℕ) (Γ : Set (Vec d)) : Prop :=
  (∀ x : radialCone Γ, x.val ≠ 0 → is_smooth_embedded_point (l + 1) x) ∧
    ¬ is_smooth_embedded_point (l + 1)
      (⟨0, Set.mem_insert 0 _⟩ : radialCone Γ)

end Schauder
