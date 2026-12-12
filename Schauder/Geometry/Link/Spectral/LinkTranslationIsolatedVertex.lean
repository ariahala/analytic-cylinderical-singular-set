import Schauder.Geometry.Link.Spectral.LinkTranslationLocalFlow
import Schauder.Geometry.Link.Spectral.LinkTranslationOffAxis
import Schauder.Geometry.Link.Spectral.LinkTranslationClosedCone
import Schauder.StationaryLinkCone

/-! # Injectivity of translations for a cone with an isolated singular vertex -/

namespace Schauder

open Set

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- For a nonempty regular link of positive dimension on the unit sphere, an
isolated singular cone vertex rules out a nonzero translation in the jet kernel.
The hypothesis on the dimension is exactly the standing condition `2 ≤ k`,
with cone dimension `k = l+1`. -/
theorem linkTranslationJetLinear_injective_of_isolatedVertex (A : LinkAtlas l Γ)
    (hl : 0 < l) (hne : Γ.Nonempty) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hvertex : has_isolated_cone_vertex l Γ) :
    Function.Injective (linkTranslationJetLinear A hsphere) := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  exact eq_zero_of_isolatedVertex_translation hvertex
    (radialCone_translation_of_local (isClosed_radialCone_of_compact A.compact_link hsphere)
      (exists_radialCone_point_line_avoids_zero A hl hne hsphere c)
      (fun _ hx hx' => eventually_mem_radialCone_add_smul_of_linkTranslationJetLinear_eq_zero
        A hsphere c hc hx hx'))

/-- Translation injectivity for the standing minimal-cone assumptions of Theorem A. -/
theorem linkTranslationJetLinear_injective_of_minimalConeLink (A : LinkAtlas l Γ)
    (hl : 0 < l) (h : is_minimal_cone_link A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Function.Injective (linkTranslationJetLinear A hsphere) :=
  linkTranslationJetLinear_injective_of_isolatedVertex A hl h.1.1 hsphere h.2.2

end Schauder
