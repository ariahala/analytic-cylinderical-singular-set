import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCovariantAreaFamilyAgreement

/-! # Uniform agreement of the angular area covectors for local link families -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {v w : E → NormalSection Γ}

/-- Two families with the same germ at the model have identical covariant
area densities, full first-jet covectors and their first derivatives on a
single jet ball. Its radius is uniform in the atlas index and angular point. -/
theorem exists_ball_angularFluxAreaCovector_eq_of_eventuallyEq
    (hvw : v =ᶠ[𝓝 0] w) (hk : k = l + 1) :
    ∃ r > (0 : ℝ), ∀ (i : Fin A.count) (x : Vec l) (j : SimonAreaFirstJet E n d l),
      j ∈ ball 0 r →
      let F := simonCovariantAreaFirstJetDensity (n := n) A v hk i x
      let G := simonCovariantAreaFirstJetDensity (n := n) A w hk i x
      F j = G j ∧ fderiv ℝ F j = fderiv ℝ G j ∧
        fderiv ℝ (fderiv ℝ F) j = fderiv ℝ (fderiv ℝ G) j := by
  obtain ⟨r, hr, hAgree⟩ := Metric.mem_nhds_iff.mp hvw
  have hlocal : EqOn v w (ball (0 : E) r) := fun _ hb => hAgree hb
  refine ⟨r, hr, ?_⟩
  intro i x j hj F G
  have hb : j.1 ∈ ball (0 : E) r :=
    mem_ball_zero_iff.mpr ((norm_fst_le j).trans_lt (mem_ball_zero_iff.mp hj))
  exact ⟨simonCovariantAreaFirstJetDensity_eq_of_family_eqOn isOpen_ball hlocal hk i x j hb,
    simonCovariantAreaCovector_fderiv_eq_of_family_eqOn isOpen_ball hlocal hk i x j hb⟩

end Schauder.Analyticity
