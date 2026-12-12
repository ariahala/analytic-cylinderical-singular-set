import Schauder.Geometry.Link.Spectral.LinkJacobiComplete
import Schauder.Geometry.Link.Spectral.LinkNormalSobolevInfiniteDimensional
import Schauder.Geometry.Link.Spectral.LinkSubthresholdEigenjetSpan
import Schauder.Geometry.Link.Spectral.LinkSpectralExponentMinimum
import Schauder.StationaryLinkCone

/-! # Existence of the spectral exponent for the minimal-cone model -/

namespace Schauder

open Set Metric

variable {l d k m : ℕ} {Γ : Set (Vec d)}

/-- A compact spherical link of positive dimension and positive spherical
codimension has a nonzero normal Jacobi mode above any prescribed degree-one
cutoff. The smooth eigenjets are dense, and those below the cutoff only span
a finite-dimensional subspace. -/
theorem LinkAtlas.exists_spectral_exponent (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (hcodim : l + 1 < d)
    (hne : Nonempty Γ) (k : ℕ) :
    ∃ α, is_spectral_exponent A k α := by
  have hInfinite := A.infiniteDimensional_linkSobolev_zero hsphere hl hcodim hne
  obtain ⟨μ, v, hμ, hv, hvne⟩ :
      ∃ (μ : ℝ) (v : LinkJetL2 A 0), (k : ℝ) - 1 < μ ∧ v ∈ linkEigenJets A μ ∧ v ≠ 0 := by
    by_contra hNoHigh
    let S : Set (LinkJetL2 A 0) := {v | ∃ μ : ℝ, μ ≤ (k : ℝ) ∧ v ∈ linkEigenJets A μ}
    let low := Submodule.span ℝ S
    let _ : FiniteDimensional ℝ low := finiteDimensional_span_subthreshold_eigenjets A hsphere k
    have hspan : Submodule.span ℝ {v : LinkJetL2 A 0 | ∃ μ : ℝ, v ∈ linkEigenJets A μ} ≤ low := by
      apply Submodule.span_le.mpr
      rintro v ⟨μ, hv⟩
      by_cases hz : v = 0
      · rw [hz]
        exact low.zero_mem
      · have hμ : μ ≤ (k : ℝ) - 1 :=
          le_of_not_gt fun h => hNoHigh ⟨μ, v, h, hv, hz⟩
        exact Submodule.subset_span ⟨μ, hμ.trans (sub_le_self _ (by norm_num)), hv⟩
    have hclosed : IsClosed (low : Set (LinkJetL2 A 0)) := low.isClosed_of_finiteDimensional
    have hle := (linkSobolevSubspace_le_eigenjet_span A hsphere).trans
      (Submodule.topologicalClosure_minimal _ hspan hclosed)
    exact hInfinite (Submodule.finiteDimensional_of_le hle)
  exact exists_spectral_exponent_of_superlinear_eigenjet A hsphere hμ hv hvne

variable {Γ₀ : Set (Vec (k + m))}

/-- The model assumptions of Theorem A supply the least positive
superlinear indicial exponent. -/
theorem exists_spectral_exponent_of_minimal_cone_link (A : LinkAtlas (k - 1) Γ₀)
    (hk : 2 ≤ k) (hm : 1 ≤ m) (hc : is_minimal_cone_link A) :
    ∃ α, is_spectral_exponent A k α := by
  have hsphere (θ : Γ₀) : ‖θ.val‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using hc.1.2.1 θ.property
  obtain ⟨θ, hθ⟩ := hc.1.1
  have hne : Nonempty Γ₀ := ⟨⟨θ, hθ⟩⟩
  exact A.exists_spectral_exponent hsphere (by omega) (by omega) hne k

end Schauder
