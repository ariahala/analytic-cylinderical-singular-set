import Schauder.Geometry.Link.Spectral.LinkJacobiResolvent
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventSpectral
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventSmoothMode
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventWeakSmooth
import Schauder.Geometry.Link.Sobolev.LinkSobolevSmoothGluing

/-! Completeness of the smooth normal Jacobi eigenjets. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The smooth normal Jacobi modes span a dense subspace of the order-zero Sobolev space. -/
theorem linkSobolevSubspace_le_eigenjet_span
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    linkSobolevSubspace A 0 ≤
      (Submodule.span ℝ {v : LinkJetL2 A 0 | ∃ μ : ℝ, v ∈ linkEigenJets A μ}).topologicalClosure := by
  obtain ⟨shift, H, R, _, _, hcompact, hsymm, hinj, hR⟩ :=
    exists_compact_shiftedJacobi_resolvent A hsphere
  refine linkSobolevSubspace_le_eigenjet_span_of_resolvent_eigenspaces A R hcompact hsymm hinj ?_
  intro a u ha _ he
  have hweak (w : shiftedJacobiSmoothCore A hsphere shift) :
      ⟪u, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ =
        a⁻¹ * ⟪u, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ := by
    have h := hR u w
    rw [he] at h
    have hsmul := real_inner_smul_left u (shiftedJacobiCoreImage A hsphere shift w) a
    rw [hsmul] at h
    rw [← h, ← mul_assoc, inv_mul_cancel₀ ha, one_mul]
  obtain ⟨U, hU⟩ := A.exists_smoothNormalSection_of_locally_smoothLinkSobolev_zero hsphere u
    (A.exists_smooth_local_value_of_weak_jacobi_mode hsphere shift a⁻¹ u hweak)
  have h := satisfies_link_eigen_equation_of_smooth_weak_jacobi_mode A hsphere shift a⁻¹ U
    (hU.symm ▸ hweak)
  refine ⟨a⁻¹ - shift, U, h, ?_⟩
  rw [← hU]
  exact ae_smoothLinkSobolev A hsphere U

end Schauder
