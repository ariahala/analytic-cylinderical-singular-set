import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! The nonzero Jacobi eigenvalues and the positive indicial minimum are intrinsic to the link. -/

namespace Schauder

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_nonzero_eigenjet_other_atlas (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {μ : ℝ}
    (h : ∃ v ∈ linkEigenJets A μ, v ≠ 0) : ∃ w ∈ linkEigenJets B μ, w ≠ 0 := by
  obtain ⟨v, ⟨u, hu, hv⟩, hne⟩ := h
  let uB := A.rechartSmoothNormalSection B u
  have huB : satisfies_link_eigen_equation B μ uB := by
    intro j q
    let θ : Γ := (B.param j) q.val
    obtain ⟨i, hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
    have hp : (A.param i) p.val = (B.param j) q.val := (A.param i).right_inv hi
    calc
      -(linkJacobiAt B uB j q) = -(linkJacobiAt A u i p) := by
        simpa only [zero_smul, zero_sub] using
          (A.shiftedJacobiAt_eq_for_other_atlas B hsphere u i j p q hp 0).symm
      _ = μ • (uB.val ((B.param j) q.val)).val := by rw [hu i p, hp]; rfl
  let w := (smoothLinkSobolev B hsphere 0 uB).val
  refine ⟨w, ⟨uB, huB, ae_smoothLinkSobolev B hsphere uB⟩, ?_⟩
  have hnorm : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by
    change ‖v‖ ^ 2 = ‖smoothLinkSobolev B hsphere 0 uB‖ ^ 2
    rw [norm_sq_smoothLinkJet A u v hv, norm_sq_smoothLinkSobolev,
      A.linkSobolevNormSq_eq_for_other_atlas B hsphere u 0]
  intro hw
  have hpos := pow_pos (norm_pos_iff.mpr hne) 2
  rw [hnorm, hw, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hpos
  exact (lt_irrefl 0 hpos)

/-- Recharting the link leaves the set of superlinear indicial exponents unchanged. -/
theorem LinkAtlas.superlinearExponents_eq (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    superlinearExponents A k = superlinearExponents B k := by
  ext γ
  constructor
  · rintro ⟨hγ, μ, hμ, h, heq⟩
    exact ⟨hγ, μ, hμ, exists_nonzero_eigenjet_other_atlas A B hsphere h, heq⟩
  · rintro ⟨hγ, μ, hμ, h, heq⟩
    exact ⟨hγ, μ, hμ, exists_nonzero_eigenjet_other_atlas B A hsphere h, heq⟩

theorem LinkAtlas.is_spectral_exponent_iff (A B : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (γ : ℝ) :
    is_spectral_exponent A k γ ↔ is_spectral_exponent B k γ := by
  unfold is_spectral_exponent
  rw [A.superlinearExponents_eq B hsphere k]

end Schauder
