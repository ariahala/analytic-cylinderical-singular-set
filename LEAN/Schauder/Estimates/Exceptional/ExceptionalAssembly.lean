import Schauder.Estimates.Exceptional.ExceptionalModeSum
import Schauder.Geometry.Link.Spectral.LinkExceptionalBasisTransport
import Schauder.Geometry.Link.Spectral.LinkExceptionalFiniteSpan

/-! Atlas-uniform assembly of the exceptional-mode estimate. -/

namespace Schauder

open Set
open scoped ContDiff ENNReal InnerProductSpace NNReal

noncomputable section

/-- The finite angular decomposition and the scalar trace estimate give
the exceptional estimate. Transporting one basis gives a constant uniform
over all atlases of the link. -/
theorem proposition_4_7_of_exceptional_range_eq_span
    (hRange : ∀ {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (k : ℕ),
      2 ≤ k → is_minimal_spherical_link A →
      exceptionalLinkRange A k = (Submodule.span ℝ {v : LinkJetL2 A 0 |
        ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets A ν ∧
          ∀ w ∈ linkTranslationJets A, ⟪v, w⟫_ℝ = 0} : Set (LinkJetL2 A 0))) :
    proposition_4_7 := by
  classical
  intro k m hk hm Γ n s hn hs α hα hα₁
  by_cases hex : ∃ A : LinkAtlas (k - 1) Γ, is_minimal_cone_link A
  · obtain ⟨A, hA⟩ := hex
    have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (hA.1.2.1 θ.property)
    have hs₂ : 2 ≤ s := by
      by_contra! hs'
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      have hsR : (s : ℝ) < 2 := by exact_mod_cast hs'
      linarith
    let S (B : LinkAtlas (k - 1) Γ) : Submodule ℝ (LinkJetL2 B 0) :=
      Submodule.span ℝ {v | ∃ ν < (k : ℝ) - 1, v ∈ linkEigenJets B ν ∧
        ∀ w ∈ linkTranslationJets B, ⟪v, w⟫_ℝ = 0}
    have hS (B : LinkAtlas (k - 1) Γ) (hB : is_minimal_cone_link B) :
        S B = exceptionalLinkSubspace B k := by
      apply SetLike.coe_injective
      rw [exceptionalLinkSubspace_coe]
      exact (hRange B k hk hB.1).symm
    obtain ⟨j, b, μ, hb, hbEig, hspan⟩ :=
      exists_orthonormal_span_subthreshold_eigenjets_orthogonal_translations A hsphere k
    obtain ⟨U, hU, hrep⟩ :=
      exists_smooth_eigenmode_representatives A hsphere b μ (fun i => (hbEig i).2.1)
    have hj (i : Fin j) : μ i < (k : ℝ) - 1 := (hbEig i).1
    have hk₀ : 0 < k := by omega
    choose C hC using fun i =>
      exists_exceptional_scalar_estimate k n hk₀ (sub_pos.mpr (hj i)) hα hα₁
    have hbEq : (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) = b := funext hrep
    have hbU : Orthonormal ℝ (fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) := by
      rw [hbEq]
      exact hb
    have hbOrth (i : Fin j) (w : LinkJetL2 A 0) (hw : w ∈ linkTranslationJets A) :
        ⟪(smoothLinkSobolev A hsphere 0 (U i)).val, w⟫_ℝ = 0 := by
      rw [hrep]
      exact (hbEig i).2.2 w hw
    have hbSpan : Submodule.span ℝ (range fun i => (smoothLinkSobolev A hsphere 0 (U i)).val) =
        S A := by
      rw [hbEq]
      exact hspan
    refine ⟨exceptionalModeSumConstant A hsphere U s C, ?_⟩
    intro B hB q f
    dsimp only
    intro hmem hq hsup hEq hf
    let U' (i : Fin j) := A.rechartSmoothNormalSection B (U i)
    obtain ⟨hb', hU', _, hSpan'⟩ :=
      A.exceptional_smooth_basis_rechart B hsphere k U μ hbU hj hU hbOrth hbSpan
    have hBSpan : Submodule.span ℝ (range fun i => (smoothLinkSobolev B hsphere 0 (U' i)).val) =
        exceptionalLinkSubspace B k := hSpan'.trans (hS B hB)
    have hNorm (t : ℕ) (i : Fin j) :
        ‖smoothLinkSobolev B hsphere t (U' i)‖₊ = ‖smoothLinkSobolev A hsphere t (U i)‖₊ := by
      apply Subtype.ext
      exact (A.norm_smoothLinkJet_eq_for_other_atlas B hsphere (U i) _ _
        (ae_smoothLinkSobolev A hsphere (U i)) (ae_smoothLinkSobolev B hsphere (U' i))).symm
    have hConst : exceptionalModeSumConstant B hsphere U' s C =
        exceptionalModeSumConstant A hsphere U s C := by
      simp only [exceptionalModeSumConstant, hNorm]
    have h := exceptional_estimate_of_basis B hsphere U' (k := k) (n := n) (s := s)
      hk₀ hs₂ μ hj hU' α hα hα₁ C
      (fun i {_ _} hu hb he hf' =>
        let h := hC i hu hb he hf'; ⟨h.1, h.2.2.1, h.2.2.2⟩)
      hb' hBSpan q f hmem hq hsup hEq hf
    simpa only [hConst] using h
  · exact ⟨0, fun A hA => (hex ⟨A, hA⟩).elim⟩

end

end Schauder
