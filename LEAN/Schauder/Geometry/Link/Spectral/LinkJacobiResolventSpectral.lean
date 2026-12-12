import Schauder.Geometry.Link.Spectral.LinkSpectrum
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! The compact spectral theorem on the space of order-zero link jets. -/

namespace Schauder

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- A closed submodule containing the nonzero-eigenvalue eigenspaces of an
injective compact symmetric operator is the whole Hilbert space. -/
private theorem eq_top_of_compact_eigenspaces_le {X : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] (R : X →L[ℝ] X)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (hinj : Function.Injective R)
    (S : Submodule ℝ X) (hclosed : IsClosed (S : Set X))
    (hmem : ∀ a : ℝ, a ≠ 0 → Module.End.eigenspace R.toLinearMap a ≤ S) : S = ⊤ := by
  letI : CompleteSpace S := hclosed.completeSpace_coe
  have hle : (⨆ a : ℝ, Module.End.eigenspace R.toLinearMap a) ≤ S := by
    apply iSup_le
    intro a
    by_cases ha : a = 0
    · subst a
      have hker : LinearMap.ker R.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr hinj
      rw [Module.End.eigenspace_zero, hker]
      exact bot_le
    exact hmem a ha
  have horth : Sᗮ = ⊥ := bot_unique <| (Submodule.orthogonal_le hle).trans (le_of_eq
    (R.orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hsymm))
  exact Submodule.orthogonal_eq_bot_iff.mp horth

/-- Density of smooth eigenjets follows once each weak eigenspace of the
compact resolvent has been identified with smooth Jacobi modes. -/
theorem linkSobolevSubspace_le_eigenjet_span_of_resolvent_eigenspaces
    (A : LinkAtlas l Γ) (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0)
    (hcompact : IsCompactOperator R) (hsymm : R.IsSymmetric) (hinj : Function.Injective R)
    (hreg : ∀ (a : ℝ) (u : LinkSobolev A 0), a ≠ 0 → u ≠ 0 → R u = a • u →
      ∃ μ : ℝ, u.val ∈ linkEigenJets A μ) :
    linkSobolevSubspace A 0 ≤
      (Submodule.span ℝ {v : LinkJetL2 A 0 | ∃ μ : ℝ, v ∈ linkEigenJets A μ}).topologicalClosure := by
  letI : CompleteSpace (LinkSobolev A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  let V := (Submodule.span ℝ
    {v : LinkJetL2 A 0 | ∃ μ : ℝ, v ∈ linkEigenJets A μ}).topologicalClosure
  let S := V.comap (linkSobolevSubspace A 0).subtype
  have hS : IsClosed (S : Set (LinkSobolev A 0)) := isClosed_closure.preimage continuous_subtype_val
  have htop : S = ⊤ := eq_top_of_compact_eigenspaces_le R hcompact hsymm hinj S hS <| by
    intro a ha u hu
    by_cases hzero : u = 0
    · rw [hzero]
      exact S.zero_mem
    have hR : R u = a • u := Module.End.mem_eigenspace_iff.mp hu
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span (hreg a u ha hzero hR))
  intro v hv
  have hv' : (⟨v, hv⟩ : LinkSobolev A 0) ∈ S := by rw [htop]; trivial
  exact hv'

end Schauder
