import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryJacobiInverse
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-! # The least indicial exponent from a nonzero superlinear mode -/

namespace Schauder

open Set

open private finite_linkEigenvalues_le_nat
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryJacobiInverse
open private exists_superlinearExponent_of_eigenjet
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

variable {l d k : ℕ} {Γ : Set (Vec d)}

/-- Once there is a nonzero eigenjet above the degree-one eigenvalue, the
finite spectrum below that eigenvalue's cutoff gives the least positive
superlinear indicial exponent. -/
theorem exists_spectral_exponent_of_superlinear_eigenjet (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {μ₀ : ℝ} (hμ₀ : (k : ℝ) - 1 < μ₀)
    {v₀ : LinkJetL2 A 0} (hv₀ : v₀ ∈ linkEigenJets A μ₀) (h₀ : v₀ ≠ 0) :
    ∃ α, is_spectral_exponent A k α := by
  classical
  obtain ⟨N, hN⟩ := exists_nat_ge μ₀
  let S : Set ℝ := {μ | (k : ℝ) - 1 < μ ∧ μ ≤ μ₀ ∧
    ∃ v : LinkJetL2 A 0, v ∈ linkEigenJets A μ ∧ v ≠ 0}
  have hS : S.Finite := (finite_linkEigenvalues_le_nat A hsphere N).subset
    (fun _ h => ⟨h.2.1.trans hN, h.2.2⟩)
  let F := hS.toFinset
  have h₀F : μ₀ ∈ F := hS.mem_toFinset.mpr ⟨hμ₀, le_rfl, v₀, hv₀, h₀⟩
  have hF : F.Nonempty := ⟨μ₀, h₀F⟩
  let μ := F.min' hF
  have hμ : μ ∈ S := hS.mem_toFinset.mp (F.min'_mem hF)
  obtain ⟨hμhigh, _, v, hv, hne⟩ := hμ
  obtain ⟨α, hα, hroot⟩ := exists_superlinearExponent_of_eigenjet (A := A) hμhigh hv hne
  refine ⟨α, hα, ?_⟩
  intro γ hγ
  obtain ⟨hγpos, ν, hν, ⟨w, hw, hw₀⟩, hrootγ⟩ := hγ
  have hμν : μ ≤ ν := by
    by_cases hcut : ν ≤ μ₀
    · exact F.min'_le _ (hS.mem_toFinset.mpr ⟨hν, hcut, w, hw, hw₀⟩)
    · exact (F.min'_le _ h₀F).trans (lt_of_not_ge hcut).le
  have hαpos : 0 < α := hα.1
  by_contra! hlt
  have hsum : 0 < α + γ + (k : ℝ) := by positivity
  have hlt' := mul_pos (sub_pos.mpr hlt) hsum
  nlinarith only [hlt', hroot, hrootγ, hμν]

end Schauder
