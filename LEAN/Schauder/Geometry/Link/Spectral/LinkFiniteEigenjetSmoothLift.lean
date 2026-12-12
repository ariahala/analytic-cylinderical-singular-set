import Schauder.Geometry.Link.Spectral.LinkSpectrum
import Schauder.Geometry.Link.Sobolev.LinkCoherentSmoothSobolevJets
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open scoped BigOperators

/-- A finite sum of order-zero Jacobi eigenjets has a represented lift at any Sobolev order. -/
theorem exists_smoothLinkSobolev_lift_finset_eigenjets {l d s : ℕ}
    {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {I : Type*} (F : Finset I) (b : I → LinkJetL2 A 0) (μ c : I → ℝ)
    (hb : ∀ i ∈ F, b i ∈ linkEigenJets A (μ i)) :
    ∃ u : LinkSobolev A s, u.val ∈ smoothLinkJets A s ∧
      lowerLinkJet A (Nat.zero_le s) u = ∑ i ∈ F, c i • b i := by
  classical
  have hexists (i : I) (hi : i ∈ F) :
      ∃ v : LinkSobolev A s, v.val ∈ smoothLinkJets A s ∧
        (lowerLinkSobolevCLM A (Nat.zero_le s) v).val = b i := by
    obtain ⟨w, _, hw⟩ := hb i hi
    obtain ⟨J, hrep, hcoh⟩ := exists_coherent_smoothLinkSobolev A hsphere w
    refine ⟨J s, ⟨w, hrep s⟩, ?_⟩
    rw [hcoh 0 s (Nat.zero_le s)]
    ext t
    filter_upwards [hrep 0 t, hw t] with p hp hbp
    exact hp.trans hbp.symm
  let lift (i : I) : LinkSobolev A s :=
    if hi : i ∈ F then Classical.choose (hexists i hi) else 0
  have hlift (i : I) (hi : i ∈ F) :
      (lift i).val ∈ smoothLinkJets A s ∧
        (lowerLinkSobolevCLM A (Nat.zero_le s) (lift i)).val = b i := by
    simpa only [lift, dif_pos hi] using (Classical.choose_spec (hexists i hi))
  refine ⟨∑ i ∈ F, c i • lift i, ?_, ?_⟩
  · rw [← span_smoothLinkJets_eq A hsphere s]
    change (linkSobolevSubspace A s).subtypeL (∑ i ∈ F, c i • lift i) ∈
      Submodule.span ℝ (smoothLinkJets A s)
    rw [map_sum]
    apply Submodule.sum_mem
    intro i hi
    rw [map_smul]
    exact (Submodule.span ℝ (smoothLinkJets A s)).smul_mem (c i)
      (Submodule.subset_span (hlift i hi).1)
  · rw [← lowerLinkSobolevCLM_val A (Nat.zero_le s), map_sum]
    change (linkSobolevSubspace A 0).subtypeL
      (∑ i ∈ F, lowerLinkSobolevCLM A (Nat.zero_le s) (c i • lift i)) =
      ∑ i ∈ F, c i • b i
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [map_smul, map_smul]
    change c i • (lowerLinkSobolevCLM A (Nat.zero_le s) (lift i)).val = c i • b i
    rw [(hlift i hi).2]

end Schauder
