import Schauder.Geometry.Link.Sobolev.LinkCoherentSmoothSobolevJets

namespace Schauder

/-- Forgetting higher orders has dense range in the lower-order covariant jet completion. -/
theorem denseRange_lowerLinkSobolevCLM {l d r s : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hrs : r ≤ s) :
    DenseRange (lowerLinkSobolevCLM A hrs) := by
  let L : LinkSobolev A s →ₗ[ℝ] LinkJetL2 A r :=
    (linkSobolevSubspace A r).subtype.comp (lowerLinkSobolevCLM A hrs).toLinearMap
  have hgen : smoothLinkJets A r ⊆ (LinearMap.range L : Set (LinkJetL2 A r)) := by
    intro v hv
    obtain ⟨u, hu⟩ := hv
    obtain ⟨J, hJ, hcoherent⟩ := exists_coherent_smoothLinkSobolev A hsphere u
    have hmatch : (J r).val = v := by
      ext1 t
      apply MeasureTheory.Lp.ext
      filter_upwards [hJ r t, hu t] with p hJp hup
      exact hJp.trans hup.symm
    apply LinearMap.mem_range.mpr
    refine ⟨J s, ?_⟩
    change (lowerLinkSobolevCLM A hrs (J s)).val = v
    rw [hcoherent r s hrs]
    exact hmatch
  have hspan : Submodule.span ℝ (smoothLinkJets A r) ≤ LinearMap.range L :=
    Submodule.span_le.mpr hgen
  intro x
  have hx : x.val ∈ closure (Submodule.span ℝ (smoothLinkJets A r) : Set (LinkJetL2 A r)) :=
    x.property
  have hxrange : x.val ∈ closure (LinearMap.range L : Set (LinkJetL2 A r)) :=
    closure_mono hspan hx
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨z, hz, hdist⟩ := Metric.mem_closure_iff.mp hxrange ε hε
  obtain ⟨y, hy⟩ := LinearMap.mem_range.mp hz
  have hyval : (lowerLinkSobolevCLM A hrs y).val = z := hy
  refine ⟨lowerLinkSobolevCLM A hrs y, ⟨y, rfl⟩, ?_⟩
  rw [← hyval] at hdist
  exact hdist

end Schauder
