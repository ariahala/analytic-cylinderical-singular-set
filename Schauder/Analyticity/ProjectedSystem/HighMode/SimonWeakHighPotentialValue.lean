import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPotential

/-! # The curvature multiplier on actual order-zero chart components -/

namespace Schauder.Analyticity
open Filter MeasureTheory Module Set
open scoped InnerProductSpace Topology
noncomputable section

variable {l d m : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
open private potentialSection potentialSection_chart from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighPotential
open private continuous_jacobiGraphComponent jacobiGraphComponent_subseq
  from Schauder.Geometry.Link.Jacobi.LinkJacobiH2GraphClosed
open private linkFrameJet_zero from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- Bounded multiplication by the curvature potential on every section of
the completed angular space, with its a.e. value on each integration cell. -/
theorem exists_weakJacobiPotential (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) :
    ∃ P : LinkSobolev A m →L[ℝ] LinkSobolev A m, ∀ u i,
      ∀ᵐ p ∂(volume : Measure (Vec l)), p ∈ A.integrationCell i →
        linkJetComponent A (P u) 0 (Nat.zero_le m) i Fin.elim0 p =
          linkJacobiPotentialChart A i p (linkJetComponent A u 0 (Nat.zero_le m) i Fin.elim0 p) := by
  obtain ⟨P,hP⟩ := exists_weakHighPotentialCLM A hs m hm
  refine ⟨P,fun u i => ?_⟩
  let J := fun w : LinkSobolev A m => linkJetComponent A w 0 (Nat.zero_le m) i Fin.elim0
  have hJ : Continuous J := continuous_jacobiGraphComponent A 0 _ i Fin.elim0
  obtain ⟨z,hz,hl⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothLinkSobolev A hs m u)
  choose w hw using hz
  obtain ⟨σ,hσ,hx⟩ := jacobiGraphComponent_subseq (hJ.continuousAt.tendsto.comp hl)
  have hy := ((hJ.comp P.continuous).continuousAt.tendsto.comp hl).comp hσ.tendsto_atTop
  obtain ⟨τ,hτ,hy'⟩ := jacobiGraphComponent_subseq hy
  have hadd (j : ℕ) : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∈ A.integrationCell i →
      J (P (z j)) p = linkJacobiPotentialChart A i p (J (z j) p) := by
    rw [← hw j,hP]
    let t : LinkJetIndex A m := ⟨⟨0,Nat.zero_lt_succ m⟩,i,Fin.elim0⟩
    filter_upwards [ae_smoothLinkSobolev A hs (potentialSection A hs (w j)) t,
      ae_smoothLinkSobolev A hs (w j) t] with p hv hu
    intro hp
    change ((smoothLinkSobolev A hs m _).val t) p = linkJacobiPotentialChart A i p
      (((smoothLinkSobolev A hs m _).val t) p)
    rw [hv,hu]
    simp only [weightedJetComponent,t,indicator_of_mem hp,linkFrameJet_zero,map_smul]
    exact congrArg (_ • ·) (potentialSection_chart A hs (w j) i ⟨p,hp.1⟩)
  filter_upwards [hx,hy',ae_all_iff.mpr hadd] with p hx hy he
  intro hp
  apply tendsto_nhds_unique_of_eventuallyEq hy
    ((linkJacobiPotentialChart A i p).continuous.continuousAt.tendsto.comp (hx.comp hτ.tendsto_atTop))
  exact Eventually.of_forall fun j => he _ hp

end
end Schauder.Analyticity
