import Schauder.Geometry.Link.Sobolev.LinkAllOrderWeightedJetMemLp
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

namespace Schauder

open MeasureTheory

/-- A smooth normal section on a unit-sphere link has represented jets at every order, compatible with order restriction. -/
theorem exists_coherent_smoothLinkSobolev {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) :
    ∃ J : (s : ℕ) → LinkSobolev A s,
      (∀ (s : ℕ) (t : LinkJetIndex A s),
        ∀ᵐ p ∂(volume : Measure (Vec l)),
          ((J s).val t) p = weightedJetComponent A u t p) ∧
      (∀ (r s : ℕ) (h : r ≤ s), lowerLinkSobolevCLM A h (J s) = J r) := by
  let jet (s : ℕ) : LinkJetL2 A s :=
    WithLp.toLp 2 (fun t =>
      (LinkAtlas.memLp_weightedJetComponent_all_orders A hsphere u t).toLp)
  have hrepresented (s : ℕ) (t : LinkJetIndex A s) :
      ∀ᵐ p ∂(volume : Measure (Vec l)),
        (jet s t) p = weightedJetComponent A u t p := by
    exact (LinkAtlas.memLp_weightedJetComponent_all_orders A hsphere u t).coeFn_toLp
  have hcore (s : ℕ) : jet s ∈ smoothLinkJets A s := by
    exact ⟨u, fun t => hrepresented s t⟩
  have hsubspace (s : ℕ) : jet s ∈ linkSobolevSubspace A s :=
    Submodule.le_topologicalClosure _
      (Submodule.subset_span (hcore s))
  let J : (s : ℕ) → LinkSobolev A s := fun s => ⟨jet s, hsubspace s⟩
  refine ⟨J, ?_, ?_⟩
  · intro s t
    exact hrepresented s t
  · intro r s h
    apply Subtype.ext
    rw [lowerLinkSobolevCLM_val,
      ← restrictLinkJetCLM_eq_lowerLinkJet A h (J s)]
    ext t
    let t' : LinkJetIndex A s :=
      ⟨⟨t.1.val,
        Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩
    -- Reindexing changes only the order bound, not the weighted component.
    have hcomponent (p : Vec l) :
        weightedJetComponent A u t' p = weightedJetComponent A u t p := by
      rfl
    rw [restrictLinkJetCLM_apply]
    filter_upwards [hrepresented s t', hrepresented r t] with p hs hr
    exact hs.trans ((hcomponent p).trans hr.symm)

end Schauder
