import Schauder.HarmonicMapFixedEstimate

/-! Continuous order-forgetting maps for the two angular Sobolev scales. -/

namespace Schauder

open MeasureTheory
open scoped BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) {r s : ℕ}

/-- The lower-order jet indices embed by retaining their derivative order,
chart, and all tangent slots. -/
private def lowerLinkJetIndex (h : r ≤ s) : LinkJetIndex A r ↪ LinkJetIndex A s where
  toFun t := ⟨Fin.castLE (Nat.succ_le_succ h) t.1, t.2⟩
  inj' := by
    rintro ⟨i, u⟩ ⟨j, v⟩ he
    have hij : i = j := Fin.ext (congrArg (fun t : LinkJetIndex A s => t.1.val) he)
    subst j
    have huv := Sigma.mk.inj_iff.mp he
    exact Sigma.ext rfl huv.2

/-- Restrict an angular jet to the components of orders at most the lower order. -/
def restrictLinkJetCLM (h : r ≤ s) : LinkJetL2 A s →L[ℝ] LinkJetL2 A r := by
  let j := lowerLinkJetIndex A h
  let L : LinkJetL2 A s →ₗ[ℝ] LinkJetL2 A r :=
    { toFun := fun u => WithLp.toLp 2 (fun t => u (j t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  change (∑ t, ‖u (j t)‖ ^ 2) ≤ ∑ t, ‖u t‖ ^ 2
  rw [← Finset.sum_map Finset.univ j (fun t => ‖u t‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

@[simp]
theorem restrictLinkJetCLM_apply (h : r ≤ s) (v : LinkJetL2 A s) (t : LinkJetIndex A r) :
    restrictLinkJetCLM A h v t =
      v ⟨⟨t.1.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩ := rfl

theorem norm_restrictLinkJetCLM_le (h : r ≤ s) : ‖restrictLinkJetCLM A h‖ ≤ 1 := by
  unfold restrictLinkJetCLM
  apply LinearMap.mkContinuous_norm_le
  exact zero_le_one

theorem norm_restrictLinkJetCLM_apply_le (h : r ≤ s) (v : LinkJetL2 A s) :
    ‖restrictLinkJetCLM A h v‖ ≤ ‖v‖ :=
  ((restrictLinkJetCLM A h).le_opNorm v).trans
    (mul_le_of_le_one_left (norm_nonneg _) (norm_restrictLinkJetCLM_le A h))

theorem restrictLinkJetCLM_eq_lowerLinkJet (h : r ≤ s) (u : LinkSobolev A s) :
    restrictLinkJetCLM A h u.val = lowerLinkJet A h u := by
  ext1 t
  rfl

/-- Restriction sends the smooth geometric jets to the corresponding lower-order jets. -/
theorem restrictLinkJetCLM_mem_smoothLinkJets (h : r ≤ s) {v : LinkJetL2 A s}
    (hv : v ∈ smoothLinkJets A s) : restrictLinkJetCLM A h v ∈ smoothLinkJets A r := by
  obtain ⟨u, hu⟩ := hv
  refine ⟨u, fun t => ?_⟩
  exact hu (lowerLinkJetIndex A h t)

/-- Restriction also preserves the Sobolev completion. -/
theorem restrictLinkJetCLM_mem_linkSobolevSubspace (h : r ≤ s) {v : LinkJetL2 A s}
    (hv : v ∈ linkSobolevSubspace A s) : restrictLinkJetCLM A h v ∈ linkSobolevSubspace A r := by
  let L := restrictLinkJetCLM A h
  let S := linkSobolevSubspace A r
  have hspan : Submodule.span ℝ (smoothLinkJets A s) ≤ S.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    intro x hx
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span
      (restrictLinkJetCLM_mem_smoothLinkJets A h hx))
  have hclosed : IsClosed (S.comap L.toLinearMap : Set (LinkJetL2 A s)) :=
    isClosed_closure.preimage L.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) hv

/-- The continuous inclusion into a lower angular Sobolev order. -/
def lowerLinkSobolevCLM (h : r ≤ s) : LinkSobolev A s →L[ℝ] LinkSobolev A r :=
  ((restrictLinkJetCLM A h).comp (linkSobolevSubspace A s).subtypeL).codRestrict
    (linkSobolevSubspace A r) fun u => restrictLinkJetCLM_mem_linkSobolevSubspace A h u.property

@[simp]
theorem lowerLinkSobolevCLM_val (h : r ≤ s) (u : LinkSobolev A s) :
    (lowerLinkSobolevCLM A h u).val = lowerLinkJet A h u :=
  restrictLinkJetCLM_eq_lowerLinkJet A h u

theorem agrees_at_lower_order_iff (h : r ≤ s) (u : LinkSobolev A s) (v : LinkSobolev A r) :
    agrees_at_lower_order A h u v ↔ lowerLinkSobolevCLM A h u = v := by
  rw [← Subtype.val_inj, lowerLinkSobolevCLM_val]
  rfl

theorem restrictLinkJetCLM_eq_hmLowerJet (P : LinkAtlas 2 hmSphere) (h : r ≤ s)
    (v : LinkJetL2 P s) : restrictLinkJetCLM P h v = hmLowerJet P h v := by
  ext1 t
  rfl

/-- The completed harmonic-map high block is closed in the same ambient Hilbert sum. -/
theorem isClosed_hmHighSobolevSubspace (P : LinkAtlas 2 hmSphere) (s : ℕ) :
    IsClosed (hmHighSobolevSubspace P s : Set (LinkJetL2 P s)) := by
  have h₁ : IsClosed (hmTangentSobolevSubspace P s : Set (LinkJetL2 P s)) :=
    isClosed_closure
  have h₂ : IsClosed (((Submodule.span ℝ (hmLowJets P))ᗮ).comap (hmLowerJet P (Nat.zero_le s)) :
      Set (LinkJetL2 P s)) := by
    have hf : Continuous (hmLowerJet P (Nat.zero_le s)) := by
      rw [show (⇑(hmLowerJet P (Nat.zero_le s)) : LinkJetL2 P s → LinkJetL2 P 0) =
        restrictLinkJetCLM P (Nat.zero_le s) from
          funext fun v => (restrictLinkJetCLM_eq_hmLowerJet P (Nat.zero_le s) v).symm]
      exact (restrictLinkJetCLM P (Nat.zero_le s)).continuous
    exact (Submodule.isClosed_orthogonal _).preimage hf
  exact h₁.inter h₂

end

end Schauder
