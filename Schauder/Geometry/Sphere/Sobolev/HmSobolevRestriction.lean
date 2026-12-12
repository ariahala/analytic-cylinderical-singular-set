import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

/-! Continuous lower-order inclusions for the tangent and high sphere jets. -/

namespace Schauder

open MeasureTheory

noncomputable section

variable (P : LinkAtlas 2 hmSphere) {r s : ℕ}

theorem restrictLinkJetCLM_mem_hmTangentSobolevSubspace (h : r ≤ s)
    {v : LinkJetL2 P s} (hv : v ∈ hmTangentSobolevSubspace P s) :
    restrictLinkJetCLM P h v ∈ hmTangentSobolevSubspace P r := by
  let L := restrictLinkJetCLM P h
  let T (m : ℕ) : Set (LinkJetL2 P m) :=
    {v | ∃ u : hmSphere → Vec 3,
      (∀ θ : hmSphere, @inner ℝ (Vec 3) _ (u θ) θ.val = 0) ∧
      (∀ (i : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) ∧
      ∀ t : LinkJetIndex P m, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet P u t p}
  let S := hmTangentSobolevSubspace P r
  have hspan : Submodule.span ℝ (T s) ≤ S.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro z ⟨u, htan, hsmooth, hz⟩
    change L z ∈ (Submodule.span ℝ (T r)).topologicalClosure
    apply Submodule.le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨u, htan, hsmooth, fun t => ?_⟩
    let t' : LinkJetIndex P s :=
      ⟨⟨t.1.val, Nat.lt_succ_of_le ((Nat.le_of_lt_succ t.1.isLt).trans h)⟩, t.2⟩
    rw [show L z t = z t' from restrictLinkJetCLM_apply P h z t]
    exact hz t'
  have hclosed : IsClosed (S.comap L.toLinearMap : Set (LinkJetL2 P s)) :=
    isClosed_closure.preimage L.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) hv

theorem hmLowerJet_lowerHmLowerJet {t : ℕ} (hrs : r ≤ s) (hst : s ≤ t)
    (u : LinkJetL2 P t) :
    hmLowerJet P hrs (hmLowerJet P hst u) = hmLowerJet P (hrs.trans hst) u := by
  ext1 j
  rfl

theorem restrictLinkJetCLM_mem_hmHighSobolevSubspace (h : r ≤ s)
    {v : LinkJetL2 P s} (hv : v ∈ hmHighSobolevSubspace P s) :
    restrictLinkJetCLM P h v ∈ hmHighSobolevSubspace P r := by
  change v ∈ hmTangentSobolevSubspace P s ∧
    hmLowerJet P (Nat.zero_le s) v ∈ (Submodule.span ℝ (hmLowJets P))ᗮ at hv
  change restrictLinkJetCLM P h v ∈ hmTangentSobolevSubspace P r ∧
    hmLowerJet P (Nat.zero_le r) (restrictLinkJetCLM P h v) ∈
      (Submodule.span ℝ (hmLowJets P))ᗮ
  refine ⟨restrictLinkJetCLM_mem_hmTangentSobolevSubspace P h hv.1, ?_⟩
  rw [restrictLinkJetCLM_eq_hmLowerJet, hmLowerJet_lowerHmLowerJet]
  exact hv.2

/-- Forget covariant derivatives above the specified tangent Sobolev order. -/
def lowerHmTangentSobolevCLM (h : r ≤ s) :
    ↥(hmTangentSobolevSubspace P s) →L[ℝ] ↥(hmTangentSobolevSubspace P r) :=
  ((restrictLinkJetCLM P h).comp (hmTangentSobolevSubspace P s).subtypeL).codRestrict
    (hmTangentSobolevSubspace P r)
    (fun u => restrictLinkJetCLM_mem_hmTangentSobolevSubspace P h u.property)

/-- Forget covariant derivatives while retaining the high angular modes. -/
def lowerHmSobolevCLM (h : r ≤ s) : HmSobolev P s →L[ℝ] HmSobolev P r :=
  ((restrictLinkJetCLM P h).comp (hmHighSobolevSubspace P s).subtypeL).codRestrict
    (hmHighSobolevSubspace P r)
    (fun u => restrictLinkJetCLM_mem_hmHighSobolevSubspace P h u.property)

@[simp]
theorem lowerHmTangentSobolevCLM_val (h : r ≤ s) (u : ↥(hmTangentSobolevSubspace P s)) :
    (lowerHmTangentSobolevCLM P h u).val = hmLowerJet P h u.val :=
  restrictLinkJetCLM_eq_hmLowerJet P h u.val

@[simp]
theorem lowerHmSobolevCLM_val (h : r ≤ s) (u : HmSobolev P s) :
    (lowerHmSobolevCLM P h u).val = hmLowerJet P h u.val :=
  restrictLinkJetCLM_eq_hmLowerJet P h u.val

theorem norm_lowerHmSobolevCLM_apply_le (h : r ≤ s) (u : HmSobolev P s) :
    ‖lowerHmSobolevCLM P h u‖ ≤ ‖u‖ :=
  norm_restrictLinkJetCLM_apply_le P h u.val

end

end Schauder
