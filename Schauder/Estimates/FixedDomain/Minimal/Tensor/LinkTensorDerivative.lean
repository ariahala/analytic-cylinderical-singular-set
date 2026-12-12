import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkCovariantTensor
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestriction

/-! Bounds for the angular derivative maps on completed tensor Sobolev jets. -/

namespace Schauder

open MeasureTheory
open scoped ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private def tensorDerivativeIndex (A : LinkAtlas l Γ) (b s : ℕ) :
    LinkTensorJetIndex A b s ↪ LinkJetIndex A (s + b) where
  toFun t := ⟨⟨b + t.1.val, by have := t.1.isLt; omega⟩, t.2⟩
  inj' := by
    rintro ⟨i, a⟩ ⟨j, c⟩ h
    have hij : i = j := by
      apply Fin.ext
      have he := congrArg (fun t : LinkJetIndex A (s + b) => t.1.val) h
      change b + i.val = b + j.val at he
      omega
    subst j
    exact Sigma.ext rfl (Sigma.mk.inj_iff.mp h).2

private def tensorDerivativeJetCLM (A : LinkAtlas l Γ) (b s : ℕ) :
    LinkJetL2 A (s + b) →L[ℝ] LinkTensorJetL2 A b s := by
  let f := tensorDerivativeIndex A b s
  let L : LinkJetL2 A (s + b) →ₗ[ℝ] LinkTensorJetL2 A b s :=
    { toFun := fun u => WithLp.toLp 2 (fun t => u (f t))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine L.mkContinuous 1 fun u => ?_
  rw [one_mul, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  change (∑ t, ‖u (f t)‖ ^ 2) ≤ ∑ t, ‖u t‖ ^ 2
  rw [← Finset.sum_map Finset.univ f (fun t => ‖u t‖ ^ 2)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

private theorem norm_tensorDerivativeJetCLM_le (A : LinkAtlas l Γ) (b s : ℕ) :
    ‖tensorDerivativeJetCLM A b s‖ ≤ 1 := by
  unfold tensorDerivativeJetCLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_one _

private theorem tensorDerivativeJetCLM_mem (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (b s : ℕ)
    (v : LinkSobolev A (s + b)) :
    tensorDerivativeJetCLM A b s v.val ∈ linkTensorSobolevSubspace A b s := by
  let L := tensorDerivativeJetCLM A b s
  let C := linkTensorSobolevSubspace A b s
  have hspan : Submodule.span ℝ (smoothLinkJets A (s + b)) ≤ C.comap L.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro w ⟨u, hu⟩
    change L w ∈ C
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    let T := covariantNormalTensor A u b
    refine ⟨T, ?_, ?_⟩
    · intro i a I
      apply (A.contDiffOn_linkChartJet hsphere u i b I a).congr
      intro p hp
      exact linkTensorChartValue_covariantNormalTensor A hsphere u i hp b I
    · intro t
      filter_upwards [hu (tensorDerivativeIndex A b s t)] with p hp
      change w (tensorDerivativeIndex A b s t) p = weightedLinkTensorJet A T t p
      rw [hp]
      let i := t.2.1
      let F (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det) •
        linkFrameJet (A.param i) u.val (b + t.1.val) t.2.2 p
      let G (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det) •
        (∑ I : Fin (b + t.1.val) → Fin l,
          (∏ a : Fin (b + t.1.val), projectedChartCoeff (A.param i) p (I a) (t.2.2 a)) •
            linkTensorChartJet (A.param i) T t.1.val p I)
      change (A.integrationCell i).indicator F p = (A.integrationCell i).indicator G p
      by_cases hcell : p ∈ A.integrationCell i
      · have ho : p ∈ (A.param i).source := hcell.1
        simp only [Set.indicator_of_mem hcell, F, G, linkFrameJet,
          T, linkTensorChartJet_covariantNormalTensor A hsphere u i b t.1.val p ho]
      · simp only [Set.indicator_of_notMem hcell]
  have hclosed : IsClosed (C.comap L.toLinearMap : Set (LinkJetL2 A (s + b))) :=
    isClosed_closure.preimage L.continuous
  exact (Submodule.topologicalClosure_minimal _ hspan hclosed) v.property

/-- Covariant differentiation, with the result in the completed tensor
Sobolev scale. On jet coordinates this discards the first `b` orders. -/
def linkTensorDerivativeCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (b s : ℕ) :
    LinkSobolev A (s + b) →L[ℝ] LinkTensorSobolev A b s :=
  ((tensorDerivativeJetCLM A b s).comp (linkSobolevSubspace A (s + b)).subtypeL).codRestrict
    (linkTensorSobolevSubspace A b s) (tensorDerivativeJetCLM_mem A hsphere b s)

theorem norm_linkTensorDerivativeCLM_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (b s : ℕ) :
    ‖linkTensorDerivativeCLM A hsphere b s‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  change ‖tensorDerivativeJetCLM A b s u.val‖ ≤ 1 * ‖u.val‖
  exact (tensorDerivativeJetCLM A b s).le_of_opNorm_le (norm_tensorDerivativeJetCLM_le A b s) _

@[simp]
theorem linkTensorValueComponent_linkTensorDerivativeCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (b s : ℕ) (u : LinkSobolev A (s + b))
    (i : Fin A.count) (a : Fin b → Fin d) :
    linkTensorValueComponent A (linkTensorDerivativeCLM A hsphere b s u) i a =
      linkJetComponent A u b (by omega) i a :=
  rfl

end

end Schauder
