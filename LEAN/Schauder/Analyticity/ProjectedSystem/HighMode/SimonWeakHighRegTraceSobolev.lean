import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTraceDerivative

/-! # Metric contraction on the completed angular Sobolev spaces -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Matrix Topology

noncomputable section

variable {l d b s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private sum_two_slots traceRows from Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegTraceDerivative

private def tensorFrame (x : Vec l → Γ) (T : NormalTensorSection Γ 2)
    (j : ℕ) (a : Fin (2+j) → Fin d) (p : Vec l) : Vec d :=
  ∑ I, (∏ t, projectedChartCoeff x p (I t) (a t)) • linkTensorChartJet x T j p I

private theorem tensorFrame_split (x : Vec l → Γ) (T : NormalTensorSection Γ 2)
    (j : ℕ) (D : Fin j → Fin d) (r : Fin d) (p : Vec l) :
    tensorFrame x T j (linkMetricJetArgs D (fun _ => r)) p =
      ∑ I : Fin j → Fin l, (∏ t, projectedChartCoeff x p (I t) (D t)) •
        ∑ M : Fin 2 → Fin l, (projectedChartCoeff x p (M 0) r * projectedChartCoeff x p (M 1) r) •
          linkTensorChartJet x T j p (linkMetricJetArgs I M) := by
  classical
  let X (I : Fin j → Fin l) := ∏ t, projectedChartCoeff x p (I t) (D t)
  let Y (M : Fin 2 → Fin l) := projectedChartCoeff x p (M 0) r * projectedChartCoeff x p (M 1) r
  let F (IM : (Fin j → Fin l) × (Fin 2 → Fin l)) :=
    (X IM.1 * Y IM.2) • linkTensorChartJet x T j p (linkMetricJetArgs IM.1 IM.2)
  simp_rw [Finset.smul_sum,smul_smul]
  change _ = ∑ I, ∑ M, F (I,M)
  rw [← Fintype.sum_prod_type F]
  apply Fintype.sum_equiv (linkMetricArgsEquiv j (Fin l)).symm
  intro t
  obtain ⟨⟨I,M⟩,rfl⟩ := (linkMetricArgsEquiv j (Fin l)).surjective t
  rw [Equiv.symm_apply_apply]
  change (∏ t, projectedChartCoeff x p (linkMetricJetArgs I M t)
    (linkMetricJetArgs D (fun _ => r) t)) • _ = (X I * Y M) • _
  congr 1
  rw [← Fintype.prod_equiv (linkMetricSlotEquiv j) _ _ (fun _ => rfl),Fintype.prod_sum_type]
  simp only [linkMetricJetArgs_inl,linkMetricJetArgs_inr,Fin.prod_univ_two,X,Y]

private theorem frame_trace (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ 2) (i : Fin A.count)
    (hT : ∀ a I, ContDiffOn ℝ (a : ℕ) (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (j : ℕ) (D : Fin j → Fin d) {p : Vec l} (hp : p ∈ (A.param i).source) :
    linkFrameJet (A.param i) (traceLinkTensor T) j D p =
      ∑ r, tensorFrame (A.param i) T j (linkMetricJetArgs D (fun _ => r)) p := by
  simp_rw [tensorFrame_split]
  rw [Finset.sum_comm]
  unfold linkFrameJet
  apply Finset.sum_congr rfl
  intro I _
  rw [← Finset.smul_sum]
  apply congrArg (_ • ·)
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul,A.sum_projectedChartCoeff_mul hp]
  exact (linkChartJet_traceLinkTensor A hs T i hT j I p hp).trans
    (sum_two_slots (fun M : Fin 2 → Fin l => (linkChartMetric (A.param i) p)⁻¹ (M 0) (M 1) •
      linkTensorChartJet (A.param i) T j p (linkMetricJetArgs I M))).symm

private def traceRowIndex (t : LinkJetIndex A s) (r : Fin d) : LinkTensorJetIndex A 2 s :=
  ⟨t.1,t.2.1,linkMetricJetArgs t.2.2 (fun _ => r)⟩

private def traceJetCLM (s : ℕ) : LinkTensorJetL2 A 2 s →L[ℝ] LinkJetL2 A s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t => ∑ r : Fin d, PiLp.proj 2 _ (traceRowIndex A t r))

private theorem weighted_trace (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ 2)
    (hT : ∀ i a I, ContDiffOn ℝ (a : ℕ) (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (t : LinkJetIndex A s) (p : Vec l) :
    weightedJetComponent A (smoothTraceLinkTensor A T hT) t p =
      ∑ r : Fin d, weightedLinkTensorJet A T (traceRowIndex A t r) p := by
  by_cases hp : p ∈ A.integrationCell t.2.1
  · simp only [weightedJetComponent,weightedLinkTensorJet,traceRowIndex,Set.indicator_of_mem hp]
    rw [← Finset.smul_sum]
    exact congrArg (_ • ·) (frame_trace A hs T t.2.1 (hT t.2.1) _ _ hp.1)
  · simp only [weightedJetComponent,weightedLinkTensorJet,traceRowIndex,Set.indicator_of_notMem hp,Finset.sum_const_zero]

private theorem traceJetCLM_mem (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkTensorSobolev A 2 s) : traceJetCLM A s v.val ∈ linkSobolevSubspace A s := by
  let L := traceJetCLM A s
  let S := linkSobolevSubspace A s
  apply Submodule.topologicalClosure_minimal (t := S.comap L.toLinearMap) _ _
    (isClosed_closure.preimage L.continuous) v.property
  apply Submodule.span_le.mpr
  rintro z ⟨T,hT,hz⟩
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨smoothTraceLinkTensor A T hT,fun t => ?_⟩
  have h (r : Fin d) := hz (traceRowIndex A t r)
  change ∀ᵐ p ∂(volume : Measure (Vec l)), (L z t) p = _
  have he : L z t = ∑ r : Fin d, z (traceRowIndex A t r) := by
    simp [L,traceJetCLM]
  rw [he]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun r : Fin d => z (traceRowIndex A t r)),ae_all_iff.mpr h] with p hsum hp
  rw [hsum]
  exact (Finset.sum_congr rfl fun r _ => hp r).trans (weighted_trace A hs T hT t p).symm

/-- Trace of a completed normal-valued covariant two-tensor. Every scalar
Sobolev row is the finite diagonal contraction of the corresponding tensor row. -/
def traceLinkTensorCLM (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    LinkTensorSobolev A 2 s →L[ℝ] LinkSobolev A s :=
  ((traceJetCLM A s).comp (linkTensorSobolevSubspace A 2 s).subtypeL).codRestrict
    (linkSobolevSubspace A s) (traceJetCLM_mem A hs)

private theorem traceLinkTensorCLM_apply (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkTensorSobolev A 2 s) (t : LinkJetIndex A s) :
    (traceLinkTensorCLM A hs s v).val t = ∑ r : Fin d, v.val (traceRowIndex A t r) := by
  change traceJetCLM A s v.val t = _
  simp [traceJetCLM]

open private linkMetricJetArgs_zero from Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetricCoordinate

/-- The order-zero row of the trace is the sum of the diagonal tensor values. -/
theorem linkJetComponent_traceLinkTensorCLM (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (v : LinkTensorSobolev A 2 s) (i : Fin A.count) :
    linkJetComponent A (traceLinkTensorCLM A hs s v) 0 (Nat.zero_le s) i Fin.elim0 =
      ∑ r : Fin d, linkTensorValueComponent A v i (fun _ => r) := by
  apply (traceLinkTensorCLM_apply A hs v ⟨⟨0,Nat.zero_lt_succ s⟩,i,Fin.elim0⟩).trans
  simp [traceRowIndex,linkMetricJetArgs_zero,linkTensorValueComponent]

end
end Schauder.Analyticity
