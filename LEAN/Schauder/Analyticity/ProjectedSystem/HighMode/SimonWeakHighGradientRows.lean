import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighGradientDerivative
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative

/-! # Covariant differentiation of a completed link one-form -/

namespace Schauder.Analyticity
open Filter MeasureTheory Set
open scoped ContDiff Topology
noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private def SameRowsOn (O : Set (Vec l)) {r t : ℕ}
    (f : Vec l → (Fin r → Fin l) → Vec d) (g : Vec l → (Fin t → Fin l) → Vec d) : Prop :=
  ∃ h : r = t, ∀ p ∈ O, ∀ I, f p I = g p (I ∘ Fin.cast h.symm)

private def nextRow (x : Vec l → Γ) {r : ℕ} (f : Vec l → (Fin r → Fin l) → Vec d)
    (p : Vec l) (I : Fin (r+1) → Fin l) :=
  let J (a : Fin r) := I a.succ
  (sphericalNormalFiber Γ (x p)).starProjection (chartPartial (I 0) (fun q => f q J) p) -
    ∑ a, ∑ c, linkChristoffel x p (I 0) (J a) c • f p (Function.update J a c)

private theorem SameRowsOn.next {O : Set (Vec l)} (hO : IsOpen O) (x : Vec l → Γ)
    {r t : ℕ} {f : Vec l → (Fin r → Fin l) → Vec d} {g : Vec l → (Fin t → Fin l) → Vec d}
    (h : SameRowsOn O f g) : SameRowsOn O (nextRow x f) (nextRow x g) := by
  obtain ⟨e,h⟩ := h
  subst t
  refine ⟨rfl,?_⟩
  intro p hp I
  let J (j : Fin r) := I j.succ
  have he : (fun q => f q J) =ᶠ[𝓝 p] fun q => g q J := by
    filter_upwards [hO.mem_nhds hp] with q hq using h q hq J
  change (sphericalNormalFiber Γ (x p)).starProjection (chartPartial (I 0) (fun q => f q J) p) - _ =
    (sphericalNormalFiber Γ (x p)).starProjection (chartPartial (I 0) (fun q => g q J) p) - _
  rw [chartPartial_congr_eventuallyEq he]
  congr 1
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
    congrArg (_ • ·) (h p hp (Function.update J a c))

private theorem derivative_sameRows (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (i : Fin A.count) (j : ℕ) :
    SameRowsOn (A.param i).source (linkTensorChartJet (A.param i) (covectorDerivative T hT) j)
      (linkTensorChartJet (A.param i) T (j+1)) := by
  induction j with
  | zero => exact ⟨rfl,fun _ hp I => covectorDerivative_chartValue hs T hT hp I⟩
  | succ j ih => exact ih.next (A.param i).open_source (A.param i)

private theorem SameRowsOn.frame {r t : ℕ} {O : Set (Vec l)}
    {f : Vec l → (Fin r → Fin l) → Vec d} {g : Vec l → (Fin t → Fin l) → Vec d}
    (h : SameRowsOn O f g) (x : Vec l → Γ) {p : Vec l} (hp : p ∈ O)
    (he : r = t) (a : Fin r → Fin d) :
    (∑ I, (∏ j, projectedChartCoeff x p (I j) (a j)) • f p I) =
      ∑ I, (∏ j, projectedChartCoeff x p (I j) (a (Fin.cast he.symm j))) • g p I := by
  subst t
  exact Finset.sum_congr rfl fun I _ => congrArg (_ • ·) (h.choose_spec p hp I)

private def covectorDerivativeIndex (t : LinkTensorJetIndex A 2 s) : LinkTensorJetIndex A 1 (s+1) :=
  ⟨⟨t.1.val+1, by have := t.1.isLt; omega⟩,t.2.1,t.2.2 ∘ Fin.cast (by change 1 + (t.1.val+1) = 2 + t.1.val; omega)⟩

private def covectorDerivativeJetCLM (A : LinkAtlas l Γ) (s : ℕ) :
    LinkTensorJetL2 A 1 (s+1) →L[ℝ] LinkTensorJetL2 A 2 s :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t => PiLp.proj 2 _ (covectorDerivativeIndex t))

private theorem weighted_covectorDerivative (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (t : LinkTensorJetIndex A 2 s) (p : Vec l) :
    weightedLinkTensorJet A (covectorDerivative T hT) t p =
      weightedLinkTensorJet A T (covectorDerivativeIndex t) p := by
  by_cases hp : p ∈ A.integrationCell t.2.1
  · simp only [weightedLinkTensorJet,covectorDerivativeIndex,indicator_of_mem hp]
    exact congrArg (_ • ·) ((derivative_sameRows hs T hT t.2.1 t.1.val).frame _ hp.1 (by omega) t.2.2)
  · simp only [weightedLinkTensorJet,covectorDerivativeIndex,indicator_of_notMem hp]

private theorem covectorDerivativeJetCLM_mem (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (z : LinkTensorSobolev A 1 (s+1)) :
    covectorDerivativeJetCLM A s z.val ∈ linkTensorSobolevSubspace A 2 s := by
  let L := covectorDerivativeJetCLM A s
  let V := linkTensorSobolevSubspace A 2 s
  apply Submodule.topologicalClosure_minimal (t := V.comap L.toLinearMap) _ _
    (isClosed_closure.preimage L.continuous) z.property
  apply Submodule.span_le.mpr
  rintro u ⟨T,hT,hu⟩
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨covectorDerivative T hT,?_,?_⟩
  · intro i m I
    apply (contDiffOn_linkTensorChartJet A hs T i (hT i) 1 I m).congr
    exact fun _ hp => covectorDerivative_chartValue hs T hT hp I
  · intro t
    change ∀ᵐ p ∂(volume : Measure (Vec l)), (u (covectorDerivativeIndex t)) p = _
    filter_upwards [hu (covectorDerivativeIndex t)] with p hp
    exact hp.trans (weighted_covectorDerivative hs T hT t p).symm

/-- Covariant differentiation of a completed one-form is bounded into the
rank-two tensor space of one lower Sobolev order. -/
def covectorDerivativeCLM (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    LinkTensorSobolev A 1 (s+1) →L[ℝ] LinkTensorSobolev A 2 s :=
  ((covectorDerivativeJetCLM A s).comp (linkTensorSobolevSubspace A 1 (s+1)).subtypeL).codRestrict
    (linkTensorSobolevSubspace A 2 s) (covectorDerivativeJetCLM_mem hs)

/-- Its value is the first covariant row already stored in the one-form jet. -/
theorem linkTensorValueComponent_covectorDerivativeCLM (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (z : LinkTensorSobolev A 1 (s+1)) (i : Fin A.count)
    (a : Fin 2 → Fin d) :
    linkTensorValueComponent A (covectorDerivativeCLM A hs s z) i a = z.val ⟨⟨1,by omega⟩,i,a⟩ := rfl

end
end Schauder.Analyticity
