import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighRegOneFormula
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! # First-order value injectivity of a completed one-form -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ENNReal ContDiff InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

open private linkFrameJet_zero from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

private def scalarMultiplierCLM (f : Lp ℝ ⊤ (volume : Measure (Vec l))) :
    Lp (Vec d) 2 (volume : Measure (Vec l)) →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
  LinearMap.mkContinuous
    { toFun := (f • ·)
      map_add' := fun x y => Lp.add_smul f x y
      map_smul' := fun r x => (Lp.smul_comm r f x).symm } ‖f‖ (Lp.norm_smul_le f)

private def zeroIndex (i : Fin A.count) (c : Fin d) : LinkTensorJetIndex A 1 1 :=
  ⟨⟨0,by decide⟩,i,fun _ => c⟩

private def oneIndex (i : Fin A.count) (a c : Fin d) : LinkTensorJetIndex A 1 1 :=
  ⟨⟨1,by decide⟩,i,![a,c]⟩

private def tensorOneProj (t : LinkTensorJetIndex A 1 1) :
    LinkTensorJetL2 A 1 1 →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) := PiLp.proj 2 _ t

private def rowCLM (c : Fin d) (t : LinkJetIndex A 1) :
    LinkTensorJetL2 A 1 1 →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
  if h : t.1.val = 0 then tensorOneProj A (zeroIndex A t.2.1 c)
  else
    let a := t.2.2 ⟨0,Nat.pos_of_ne_zero h⟩
    tensorOneProj A (oneIndex A t.2.1 a c) + ∑ b : Fin d,
      (scalarMultiplierCLM (d := d) (tangentFrameEntryMultiplier A t.2.1 a b c)).comp (tensorOneProj A (zeroIndex A t.2.1 b))

private def scalarFrameJetCLM (c : Fin d) : LinkTensorJetL2 A 1 1 →L[ℝ] LinkJetL2 A 1 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi (rowCLM A c))

private theorem weightedCovector_zero (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (i : Fin A.count) (c : Fin d) (a : Fin 0 → Fin d) (p : Vec l) :
    weightedLinkTensorJet A T (zeroIndex A i c) p =
      weightedJetComponent A (covectorFrameSection T hT c) (⟨⟨0,by decide⟩,i,a⟩ : LinkJetIndex A 1) p := by
  by_cases hp : p ∈ A.integrationCell i
  · simp only [weightedLinkTensorJet,zeroIndex,weightedJetComponent,indicator_of_mem hp,linkFrameJet_zero]
    exact congrArg (_ • ·) (linkTensorValue_projectedFrame A T hp.1 (fun _ => c)).symm
  · simp only [weightedLinkTensorJet,zeroIndex,weightedJetComponent,indicator_of_notMem hp]

private theorem scale_firstRow (r : ℝ) (V : Vec d) (G : Fin d → ℝ) (F : Fin d → Vec d) :
    r • (V + ∑ b, G b • F b) = r • V + ∑ b, G b • r • F b := by
  rw [smul_add,Finset.smul_sum]
  exact congrArg (r • V + ·) (Finset.sum_congr rfl fun b _ => smul_comm r (G b) (F b))

private theorem weightedCovector_one (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (T : NormalTensorSection Γ 1)
    (hT : ∀ i (m : ℕ) I, ContDiffOn ℝ m (fun p => linkTensorChartValue (A.param i) T p I) (A.param i).source)
    (i : Fin A.count) (c : Fin d) (a : Fin 1 → Fin d) (p : Vec l) :
    weightedJetComponent A (covectorFrameSection T hT c) (⟨⟨1,by decide⟩,i,a⟩ : LinkJetIndex A 1) p =
      weightedLinkTensorJet A T (oneIndex A i (a 0) c) p + ∑ b : Fin d,
        (A.integrationCell i).indicator (tangentFrameEntryDerivative A i (a 0) b c) p •
          weightedLinkTensorJet A T (zeroIndex A i b) p := by
  by_cases hp : p ∈ A.integrationCell i
  · have he : a = fun _ => a 0 := funext fun j => congrArg a (Fin.eq_zero j)
    simp_rw [weightedCovector_zero A T hT i _ Fin.elim0 p]
    simp only [weightedJetComponent,weightedLinkTensorJet,oneIndex,indicator_of_mem hp,linkFrameJet_zero]
    have h := firstFrameJet_covectorFrameSection A hs T hT i hp.1 (a 0) c
    rw [← he] at h
    let w := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
    exact (congrArg (w • ·) h).trans (scale_firstRow w _
      (fun b => tangentFrameEntryDerivative A i (a 0) b c p)
      (fun b => ((covectorFrameSection T hT b).val (A.param i p)).val))
  · simp only [weightedJetComponent,weightedLinkTensorJet,oneIndex,zeroIndex,indicator_of_notMem hp,
      smul_zero,Finset.sum_const_zero,add_zero]

private theorem scalarFrameJetCLM_mem (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (c : Fin d)
    (z : LinkTensorSobolev A 1 1) : scalarFrameJetCLM A c z.val ∈ linkSobolevSubspace A 1 := by
  let L := scalarFrameJetCLM A c
  let S := linkSobolevSubspace A 1
  apply Submodule.topologicalClosure_minimal (t := S.comap L.toLinearMap) _ _
    (isClosed_closure.preimage L.continuous) z.property
  apply Submodule.span_le.mpr
  rintro u ⟨T,hT,hu⟩
  apply Submodule.le_topologicalClosure _
  apply Submodule.subset_span
  refine ⟨covectorFrameSection T hT c,?_⟩
  rintro ⟨j,i,a⟩
  fin_cases j
  · change ∀ᵐ p ∂(volume : Measure (Vec l)), (u (zeroIndex A i c)) p = _
    filter_upwards [hu (zeroIndex A i c)] with p hp
    exact hp.trans (weightedCovector_zero A T hT i c a p)
  · let f (b : Fin d) := tangentFrameEntryMultiplier A i (a 0) b c
    let v (b : Fin d) := u (zeroIndex A i b)
    let w := u (oneIndex A i (a 0) c)
    have he : L u ⟨⟨1,by decide⟩,i,a⟩ = w + ∑ b, (f b • v b : Lp (Vec d) 2 (volume : Measure (Vec l))) := by
      simp [L,scalarFrameJetCLM,rowCLM,tensorOneProj,scalarMultiplierCLM,w,v,f]
    change ∀ᵐ p ∂(volume : Measure (Vec l)), (L u ⟨⟨1,by decide⟩,i,a⟩) p = _
    rw [he]
    filter_upwards [Lp.coeFn_add w (∑ b, (f b • v b : Lp (Vec d) 2 (volume : Measure (Vec l)))),
      Lp.coeFn_fun_finsetSum Finset.univ (fun b => (f b • v b : Lp (Vec d) 2 (volume : Measure (Vec l)))),
      ae_all_iff.mpr (fun b : Fin d => Lp.coeFn_lpSMul (r := 2) (f b) (v b)),
      ae_all_iff.mpr (fun b : Fin d => (memLp_tangentFrameEntryDerivative A i (a 0) b c).coeFn_toLp),
      hu (oneIndex A i (a 0) c),ae_all_iff.mpr (fun b : Fin d => hu (zeroIndex A i b))]
      with p hadd hsum hmul hcoeff hw hv
    rw [weightedCovector_one A hs T hT i c a p]
    refine hadd.trans ?_
    change w p + _ = _
    rw [hsum,show w p = _ from hw]
    congr 1
    apply Finset.sum_congr rfl
    intro b _
    rw [hmul b]
    change f b p • v b p = _
    rw [show f b p = _ from hcoeff b, show v b p = _ from hv b]

/-- Value rows determine every first covariant row of an angular Sobolev one-form. -/
theorem covector_firstRows_eq_zero_of_value_eq_zero (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (z : LinkTensorSobolev A 1 1) (h : ∀ i c, ∀ᵐ p ∂(volume : Measure (Vec l)),
      p ∈ A.integrationCell i → linkTensorValueComponent A z i (fun _ => c) p = 0)
    (i : Fin A.count) (a : Fin 2 → Fin d) :
    z.val ⟨⟨1,by decide⟩,i,a⟩ = 0 := by
  let u (c : Fin d) : LinkSobolev A 1 := ⟨scalarFrameJetCLM A c z.val,scalarFrameJetCLM_mem A hs c z⟩
  have hval (i : Fin A.count) (c : Fin d) : z.val (zeroIndex A i c) = 0 := by
    apply Lp.ext
    filter_upwards [h i c,ae_eq_zero_off_integrationCell_linkSobolev A (u c) ⟨⟨0,by decide⟩,i,Fin.elim0⟩,
      Lp.coeFn_zero (E := Vec d) (p := 2) (μ := (volume : Measure (Vec l)))] with p hc ho hz
    rw [hz]
    change _ = (0 : Vec d)
    by_cases hp : p ∈ A.integrationCell i
    · exact hc hp
    · exact ho hp
  have hsec (c : Fin d) : u c = 0 := by
    apply lowerLinkSobolevCLM_injective A hs (Nat.zero_le 1)
    rw [map_zero]
    apply Subtype.ext
    apply PiLp.ext
    rintro ⟨j,i,v⟩
    fin_cases j
    exact hval i c
  have hrow := congrArg (fun v : LinkSobolev A 1 => v.val (⟨⟨1,by decide⟩,i,fun _ => a 0⟩ : LinkJetIndex A 1)) (hsec (a 1))
  change rowCLM A (a 1) ⟨⟨1,by decide⟩,i,fun _ => a 0⟩ z.val = 0 at hrow
  have he : ![a 0,a 1] = a := by funext j; fin_cases j <;> rfl
  simpa [rowCLM,tensorOneProj,oneIndex,hval,he] using hrow

end
end Schauder.Analyticity
