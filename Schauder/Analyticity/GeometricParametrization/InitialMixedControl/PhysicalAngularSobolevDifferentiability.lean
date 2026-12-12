import Schauder.Analysis.Calculus.InjectiveDerivativeLift
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevJet
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeContinuousJet
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-! # Differentiating the physical angular Sobolev jets -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

noncomputable section

/-- Projection of a completed angular Sobolev section onto its order-zero
weighted chart array. -/
def linkSobolevValueJetL (A : LinkAtlas l Γ) (s : ℕ) :
    LinkSobolev A s →L[ℝ] LinkJetL2 A 0 :=
  (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le s))

theorem linkSobolevValueJetL_injective (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    Function.Injective (linkSobolevValueJetL A s) :=
  Subtype.val_injective.comp (lowerLinkSobolevCLM_injective A hsphere _)

theorem RealizesPhysicalAngularJet.lower {s t j : ℕ} (h : t ≤ s)
    {q : Point n → C(Γ,Vec d)} {p : Point n} {T : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : RealizesPhysicalAngularJet A hsphere s j q p T) :
    RealizesPhysicalAngularJet A hsphere t j q p
      ((lowerLinkSobolevCLM A h).compContinuousMultilinearMap T) := by
  intro e
  obtain ⟨u, hu, hrep⟩ := hT e
  exact ⟨u, hu, (congrArg (lowerLinkSobolevCLM A h) hrep).trans
    (lowerLinkSobolevCLM_smoothLinkSobolev A hsphere h u)⟩

variable [CompactSpace Γ]

/-- The value array of an intrinsic Sobolev tensor is exactly the value array
of the corresponding weighted derivative in the continuous angular field. -/
theorem RealizesPhysicalAngularJet.valueJet {s j : ℕ} {q : Point n → C(Γ,Vec d)}
    {p : Point n} (hq : ContDiffAt ℝ ∞ q p) {T : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : RealizesPhysicalAngularJet A hsphere s j q p T) (e : Fin j → Point n) :
    linkSobolevValueJetL A s (T e) =
      p.1^j • linkContinuousJetL A (iteratedFDeriv ℝ j q p e) := by
  obtain ⟨u, hu, hrep⟩ := hT e
  rw [hrep, ← map_smul]
  change (lowerLinkSobolevCLM A _ (smoothLinkSobolev A hsphere s u)).val = _
  rw [lowerLinkSobolevCLM_smoothLinkSobolev]
  apply (linkContinuousJetL_eq_smoothLinkSobolev A hsphere u _ ?_).symm
  intro θ
  let ev : C(Γ, Vec d) →L[ℝ] Vec d := ContinuousMap.evalCLM ℝ θ
  have hEval : iteratedFDeriv ℝ j (fun y => q y θ) p e = (iteratedFDeriv ℝ j q p e) θ := by
    change iteratedFDeriv ℝ j (ev ∘ q) p e = _
    rw [ev.iteratedFDeriv_comp_left hq (by simp)]
    rfl
  rw [hu θ]
  simp only [weightedAngularHeightJet, ContinuousMap.zero_apply, sub_zero,
    ContinuousMap.smul_apply, smul_apply, hEval]

private theorem continuous_curryLeft {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (j : ℕ) :
    Continuous (fun T : E [×(j+1)]→L[ℝ] F => T.curryLeft) :=
  (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) F).continuous

set_option maxHeartbeats 800000 in
/-- Consecutive realized tensors give an actual Fréchet derivative in the
angular Sobolev norm after division by their radial weights. -/
theorem hasFDerivAt_unweightedPhysicalAngularSobolevJet
    {s j : ℕ} {U : Set (Point n)} (hU : IsOpen U) (hr : ∀ p ∈ U, p.1 ≠ 0)
    {q : Point n → C(Γ,Vec d)} (hq : ContDiffOn ℝ ∞ q U)
    {T : Point n → Point n [×j]→L[ℝ] LinkSobolev A s}
    {T' : Point n → Point n [×(j+1)]→L[ℝ] LinkSobolev A s}
    (hT : ∀ p ∈ U, RealizesPhysicalAngularJet A hsphere s j q p (T p))
    (hT' : ∀ p ∈ U, RealizesPhysicalAngularJet A hsphere s (j+1) q p (T' p))
    (hC : ContinuousOn T' U) {p : Point n} (hp : p ∈ U) :
    HasFDerivAt (fun x : Point n => (x.1^j)⁻¹ • T x)
      ((p.1^(j+1))⁻¹ • T' p).curryLeft p := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let : CompleteSpace (LinkJetL2 A 0) := PiLp.completeSpace _ _
  let : CompleteSpace (Point n [×j]→L[ℝ] LinkJetL2 A 0) :=
    ContinuousMultilinearMap.instCompleteSpace
  let : CompleteSpace (Point n [×j]→L[ℝ] LinkSobolev A s) :=
    ContinuousMultilinearMap.instCompleteSpace
  let K := linkSobolevValueJetL A s
  let J := linkContinuousJetL A
  let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Point n) _ _ K
  let P := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Point n) _ _ J
  let V {k : ℕ} (S : Point n → Point n [×k]→L[ℝ] LinkSobolev A s) (x : Point n) := (x.1^k)⁻¹ • S x
  have hproj {k : ℕ} {S : Point n [×k]→L[ℝ] LinkSobolev A s} {x : Point n} (hx : x ∈ U)
      (hS : RealizesPhysicalAngularJet A hsphere s k q x S) (e : Fin k → Point n) :
      K ((x.1^k)⁻¹ • S e) = J (iteratedFDeriv ℝ k q x e) := by
    rw [map_smul, hS.valueJet (hq.contDiffAt (hU.mem_nhds hx)) e, inv_smul_smul₀ (pow_ne_zero _ (hr x hx))]
  have hLV (x : Point n) (hx : x ∈ U) : L (V T x) = P (iteratedFDeriv ℝ j q x) := by
    apply ContinuousMultilinearMap.ext
    exact hproj hx (hT x hx)
  have hinj : Function.Injective L := by
    intro a b he
    apply ContinuousMultilinearMap.ext
    intro e
    apply linkSobolevValueJetL_injective A hsphere s
    exact congrArg (fun f : Point n [×j]→L[ℝ] LinkJetL2 A 0 => f e) he
  change HasFDerivAt (V T) (V T' p).curryLeft p
  refine hasFDerivAt_of_injective_comp L hinj hU (u := V T)
    (D := fun x => (V T' x).curryLeft) ?_ ?_ hp
  · have hc : ContinuousOn (V T') U :=
      ((continuous_fst.pow (j+1)).continuousOn.inv₀
        (fun x hx => pow_ne_zero _ (hr x hx))).smul hC
    have hcur : Continuous (fun T : Point n [×(j+1)]→L[ℝ] LinkSobolev A s => T.curryLeft) :=
      continuous_curryLeft j
    exact hcur.comp_continuousOn hc
  · intro x hx
    have h := P.hasFDerivAt.comp x
      (((hq.contDiffAt (hU.mem_nhds hx)).of_le (show ((j+1 : ℕ) : WithTop ℕ∞) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv (m := j) (Nat.cast_lt.mpr (Nat.lt_succ_self j))).hasFDerivAt
    have he : L.comp (V T' x).curryLeft = P.comp (fderiv ℝ (iteratedFDeriv ℝ j q) x) := by
      rw [fderiv_iteratedFDeriv]
      apply ContinuousLinearMap.ext
      intro v
      apply ContinuousMultilinearMap.ext
      intro e
      exact hproj hx (hT' x hx) (Fin.cons v e)
    rw [he]
    apply h.congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hx] with y hy using hLV y hy

end

end Schauder.Analyticity
