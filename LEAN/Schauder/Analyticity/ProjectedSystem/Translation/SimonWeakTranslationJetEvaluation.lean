import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationCore

/-! # Evaluation of the physical weak chart jet on the full angular Sobolev space -/

namespace Schauder.Analyticity

open Metric Module Set
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option synthInstance.maxSize 1024
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000

private abbrev AngularInputs (A : LinkAtlas l Γ) (n s : ℕ) :=
  LinkSobolev A (s+3) × (Fin (n+1) → LinkSobolev A (s+3))

/-- On a closed chart core the covariant chart input, after restoring its
tangential slot, evaluates to the value, base derivatives, and ordinary angular
derivative of the normal section. The two evaluation maps are determined on
the dense smooth angular core. -/
theorem AnnularChartCover.weakTranslationJetL_eq_physical_slots (D : AnnularChartCover A)
    (hs : ∀ θ : Γ, ‖θ.val‖=1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    (i : Fin D.count) {x : Vec l} (hx : x ∈ closedBall (D.center i) (D.radius i))
    (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d)
    (V : LinkSobolev A (s+3) →L[ℝ] Vec d)
    (J : LinkSobolev A (s+3) →L[ℝ] (Vec l →L[ℝ] Vec d))
    (hV : ∀ u, V (smoothLinkSobolev A hs (s+3) u) = (u.val (A.param (D.index i) x)).val)
    (hJ : ∀ u, J (smoothLinkSobolev A hs (s+3) u) =
      fderiv ℝ (fun y => (u.val (A.param (D.index i) y)).val) x)
    (q : LinkSobolev A (s+3)) (w : Fin (n+1) → LinkSobolev A (s+3)) :
    simonTranslationChartShear A (D.index i) x (D.weakTranslationJetL hs e hm ξ i x
      (lowerSimonFluxSobolevInputCLM A k n s
        (g,q,fun j => lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega) (w j)))) =
      (g.1,g.2.1,g.2.2,V q,
        ∑ j, (simonBaseCoordinate n j).smulRight (V (w j) + (coordDir n j).1 • V q), J q) := by
  let θ := A.param (D.index i) x
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A (D.index i) x
  let L := lowerLinkSobolevCLM A (show s+2 ≤ s+3 by omega)
  let W := D.weakTranslationJetL hs e hm ξ i x
  let F (z : AngularInputs A n s) := T (W (lowerSimonFluxSobolevInputCLM A k n s
    (g,z.1,fun j => L (z.2 j))))
  let base (z : AngularInputs A n s) :=
    ∑ j, (simonBaseCoordinate n j).smulRight (V (z.2 j) + (coordDir n j).1 • V z.1)
  let G (z : AngularInputs A n s) : SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l :=
    (g.1,g.2.1,g.2.2,V z.1,base z,J z.1)
  have hcF : Continuous F := by dsimp only [F]; fun_prop
  have hcB : Continuous base := by
    apply continuous_finsetSum
    intro j _
    let B := ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j)
    change Continuous (fun z : AngularInputs A n s => B (V (z.2 j) + (coordDir n j).1 • V z.1))
    fun_prop
  have hcG : Continuous G := by dsimp only [G]; fun_prop
  have hd := (denseRange_smoothLinkSobolev A hs (s+3)).prodMap
    (DenseRange.piMap fun _ : Fin (n+1) => denseRange_smoothLinkSobolev A hs (s+3))
  change F (q,w) = G (q,w)
  refine hd.induction_on (q,w) (p := fun z => F z = G z) (isClosed_eq hcF hcG) ?_
  rintro ⟨u,v⟩
  let Q (y : Vec l) := (u.val (A.param (D.index i) y)).val
  let pr (y : Vec l) := (sphericalNormalFiber Γ (A.param (D.index i) y)).starProjection
  have hx' := closedBall_subset_simonAngularSource D i hx
  have hN : (fderiv ℝ pr x).flip (Q x) + (pr x).comp (fderiv ℝ Q x) = fderiv ℝ Q x := by
    have hp := (A.contDiffAt_sphericalNormalProjection hs hx' 1).differentiableAt (by decide)
    have hq := ((u.property (D.index i) 1).contDiffAt ((A.param (D.index i)).open_source.mem_nhds hx')).differentiableAt (by decide)
    ext y : 1
    exact (fderiv_fixed_projection hp hq
      (fun a => Submodule.starProjection_eq_self_iff.mpr (u.val (A.param (D.index i) a)).property) y).symm
  change T (W (g,lowerLinkSobolevCLM A _ (smoothLinkSobolev A hs (s+3) u),
    fun j => lowerLinkSobolevCLM A _ (L (smoothLinkSobolev A hs (s+3) (v j))))) =
    (g.1,g.2.1,g.2.2,V (smoothLinkSobolev A hs (s+3) u),
      ∑ j, (simonBaseCoordinate n j).smulRight
        (V (smoothLinkSobolev A hs (s+3) (v j)) + (coordDir n j).1 • V (smoothLinkSobolev A hs (s+3) u)),
      J (smoothLinkSobolev A hs (s+3) u))
  simp only [L,lowerLinkSobolevCLM_smoothLinkSobolev,W,D.weakTranslationJetL_smooth hs e hm ξ hξ i hx,hV,hJ]
  exact congrArg (fun z => (g.1,g.2.1,g.2.2,Q x,
    ∑ j, (simonBaseCoordinate n j).smulRight (((v j).val θ).val + (coordDir n j).1 • Q x),z)) hN

end
end Schauder.Analyticity
