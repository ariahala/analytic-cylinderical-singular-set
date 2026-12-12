import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaCovectorSlots
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCovariantHeightPartials
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaTaylor
import Schauder.Analyticity.Foundations.SharedAnalysis.ChartBesselPointwiseEvaluation

/-! # The Sobolev covector on the canonical height paths -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

set_option quotPrecheck false in
local notation "ℐ" => SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The independent covariant area jets of a solved physical slice. -/
def realizedCovariantAreaFirstJet (i : Fin A.count) (p : Point n) (x : Vec l) : ℐ :=
  let Q := fun y => P.dividedHeight p (A.param i y)
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  ((P.gauge p).2, fderiv ℝ (fun y => (P.gauge y).1) p, p.1 • fderiv ℝ (fun y => (P.gauge y).2) p,
    Q x, fderiv ℝ (fun y => P.height y (A.param i x)) p, N.comp (fderiv ℝ Q x))

private theorem realizedCovariantAreaFirstJet_angular_reconstruct
    (i : Fin A.count) (p : SimonAnnularCenter n τ) (x : Vec l) (hx : x ∈ (A.param i).source) :
    let Q := fun y => P.dividedHeight p.val (A.param i y)
    let pr := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
    (fderiv ℝ pr x).flip (Q x) + (pr x).comp (fderiv ℝ Q x) = fderiv ℝ Q x := by
  intro Q pr
  have hp : DifferentiableAt ℝ pr x :=
    (A.contDiffAt_sphericalNormalProjection hsphere hx 1).differentiableAt (by decide)
  have hO := isOpen_iUnion_physicalAnnularBaseBall (fun c : SimonAnnularCenter n τ => c.val)
  have hz : (p.val,x) ∈ (⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val) ×ˢ (A.param i).source :=
    ⟨simonBase_subset_iUnion_physicalAnnularBaseBall τ p.property,hx⟩
  have hQ : DifferentiableAt ℝ Q x :=
    ((P.dividedHeight_chart_smooth i).contDiffAt ((hO.prod (A.param i).open_source).mem_nhds hz)).differentiableAt
      (by simp) |>.comp x (f := fun y => (p.val,y)) ((differentiableAt_const p.val).prodMk differentiableAt_id)
  have hfix (y : Vec l) : pr y (Q y) = Q y :=
    Submodule.starProjection_eq_self_iff.mpr ((P.dividedHeight_normalized p).1 _)
  apply ContinuousLinearMap.ext
  intro ξ
  exact (fderiv_fixed_projection hp hQ hfix ξ).symm

/-- The canonical value test is an affine ray in the divided-height and
covariant angular slots of the same realized area jet. -/
theorem normalHeightJetDensityPath_zero_eq_slotRay (hk : k = l + 1) (i : Fin A.count)
    (u : SmoothNormalSection A) (p : SimonAnnularCenter n τ) (x : Vec l) (hx : x ∈ (A.param i).source)
    (t : ℝ) :
    let η := fun y => (u.val (A.param i y)).val
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let w : ℐ := simonAreaDividedHeightSlot (η x) + simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))
    P.normalHeightJetDensityPath hk i u 0 p.val x t =
      simonCovariantAreaFirstJetDensity A v hk i x (P.realizedCovariantAreaFirstJet i p.val x + t • w) := by
  intro η N w
  rw [P.normalHeightJetDensityPath_zero_eq_covariant hk i u p x hx t]
  let Q := fun y => P.dividedHeight p.val (A.param i y)
  let β := (P.gauge p.val).2
  let a := fderiv ℝ (fun y => (P.gauge y).1) p.val
  let T := p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val
  let h := fderiv ℝ (fun y => P.height y (A.param i x)) p.val
  let S := N.comp (fderiv ℝ Q x)
  let W := N.comp (fderiv ℝ η x)
  change simonCovariantAreaFirstJetDensity A v hk i x (β,a,T,Q x+t • η x,h,S+t • W) =
    simonCovariantAreaFirstJetDensity A v hk i x
      (((β,a,T,Q x,h,S) : ℐ) + t • ((0,0,0,η x,0,0) + (0,0,0,0,0,W)))
  have hz : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, zero_apply, smul_zero]
  simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, zero_add, add_zero, hz]

set_option maxHeartbeats 800000 in
/-- Every canonical base flux test is an affine ray in just the base
height-gradient slot of the same realized area jet. -/
theorem normalHeightJetDensityPath_succ_eq_slotRay (hk : k = l + 1) (i : Fin A.count)
    (u : SmoothNormalSection A) (p : SimonAnnularCenter n τ) (x : Vec l) (hx : x ∈ (A.param i).source)
    (j : Fin (n+1)) (t : ℝ) :
    let η := (u.val (A.param i x)).val
    let w : ℐ := simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight η)
    P.normalHeightJetDensityPath hk i u j.succ p.val x t =
      simonCovariantAreaFirstJetDensity A v hk i x (P.realizedCovariantAreaFirstJet i p.val x + t • w) := by
  intro η w
  rw [P.normalHeightJetDensityPath_succ_eq hk i u p.val x p.property.1.1.ne' j t]
  let Q := fun y => P.dividedHeight p.val (A.param i y)
  let β := (P.gauge p.val).2
  let a := fderiv ℝ (fun y => (P.gauge y).1) p.val
  let T := p.val.1 • fderiv ℝ (fun y => (P.gauge y).2) p.val
  let h := fderiv ℝ (fun y => P.height y (A.param i x)) p.val
  let pr := fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection
  let S := (pr x).comp (fderiv ℝ Q x)
  let W := (simonBaseCoordinate n j).smulRight η
  change simonSliceEuclideanJetDensity A v hk i x β a T (Q x) (h+t • W) (fderiv ℝ Q x) / _ =
    simonCovariantAreaFirstJetDensity A v hk i x (((β,a,T,Q x,h,S) : ℐ) + t • (0,0,0,0,W,0))
  have hz : t • (0 : Point n →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, zero_apply, smul_zero]
  have hw : t • (0 : Vec l →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply, zero_apply, smul_zero]
  have hRaw := P.realizedCovariantAreaFirstJet_angular_reconstruct i p x hx
  change (fderiv ℝ pr x).flip (Q x) + S = fderiv ℝ Q x at hRaw
  simp only [Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, hz, hw,
    simonCovariantAreaFirstJetDensity, simonCovariantHeightJetDensity]
  rw [hRaw]

private theorem hasDerivAt_density_slotRay {J : Type*}
    [NormedAddCommGroup J] [NormedSpace ℝ J] {e : J → ℝ} {z : J} {Q : J →L[ℝ] ℝ}
    (hQ : HasFDerivAt e Q z) (w : J) : HasDerivAt (fun t : ℝ => e (z+t • w)) (Q w) 0 := by
  have hw : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa only [one_smul,id_eq] using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  exact hQ.comp_hasDerivAt_of_eq 0 hw (by simp)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1800000 in
/-- Pointwise evaluation of the Sobolev covector's height slots gives both
canonical height variations at the realized jet. The value/angular test
is the sum of two slots and each flux test varies one base slot. -/
theorem hasDerivAt_normalHeightJetDensityPath_sobolevSlots
    {s : ℝ} (hs : finrank ℝ (Vec l) < 2 * s) (h₀ : 0 ≤ s)
    (F : ℐ → H^{s}(Vec l)) (hk : k = l + 1) (i : Fin A.count) (u : SmoothNormalSection A)
    (p : SimonAnnularCenter n τ) (x : Vec l) (hx : x ∈ (A.param i).source)
    (hd : DifferentiableAt ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
      (P.realizedCovariantAreaFirstJet i p.val x))
    (hEval : ∀ w : ℐ,
      (chartBesselPointEvalL hs h₀ x (fderiv ℝ F (P.realizedCovariantAreaFirstJet i p.val x) w)).re =
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
          (P.realizedCovariantAreaFirstJet i p.val x) w) :
    let η := fun y => (u.val (A.param i y)).val
    let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
    let Q := fderiv ℝ F (P.realizedCovariantAreaFirstJet i p.val x)
    let e := chartBesselPointEvalL hs h₀ x
    HasDerivAt (P.normalHeightJetDensityPath hk i u 0 p.val x)
      ((e (simonAreaCovectorSlotL (X := ℐ) simonAreaDividedHeightSlot Q (η x))).re +
        (e (simonAreaCovectorSlotL (X := ℐ) simonAreaAngularGradientSlot Q (N.comp (fderiv ℝ η x)))).re) 0 ∧
    ∀ j : Fin (n+1), HasDerivAt (P.normalHeightJetDensityPath hk i u j.succ p.val x)
      (e (simonAreaCovectorSlotL (X := ℐ) simonAreaBaseHeightGradientSlot Q
        ((simonBaseCoordinate n j).smulRight (η x)))).re 0 := by
  intro η N Q e
  let L : H^{s}(Vec l) →L[ℝ] ℝ := Complex.reCLM.comp (e.restrictScalars ℝ)
  let jet := P.realizedCovariantAreaFirstJet i p.val x
  let f : ℐ → ℝ := simonCovariantAreaFirstJetDensity A v hk i x
  have heq : L.comp Q = fderiv ℝ f jet := ContinuousLinearMap.ext hEval
  have hF : HasFDerivAt f (L.comp Q) jet := by
    rw [heq]
    exact hd.hasFDerivAt
  refine ⟨?_,fun j => ?_⟩
  · let w : ℐ := simonAreaDividedHeightSlot (η x) + simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))
    have h := (hasDerivAt_density_slotRay hF w).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (P.normalHeightJetDensityPath_zero_eq_slotRay hk i u p x hx))
    have hSum := (L.comp Q).map_add (simonAreaDividedHeightSlot (η x))
      (simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x)))
    change HasDerivAt _ ((L.comp Q) (simonAreaDividedHeightSlot (η x)) +
      (L.comp Q) (simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x)))) 0
    rw [← hSum]
    exact h
  · let w : ℐ := simonAreaBaseHeightGradientSlot ((simonBaseCoordinate n j).smulRight (η x))
    exact (hasDerivAt_density_slotRay hF w).congr_of_eventuallyEq
      (Filter.Eventually.of_forall (P.normalHeightJetDensityPath_succ_eq_slotRay hk i u p x hx j))

end SimonPhysicalSlice

end

end Schauder.Analyticity
