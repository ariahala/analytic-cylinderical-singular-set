import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightBalance
import Schauder.Geometry.Link.Jets.LinkProjectedDerivative

/-! # Angular normal derivatives in the physical height balance -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The ambient tester in Euclidean source coordinates. Its dependence on
the source is exclusively through the angular coordinate. -/
noncomputable def chartNormalHeightTest (u : SmoothNormalSection A) (hk : k = l+1) (i : Fin A.count)
    (z : Vec (k+n)) : Vec d := (u.val (A.param i (simonEuclideanChartCoords n hk z).2)).val

omit [CompactSpace Γ] in
/-- The angular derivative of a spherical normal section splits into its
normal connection derivative and the value term from the moving normal fiber. -/
theorem fderiv_chartNormalHeightTest (u : SmoothNormalSection A) (hk : k = l+1) (i : Fin A.count)
    {z : Vec (k+n)} (hz : (simonEuclideanChartCoords n hk z).2 ∈ (A.param i).source)
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) :
    let T := simonEuclideanChartCoords n hk
    let π := (ContinuousLinearMap.snd ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
    let U := fun x => (u.val (A.param i x)).val
    let N := fun x => (sphericalNormalFiber Γ (A.param i x)).starProjection
    let x := (T z).2
    fderiv ℝ (chartNormalHeightTest u hk i) z =
      (((fderiv ℝ N x).flip (U x)) + (N x).comp (fderiv ℝ U x)).comp π := by
  intro T π U N x
  have hN : DifferentiableAt ℝ N x := (A.contDiffAt_sphericalNormalProjection hunit hz 1).differentiableAt (by decide)
  have hu : DifferentiableAt ℝ U x :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hz)).differentiableAt (by decide)
  have hD : fderiv ℝ U x = (fderiv ℝ N x).flip (U x) + (N x).comp (fderiv ℝ U x) := by
    ext ξ : 1
    exact fderiv_fixed_projection hN hu (fun y =>
      (sphericalNormalFiber Γ (A.param i y)).starProjection_eq_self_iff.mpr (u.val (A.param i y)).property) ξ
  change fderiv ℝ (U ∘ π) z = _
  rw [(hu.hasFDerivAt.comp z π.hasFDerivAt).fderiv]
  exact congrArg (fun F : Vec l →L[ℝ] Vec d => F.comp π) hD

set_option maxHeartbeats 950000 in
set_option cleanup.letToHave false in
/-- In the angularly tested source term, the value partial pairs with the
normal section and its full gradient partial pairs with the angular derivative
of that section. The latter may be decomposed into its connection and fiber terms. -/
theorem shapeCoefficient_normalHeight_zero (u : SmoothNormalSection A) (hk : k = l+1) (i : Fin A.count)
    {z : Vec (k+n)} (hz : z ∈ simonEuclideanChartSource A n τ hk i)
    (hi : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) z))
    (hT : DifferentiableAt ℝ (P.heightTransportChart hk i) z) :
    let e := transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i)
    let U := chartNormalHeightTest u hk i
    P.shapeCoefficient hk (P.normalHeightShape u) i 0 (simonEuclideanChartCoords n hk z) =
      fderiv ℝ (fun a => e z a 0) 0 (U z) + fderiv ℝ (fun G => e z 0 G) 0 (fderiv ℝ U z) := by
  intro e U
  let T := simonEuclideanChartCoords n hk
  let π := (ContinuousLinearMap.snd ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
  have hu' : DifferentiableAt ℝ (fun x => (u.val (A.param i x)).val) (T z).2 :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hz.2)).differentiableAt (by decide)
  have hu : DifferentiableAt ℝ U z := by
    change DifferentiableAt ℝ ((fun x => (u.val (A.param i x)).val) ∘ (π : Vec (k+n) → Vec l)) z
    exact hu'.comp z (f := (π : Vec (k+n) → Vec l)) π.differentiableAt
  have he : simonEuclideanVelocity A hk i (P.normalHeightShape u) = fun y => P.heightTransportChart hk i y (U y) := rfl
  simp only [shapeCoefficient,simonShapeFrameVariation,Fin.cases_zero,ContinuousLinearEquiv.symm_apply_apply,he,
    fderiv_clm_apply hT hu,map_add,e,fderiv_transportedHeightJetArea_value _ _ hi,
    fderiv_transportedHeightJetArea_gradient _ _ hi]
  exact add_comm _ _

/-- The weighted base flux pairs the physical height-gradient derivative with
the rank-one base test in the normal direction. -/
theorem shapeCoefficient_normalHeight_succ (u : SmoothNormalSection A) (hk : k = l+1) (i : Fin A.count)
    {z : Vec (k+n)} (hi : Function.Injective (fderiv ℝ (P.euclideanLinkChart hk i) z)) (j : Fin (n+1)) :
    let e := transportedHeightJetArea (P.euclideanLinkChart hk i) (P.heightTransportChart hk i)
    let T := simonEuclideanChartCoords n hk
    let π := (ContinuousLinearMap.fst ℝ (Point n) (Vec l)).comp T.toContinuousLinearMap
    P.shapeCoefficient hk (P.normalHeightShape u) i j.succ (T z) = fderiv ℝ (fun G => e z 0 G) 0
      (((simonBaseCoordinate n j).comp π).smulRight (chartNormalHeightTest u hk i z)) := by
  intro e T π
  simp only [e,shapeCoefficient,simonShapeFrameVariation,Fin.cases_succ,T,
    ContinuousLinearEquiv.symm_apply_apply,fderiv_transportedHeightJetArea_gradient _ _ hi]
  apply congrArg (fderiv ℝ regularChartJacobian (fderiv ℝ (P.euclideanLinkChart hk i) z))
  ext w : 1
  simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.smulRight_apply,map_smul]
  rfl

end SimonPhysicalSlice
end Schauder.Analyticity
