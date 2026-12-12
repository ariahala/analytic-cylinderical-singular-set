import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelDisplacedFrameAcceleration
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelAffineAreaEnergy
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceVelocity

/-! # The nonlinear slice area Hessian and its horizontal acceleration -/

namespace Schauder.Analyticity
open MeasureTheory Matrix Set
open scoped InnerProductSpace ContDiff
noncomputable section
variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- The horizontal displacement of the true slice parametrization from the model. -/
def simonModelSliceDisplacement (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (t : ℝ) (p : Point n) (θ : Γ) : Vec d :=
  (simonSlicePoint v (fun x => t • H x) (fun x => (t • a x,t • b x)) p θ).1 - p.1 • θ.val

/-- Relative Gram area of the spatially differentiated displaced cone chart. -/
def simonModelDisplacedAreaDensity (A : LinkAtlas l Γ) (Y : ℝ → Point n → Γ → Vec d)
    (p : Point n) (i : Fin A.count) (x : Vec l) (t : ℝ) : ℝ :=
  let F := simonModelBaseAngularFrame (n := n) A i x
  Real.sqrt (gram ℝ (fun j => F j + simonHorizontalAccelerationFrame A (Y t) p i x j)).det /
    Real.sqrt (linkChartMetric (A.param i) x).det

/-- Second parameter derivative of the relative Gram area. -/
def simonModelDisplacedAreaHessian (A : LinkAtlas l Γ) (Y : ℝ → Point n → Γ → Vec d)
    (p : Point n) (i : Fin A.count) (x : Vec l) : ℝ :=
  deriv (deriv (simonModelDisplacedAreaDensity A Y p i x)) 0

omit [CompactSpace Γ] in
private theorem det_modelSplitFrame (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (n : ℕ)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    (gram ℝ (simonModelBaseAngularFrame (n := n) A i x)).det = (linkChartMetric (A.param i) x).det := by
  let F := simonModelBaseAngularFrame (n := n) A i x
  let g := linkChartMetric (A.param i) x
  obtain ⟨hb,hc,hg⟩ := simonModelBaseAngularFrame_geometry A hs n i hx
  have hG : gram ℝ F = fromBlocks 1 0 0 g := by
    ext (a|b) (c|e)
    · exact congrFun (congrFun hb a) c
    · exact hc a e
    · exact (real_inner_comm _ _).trans (hc c b)
    · exact congrFun (congrFun hg b) e
  change (gram ℝ F).det = g.det
  rw [hG,det_fromBlocks_zero₂₁,det_one,one_mul]

omit [CompactSpace Γ] in
/-- Pointwise chain rule at the model for the genuine simultaneous Simon
variation. The only term beyond its affine Hessian is the first area
variation applied to the acceleration of this same parametrization. -/
theorem HasSimonGaugeModelGeometry.simonModelDisplacedAreaHessian_eq
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (h : Point n → SmoothNormalSection A) (hH : ∀ x θ, H x θ = ((h x).val θ).val)
    (p : Point n) (hp : 0 < p.1) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hbase : ContDiffAt ℝ 3 (fun z : ℝ × Point n => simonModelSliceDisplacement v a b H z.1 z.2 (A.param i x)) (0,p))
    (hang : ContDiffAt ℝ 3 (fun z : ℝ × Vec l => simonModelSliceDisplacement v a b H z.1 p (A.param i z.2)) (0,x)) :
    let D := simonModelSliceDisplacement v a b H
    let V := simonModelPhysicalVelocity a b H v
    let X := fun z θ => deriv (deriv (fun t => D t z θ)) 0
    let W := simonModelDividedNormalSection A hs (b p) (h p) p.1
    simonModelDisplacedAreaHessian A D p i x =
      simonModelMixedGramHessian A (fun θ => fderiv ℝ (fun z => V z θ) p) W i x +
        (⟪(A.param i x).val,dirDeriv (radialDir n) (fun z => X z (A.param i x)) p⟫_ℝ +
          p.1⁻¹ * modelLinkFrameAccelerationTrace A (X p) i x) := by
  intro D V X W
  have hzero (z : Point n) (θ : Γ) : D 0 z θ = 0 := by
    simp [D,simonModelSliceDisplacement,simonSlicePoint,hv,linkDirection,hs θ]
  have hvel (z : Point n) (θ : Γ) : deriv (fun t => D t z θ) 0 = V z θ := by
    let L := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
    have hvel := hg.hasDerivAt_simonSlicePoint_model hU h₀ hv a b H z θ
    exact ((L.hasFDerivAt.comp_hasDerivAt 0 hvel).sub_const (z.1 • θ.val)).deriv
  have hfun : V p = fun θ => a p + p.1 • (W.val θ).val := by
    funext θ
    simp only [V,simonModelPhysicalVelocity,W,simonModelDividedNormalSection_apply,
      hg.modelDegreeOneVelocity_eq_section hU h₀ hv,hH,smul_add,smul_inv_smul₀ hp.ne',add_assoc]
  let w := fun q => (W.val (A.param i q)).val
  have hd : DifferentiableAt ℝ w x := ((W.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by norm_num)
  have hDangle : fderiv ℝ (V p ∘ A.param i) x = p.1 • fderiv ℝ w x := by
    rw [hfun]
    exact ((hd.hasFDerivAt.const_smul p.1).const_add (a p)).fderiv
  have hframe : simonHorizontalAccelerationFrame A V p i x =
      simonModelBaseAngularSpeed (fderiv ℝ (fun z => V z (A.param i x)) p) (fderiv ℝ w x) := by
    funext j
    cases j with
    | inl j => rfl
    | inr j => simp [simonHorizontalAccelerationFrame,simonModelBaseAngularSpeed,chartPartial,hDangle,
        smul_smul,inv_mul_cancel₀ hp.ne']
  have ht := deriv_deriv_simonModelDisplacedFrameArea A hs D hzero p i hx hbase hang
  have hV : (fun z θ => deriv (fun t => D t z θ) 0) = V := funext fun z => funext (hvel z)
  dsimp only at ht
  rw [hV,hframe] at ht
  unfold simonModelDisplacedAreaHessian simonModelMixedGramHessian
  delta simonModelDisplacedAreaDensity
  dsimp only
  rw [det_modelSplitFrame hs n i hx]
  exact ht

end
end Schauder.Analyticity
