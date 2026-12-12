import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelFrameFirstVariation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularFrameSpatialAcceleration

/-! # The actual acceleration of a smooth horizontal displacement -/

namespace Schauder.Analyticity

open Filter Matrix
open scoped InnerProductSpace Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

open private hasDerivAt_timeSlice from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

private theorem contDiffAt_timeDerivative_horizontal {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : ℝ × Z → Vec d} {x : Z} (hf : ContDiffAt ℝ 3 f (0,x)) :
    ContDiffAt ℝ 2 (fun z : ℝ × Z => deriv (fun t => f (t,z.2)) z.1) (0,x) := by
  apply ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1 : ℝ),(0 : Z))))).congr_of_eventuallyEq
  filter_upwards [hf.eventually (by norm_num)] with z hz
  exact (hasDerivAt_timeSlice (hz.differentiableAt (by norm_num))).deriv

private theorem hasDerivAt_horizontalChartFrame (A : LinkAtlas l Γ)
    (U : ℝ → Point n → Γ → Vec d) (p : Point n) (i : Fin A.count) (x : Vec l) (t : ℝ)
    (hb : ContDiffAt ℝ 2 (fun z : ℝ × Point n => U z.1 z.2 (A.param i x)) (t,p))
    (ha : ContDiffAt ℝ 2 (fun z : ℝ × Vec l => U z.1 p (A.param i z.2)) (t,x))
    (j : Fin (n+1) ⊕ Fin l) :
    HasDerivAt (fun s => simonHorizontalAccelerationFrame A (U s) p i x j)
      (simonHorizontalAccelerationFrame A (fun z θ => deriv (fun s => U s z θ) t) p i x j) t := by
  let emb := (splitCoords d n).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (Vec d) (Vec n))
  cases j with
  | inl j =>
    exact emb.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_spatialDerivative_timeSlice hb (coordDir n j))
  | inr b =>
    exact emb.hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_spatialDerivative_timeSlice ha (EuclideanSpace.single b 1)).const_smul p.1⁻¹)

/-- The full nonlinear frame of a jointly smooth horizontal displacement from
the model. Here the frame velocity and acceleration are derived from the
actual time derivatives of the displacement. Angular columns carry the
physical inverse-radius factor. -/
theorem deriv_deriv_simonModelDisplacedFrameArea (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (U : ℝ → Point n → Γ → Vec d)
    (h₀ : ∀ z θ, U 0 z θ = 0) (p : Point n) (i : Fin A.count)
    {x : Vec l} (hx : x ∈ (A.param i).source)
    (hb : ContDiffAt ℝ 3 (fun z : ℝ × Point n => U z.1 z.2 (A.param i x)) (0,p))
    (ha : ContDiffAt ℝ 3 (fun z : ℝ × Vec l => U z.1 p (A.param i z.2)) (0,x)) :
    let F := simonModelBaseAngularFrame (n := n) A i x
    let V := fun z θ => deriv (fun t => U t z θ) 0
    let X := fun z θ => deriv (deriv (fun t => U t z θ)) 0
    let H := simonHorizontalAccelerationFrame A V p i x
    let m := Real.sqrt (linkChartMetric (A.param i) x).det
    deriv (deriv (fun t => Real.sqrt (gram ℝ
      (fun j => F j + simonHorizontalAccelerationFrame A (U t) p i x j)).det / m)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun j => F j+t • H j)).det / m)) 0 +
        (⟪(A.param i x).val,dirDeriv (radialDir n) (fun z => X z (A.param i x)) p⟫_ℝ +
          p.1⁻¹ * modelLinkFrameAccelerationTrace A (X p) i x) := by
  intro F V X H m
  let W (t : ℝ) (z : Point n) (θ : Γ) := deriv (fun s => U s z θ) t
  apply deriv_deriv_simonModelFrameArea_horizontalAcceleration A hs X p i hx
    (fun j t => F j+simonHorizontalAccelerationFrame A (U t) p i x j)
    (fun j t => simonHorizontalAccelerationFrame A (W t) p i x j)
  · intro j
    have hfun : U 0 = fun _ _ => 0 := funext fun z => funext (h₀ z)
    rw [hfun]
    cases j <;> simp [simonHorizontalAccelerationFrame,dirDeriv,chartPartial,Function.comp_def,F]
  · have hb' : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 3
        (fun z : ℝ × Point n => U z.1 z.2 (A.param i x)) (t,p) :=
      (continuous_id.prodMk (continuous_const (y := p))).continuousAt.tendsto
        (hb.eventually (by norm_num))
    have ha' : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 3
        (fun z : ℝ × Vec l => U z.1 p (A.param i z.2)) (t,x) :=
      (continuous_id.prodMk (continuous_const (y := x))).continuousAt.tendsto
        (ha.eventually (by norm_num))
    filter_upwards [hb',ha'] with t hbt hat j
    exact (hasDerivAt_horizontalChartFrame A U p i x t
      (hbt.of_le (by norm_num)) (hat.of_le (by norm_num)) j).const_add (F j)
  · intro j
    exact hasDerivAt_horizontalChartFrame A W p i x 0
      (contDiffAt_timeDerivative_horizontal hb) (contDiffAt_timeDerivative_horizontal ha) j

end
end Schauder.Analyticity
