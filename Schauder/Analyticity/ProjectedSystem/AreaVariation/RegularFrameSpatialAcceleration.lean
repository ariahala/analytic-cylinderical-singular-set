import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneLinkFrameAcceleration
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-! # Spatial derivatives of time-dependent frames -/

namespace Schauder.Analyticity

open Filter Matrix
open scoped InnerProductSpace Topology ContDiff

open private hasDerivAt_timeSlice hasDerivAt_spaceSlice_fderiv
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-- Differentiate a spatial directional derivative along a jointly smooth
time-dependent parametrization at an arbitrary time. -/
theorem hasDerivAt_spatialDerivative_timeSlice {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {d : ℕ} {f : ℝ × Z → Vec d} {t : ℝ} {x : Z} (hf : ContDiffAt ℝ 2 f (t,x)) (e : Z) :
    HasDerivAt (fun s => fderiv ℝ (fun y => f (s,y)) x e)
      (fderiv ℝ (fun y => deriv (fun s => f (s,y)) t) x e) t := by
  let g := fun z : ℝ × Z => f (t+z.1,z.2)
  have hf' : ContDiffAt ℝ 2 f (t+(0:ℝ),x) := by simpa only [add_zero] using hf
  have hg : ContDiffAt ℝ 2 g (0,x) := hf'.comp (0,x) (f := fun z : ℝ × Z => (t+z.1,z.2))
    ((contDiffAt_const.add contDiffAt_fst).prodMk contDiffAt_snd)
  have hnear' : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ 2 f (t,y) :=
    (continuous_const.prodMk continuous_id).continuousAt.tendsto (hf.eventually (by norm_num))
  have hnear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (t,y) :=
    hnear'.mono fun _ h => h.differentiableAt (by norm_num)
  have hv : ∀ᶠ y in 𝓝 x, HasDerivAt (fun s => g (s,y)) (deriv (fun s => f (s,y)) t) 0 := by
    filter_upwards [hnear] with y hy
    have h := hasDerivAt_timeSlice hy
    rw [h.deriv]
    simpa only [g,Function.comp_def,one_smul,id_eq] using h.scomp_of_eq 0 ((hasDerivAt_id (0 : ℝ)).const_add t) (add_zero t).symm
  have h := hasDerivAt_spaceSlice_fderiv hg hv e
  have h' := h.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  simpa only [g,Function.comp_def,id_eq,one_smul,add_sub_cancel] using h'

/-- For a jointly smooth nonlinear link chart, the angular frame's
second time derivative is the angular derivative of the actual acceleration. -/
theorem relativeAngularFrameArea_acceleration {l d : ℕ} {f : ℝ × Vec l → Vec d}
    {x : Vec l} (hf : ContDiffAt ℝ 3 f (0,x))
    (hp : 0 < (gram ℝ (fun a : Fin l => chartPartial a (fun y => f (0,y)) x)).det) :
    let F := fun a : Fin l => chartPartial a (fun y => f (0,y)) x
    let V := fun a : Fin l => chartPartial a (fun y => deriv (fun s => f (s,y)) 0) x
    let W := fun a : Fin l => chartPartial a (fun y => deriv (deriv (fun s => f (s,y))) 0) x
    let C : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪F a,W b⟫_ℝ + ⟪W a,F b⟫_ℝ
    let G := gram ℝ F
    deriv (deriv (fun t => Real.sqrt (gram ℝ (fun a : Fin l => chartPartial a (fun y => f (t,y)) x)).det /
      Real.sqrt G.det)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun i => F i+t • V i)).det /
        Real.sqrt G.det)) 0 + (G⁻¹ * C).trace / 2 := by
  intro F V W C G
  let g := fun z : ℝ × Vec l => deriv (fun s => f (s,z.2)) z.1
  have hnear := hf.eventually (by norm_num)
  have hg : ContDiffAt ℝ 2 g (0,x) := by
    apply ((hf.fderiv_right (m := 2) (by norm_num)).clm_apply
      (contDiffAt_const (c := ((1 : ℝ),(0 : Vec l))))).congr_of_eventuallyEq
    filter_upwards [hnear] with z hz
    exact (hasDerivAt_timeSlice (hz.differentiableAt (by norm_num))).deriv
  apply deriv_deriv_relativeFrameArea_sub_affine
    (fun i t => chartPartial i (fun y => f (t,y)) x)
    (fun i t => chartPartial i (fun y => g (t,y)) x) W _ _ hp
  · have ht : ∀ᶠ s in 𝓝 (0 : ℝ), ContDiffAt ℝ 3 f (s,x) :=
      (continuous_id.prodMk (continuous_const (y := x))).continuousAt.tendsto hnear
    exact ht.mono fun t h i => hasDerivAt_spatialDerivative_timeSlice (h.of_le (by norm_num)) _
  · intro i
    exact hasDerivAt_spatialDerivative_timeSlice hg _


end Schauder.Analyticity
