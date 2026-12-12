import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelSliceAreaAcceleration
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # The mixed derivative of the physical three-field area density -/

namespace Schauder.Analyticity

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 60000

open Filter MeasureTheory Set
open scoped ContDiff Topology InnerProductSpace
noncomputable section

private theorem deriv_mixed_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiffAt ℝ 2 f 0) (u w : E) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => f (s • u + t • w)) 0)
      (fderiv ℝ (fderiv ℝ f) 0 u w) 0 := by
  have hu (x : E) (t : ℝ) : HasDerivAt (fun r : ℝ => r • x) x t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const x
  have hD := (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he := hD.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hu u 0) (zero_smul ℝ u).symm
  apply (he.clm_apply (hasDerivAt_const 0 w) |>.congr_deriv (by simp)).congr_of_eventuallyEq
  have hsmooth := (hu u 0).continuousAt.tendsto
  rw [zero_smul] at hsmooth
  filter_upwards [hsmooth (hf.eventually (by norm_num))] with s h
  change ContDiffAt ℝ 2 f (s • u) at h
  have hline := (hu w 0).const_add (s • u)
  exact ((h.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hline
    (by simp)).deriv

private theorem deriv_deriv_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (hf : ContDiffAt ℝ 2 f 0) (u : E) :
    deriv (deriv (fun t : ℝ => f (t • u))) 0 = fderiv ℝ (fderiv ℝ f) 0 u u := by
  have he (s : ℝ) : deriv (fun t : ℝ => f (s • u + t • u)) 0 =
      deriv (fun t : ℝ => f (t • u)) s := by
    simp_rw [← add_smul]
    exact deriv_comp_const_add (fun t : ℝ => f (t • u)) s 0 |>.trans (by simp)
  rw [show deriv (fun t : ℝ => f (t • u)) = fun s => deriv (fun t : ℝ => f (s • u + t • u)) 0 from funext fun s => (he s).symm]
  exact (deriv_mixed_line f hf u u).deriv

/-- The derivative of the first variation on a parameter plane, expressed
using the two diagonal second variations of that very same area. -/
theorem hasDerivAt_areaFirstVariation_polarization (f : ℝ × ℝ → ℝ)
    (hf : ContDiffAt ℝ 2 f 0) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => f (s,t)) 0)
      ((deriv (deriv (fun t : ℝ => f (t,t))) 0 -
        deriv (deriv (fun t : ℝ => f (t,-t))) 0) / 4) 0 := by
  let u : ℝ × ℝ := (1,0)
  let w : ℝ × ℝ := (0,1)
  have hplus : (fun t : ℝ => f (t,t)) = fun t : ℝ => f (t • (u+w)) := by
    funext t
    simp [u,w,Prod.smul_def]
  have hminus : (fun t : ℝ => f (t,-t)) = fun t : ℝ => f (t • (u-w)) := by
    funext t
    simp [u,w,Prod.smul_def]
  have haxes (s t : ℝ) : s • u + t • w = (s,t) := by simp [u,w,Prod.smul_def]
  have he := deriv_mixed_line f hf u w
  simp_rw [haxes] at he
  rw [hplus,hminus,deriv_deriv_line f hf,deriv_deriv_line f hf]
  apply he.congr_deriv
  simp only [map_add, map_sub, add_apply, sub_apply,
    (hf.isSymmSndFDerivAt (by norm_num)).eq w u]
  ring


variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)}

/-- Relative physical area of the chart at arbitrary translation, label, and
height fields, computed from their reconstructed spatial frame. -/
def simonPhysicalFieldArea (A : LinkAtlas l Γ)
    (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) : ℝ :=
  let Y := fun z θ => (simonSlicePoint v H (fun y => (a y,b y)) z θ).1 - z.1 • θ.val
  let F := simonModelBaseAngularFrame (n := n) A i x
  Real.sqrt (Matrix.gram ℝ (fun j => F j + simonHorizontalAccelerationFrame A Y p i x j)).det /
    Real.sqrt (linkChartMetric (A.param i) x).det

omit [CompactSpace Γ] in
theorem simonModelDisplacedAreaDensity_eq_physicalFieldArea
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) (t : ℝ) :
    simonModelDisplacedAreaDensity A (simonModelSliceDisplacement v a b H) p i x t =
      simonPhysicalFieldArea A v (t • a) (t • b) (t • H) p i x := rfl

/-- The first variation along a test triple, integrated over the same finite
precompact partition as the stationary weak equations. -/
def simonPhysicalWeakAreaVariation (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (B : Set (Point n))
    (a α : Point n → Vec d) (b β : Point n → linkDegreeOneSubspace A k)
    (H W : Point n → C(Γ,Vec d)) : ℝ :=
  ∑ i : Fin D.count, ∫ z in B ×ˢ simonPrecompactAngularCell D i,
    (z.1.1^(k-1) * Real.sqrt (linkChartMetric (A.param (D.index i)) z.2).det) *
      deriv (fun t : ℝ => simonPhysicalFieldArea A v (a+t • α) (b+t • β) (H+t • W) z.1 (D.index i) z.2) 0


end
end Schauder.Analyticity
