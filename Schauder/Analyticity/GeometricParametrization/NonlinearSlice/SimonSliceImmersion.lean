import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonConeEmbedding
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-! # Immersion of a chart with small conical distance distortion

The lower chord estimate survives passage to directional derivatives.
The cone controls its base coordinates and its radius-weighted angular
coordinate; regularity of the link chart then gives injectivity.
-/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped Topology

private theorem mul_norm_derivative_le_of_eventually_dist_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} {df : E →L[ℝ] F} {dg : E →L[ℝ] G} {x : E}
    (hf : HasFDerivAt f df x) (hg : HasFDerivAt g dg x) {a c : ℝ}
    (h : ∀ᶠ y in 𝓝 x, a*dist (f y) (f x) ≤ c*dist (g y) (g x)) (w : E) :
    a*‖df w‖ ≤ c*‖dg w‖ := by
  have hpath : Tendsto (fun t : ℝ => x + t • w) (𝓝[>] 0) (𝓝 x) := by
    have ht : Continuous (fun t : ℝ => x+t • w) := continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ => x+t • w) (𝓝[>] 0) (𝓝 (x+(0:ℝ) • w)) :=
      (ht.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [zero_smul,add_zero] using hlim
  have hf' := (hf.hasLineDerivAt w).tendsto_slope_zero_right.norm
  have hg' := (hg.hasLineDerivAt w).tendsto_slope_zero_right.norm
  apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hf') (tendsto_const_nhds.mul hg')
  filter_upwards [hpath h] with t ht
  simp only [norm_smul]
  simp only [dist_eq_norm] at ht
  calc
    a*(‖t⁻¹‖*‖f (x+t • w)-f x‖) = ‖t⁻¹‖*(a*‖f (x+t • w)-f x‖) := by ring
    _ ≤ ‖t⁻¹‖*(c*‖g (x+t • w)-g x‖) := mul_le_mul_of_nonneg_left ht (norm_nonneg _)
    _ = _ := by ring

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {S : Set (Point n)}

/-- The derivative of a parametrization with small conical distance distortion
controls the base tangent and the radius-weighted angular tangent of the
original link. -/
theorem norm_fderiv_simonChart_of_distortion
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) (hS : IsOpen S) (hpos : ∀ p ∈ S, 0 < p.1)
    (F : Point n → Γ → Vec d × Vec n) {δ : ℝ} (hδ : δ ≤ 1/2)
    (hd : ∀ z w : S × Γ, |dist (F z.1.val z.2) (F w.1.val w.2) -
      dist (simonModelPoint z) (simonModelPoint w)| ≤ δ*dist (simonModelPoint z) (simonModelPoint w))
    (i : Fin A.count) {p : Point n} (hp : p ∈ S) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hf : DifferentiableAt ℝ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x))
    (w : Point n × Vec l) :
    let D := fderiv ℝ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x)
    ‖w.1‖ ≤ 2*‖D w‖ ∧
      p.1 * ‖fderiv ℝ (fun t => (A.param i t).val) x w.2‖ ≤ 4*‖D w‖ := by
  intro D
  let φ := fun t => (A.param i t).val
  have hφ : DifferentiableAt ℝ φ x := ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt
    (by norm_num)
  have hL (z : Point n × Vec l) (hz : z.1 ∈ S) :
      let y : S × Γ := (⟨z.1,hz⟩,A.param i z.2)
      let y₀ : S × Γ := (⟨p,hp⟩,A.param i x)
      dist (simonModelPoint y) (simonModelPoint y₀) ≤ 2*dist (F z.1 y.2) (F p y₀.2) := by
    intro y y₀
    have h := (abs_le.mp (hd y y₀)).1
    have hb := mul_le_mul_of_nonneg_right hδ (show 0 ≤ dist (simonModelPoint y) (simonModelPoint y₀) from dist_nonneg)
    change -(δ*dist (simonModelPoint y) (simonModelPoint y₀)) ≤
      dist (F z.1 y.2) (F p y₀.2) - dist (simonModelPoint y) (simonModelPoint y₀) at h
    linarith only [h,hb]
  have hnear : ∀ᶠ z : Point n × Vec l in 𝓝 (p,x), z.1 ∈ S := continuousAt_fst (hS.mem_nhds hp)
  have hbase : ∀ᶠ z : Point n × Vec l in 𝓝 (p,x),
      1*dist z.1 p ≤ 2*dist (F z.1 (A.param i z.2)) (F p (A.param i x)) := by
    filter_upwards [hnear] with z hz
    rw [one_mul]
    refine le_trans ?_ (hL z hz)
    exact max_le_max (conePoint_polar_dist_le hunit (hpos _ hz).le (hpos _ hp).le _ _).1 le_rfl
  have hangle : ∀ᶠ z : Point n × Vec l in 𝓝 (p,x),
      p.1*dist (φ z.2) (φ x) ≤ 4*dist (F z.1 (A.param i z.2)) (F p (A.param i x)) := by
    filter_upwards [hnear] with z hz
    let y : S × Γ := (⟨z.1,hz⟩,A.param i z.2)
    let y₀ : S × Γ := (⟨p,hp⟩,A.param i x)
    have ha := (conePoint_polar_dist_le hunit (hpos _ hz).le (hpos _ hp).le y.2 y₀.2).2
    have ht : dist (z.1.1 • y.2.val) (p.1 • y₀.2.val) ≤ dist (simonModelPoint y) (simonModelPoint y₀) :=
      le_max_left _ _
    change p.1*dist y.2 y₀.2 ≤ 4*dist (F z.1 y.2) (F p y₀.2)
    have hh := hL z hz
    linarith only [ha,ht,hh]
  have hDF : HasFDerivAt (fun z : Point n × Vec l => F z.1 (A.param i z.2)) D (p,x) := hf.hasFDerivAt
  have hDA : HasFDerivAt (fun z : Point n × Vec l => φ z.2)
      ((fderiv ℝ φ x).comp (ContinuousLinearMap.snd ℝ (Point n) (Vec l))) (p,x) :=
    (show HasFDerivAt φ (fderiv ℝ φ x) ((p,x) : Point n × Vec l).2 from hφ.hasFDerivAt).comp
      (p,x) (hasFDerivAt_snd (𝕜 := ℝ) (p := (p,x)))
  have hb := mul_norm_derivative_le_of_eventually_dist_le hasFDerivAt_fst hDF hbase w
  change 1*‖w.1‖ ≤ 2*‖D w‖ at hb
  exact ⟨by simpa only [one_mul] using hb, mul_norm_derivative_le_of_eventually_dist_le hDA hDF hangle w⟩

/-- A differentiable chart of a parametrization with relative distance
distortion at most one half is an immersion at each positive-radius point. -/
theorem injective_fderiv_simonChart_of_distortion
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) (hS : IsOpen S) (hpos : ∀ p ∈ S, 0 < p.1)
    (F : Point n → Γ → Vec d × Vec n) {δ : ℝ} (hδ : δ ≤ 1/2)
    (hd : ∀ z w : S × Γ, |dist (F z.1.val z.2) (F w.1.val w.2) -
      dist (simonModelPoint z) (simonModelPoint w)| ≤ δ*dist (simonModelPoint z) (simonModelPoint w))
    (i : Fin A.count) {p : Point n} (hp : p ∈ S) {x : Vec l} (hx : x ∈ (A.param i).source)
    (hf : DifferentiableAt ℝ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x)) :
    Function.Injective (fderiv ℝ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x)) := by
  let D := fderiv ℝ (fun z : Point n × Vec l => F z.1 (A.param i z.2)) (p,x)
  apply (injective_iff_map_eq_zero D).mpr
  intro w hw
  obtain ⟨hb,ha⟩ := norm_fderiv_simonChart_of_distortion hunit hS hpos F hδ hd i hp hx hf w
  change D w = 0 at hw
  change ‖w.1‖ ≤ 2*‖D w‖ at hb
  change p.1 * ‖fderiv ℝ (fun t => (A.param i t).val) x w.2‖ ≤ 4*‖D w‖ at ha
  rw [hw,norm_zero,mul_zero] at hb ha
  apply Prod.ext (norm_le_zero_iff.mp hb)
  apply A.regular_param i x hx
  simp only [Prod.snd_zero,map_zero]
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right ha (hpos _ hp))

end Schauder.Analyticity
