import Schauder.HarmonicMapFixedEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus

namespace Schauder

open Filter Set
open scoped InnerProductSpace Topology

/-- The second projected derivative along a curve with the initial data
of a unit-speed great circle, expressed in terms of the ambient field. -/
theorem hm_projected_greatCircle_rough_second_derivative
    (θ : hmSphere) (v : Vec 3) (x W : ℝ → Vec 3)
    (hx : ContDiffAt ℝ 2 x 0) (hW : ContDiffAt ℝ 2 W 0)
    (hx₀ : x 0 = θ.val) (hx₁ : deriv x 0 = v)
    (hx₂ : deriv (deriv x) 0 = -θ.val)
    (hv : ⟪v, θ.val⟫_ℝ = 0) :
    let g := fun t => W t - ⟪W t, x t⟫_ℝ • x t
    let Dg := fun t => deriv g t - ⟪deriv g t, x t⟫_ℝ • x t
    hmTangentProjection θ (deriv Dg 0) =
      hmTangentProjection θ (deriv (deriv W) 0) -
        (2 * ⟪deriv W 0, θ.val⟫_ℝ + ⟪W 0, v⟫_ℝ) • v := by
  intro g Dg
  let c : ℝ → ℝ := fun t => ⟪W t, x t⟫_ℝ
  let a : ℝ → ℝ := fun t => ⟪deriv g t, x t⟫_ℝ
  have hInner {f k : ℝ → Vec 3} {f' k' : Vec 3} {t : ℝ}
      (hf : HasDerivAt f f' t) (hk : HasDerivAt k k' t) :
      HasDerivAt (fun s => ⟪f s, k s⟫_ℝ)
        (⟪f', k t⟫_ℝ + ⟪f t, k'⟫_ℝ) t := by
    first
    | simpa only [add_comm, real_inner_comm] using hf.inner hk
    | simpa only [add_comm, real_inner_comm] using hf.inner ℝ hk
  have hNear (f : ℝ → Vec 3) (hf : ContDiffAt ℝ 2 f 0) :
      ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t := by
    have hsmooth : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 f t := by
      first
      | exact hf.eventually (by decide)
      | exact hf.eventually_contDiffAt (by decide)
      | exact hf.eventually
      | exact hf.eventually_contDiffAt
      | obtain ⟨s, hs, hfs⟩ : ∃ s ∈ 𝓝 (0 : ℝ), ContDiffOn ℝ 2 f s := by
          first
          | exact hf.contDiffOn (by decide)
          | exact hf.contDiffOn
        filter_upwards [isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.mpr hs)]
          with t ht
        exact (hfs t (interior_subset ht)).contDiffAt (mem_interior_iff_mem_nhds.mp ht)
    filter_upwards [hsmooth] with t ht
    exact ht.differentiableAt (by decide)
  have hDeriv {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (f : ℝ → F) (hf : ContDiffAt ℝ 2 f 0) :
      HasDerivAt (deriv f) (deriv (deriv f) 0) 0 := by
    have h : ContDiffAt ℝ 1 (deriv f) 0 := by
      fun_prop (disch := first | decide | norm_num)
    exact (h.differentiableAt (by decide)).hasDerivAt
  have hxd : HasDerivAt x (deriv x 0) 0 :=
    (hx.differentiableAt (by decide)).hasDerivAt
  have hWd : HasDerivAt W (deriv W 0) 0 :=
    (hW.differentiableAt (by decide)).hasDerivAt
  have hcd : HasDerivAt c (deriv c 0) 0 :=
    (hInner hWd hxd).differentiableAt.hasDerivAt
  have hcFirst : deriv c 0 =
      ⟪deriv W 0, x 0⟫_ℝ + ⟪W 0, deriv x 0⟫_ℝ :=
    (hInner hWd hxd).deriv
  have hcSmooth : ContDiffAt ℝ 2 c 0 := by
    change ContDiffAt ℝ 2 (fun t => ⟪W t, x t⟫_ℝ) 0
    first
    | exact hW.inner hx
    | exact hW.inner ℝ hx
    | fun_prop
  let G : ℝ → Vec 3 := fun t =>
    deriv W t - (deriv c t • x t + c t • deriv x t)
  have hgFirst (t : ℝ) (hWt : DifferentiableAt ℝ W t)
      (hxt : DifferentiableAt ℝ x t) : deriv g t = G t := by
    have hct : DifferentiableAt ℝ c t :=
      (hInner hWt.hasDerivAt hxt.hasDerivAt).differentiableAt
    change deriv (W - c • x) t = deriv W t - (deriv c t • x t + c t • deriv x t)
    simpa only [add_comm] using
      (hWt.hasDerivAt.sub (hct.hasDerivAt.smul hxt.hasDerivAt)).deriv
  have hjet : deriv g =ᶠ[𝓝 (0 : ℝ)] G := by
    filter_upwards [hNear W hW, hNear x hx] with t hWt hxt
    exact hgFirst t hWt hxt
  have hGd : HasDerivAt G
      (deriv (deriv W) 0 -
        ((deriv (deriv c) 0 • x 0 + deriv c 0 • deriv x 0) +
          (deriv c 0 • deriv x 0 + c 0 • deriv (deriv x) 0))) 0 := by
    change HasDerivAt (deriv W - (deriv c • x + c • deriv x)) _ 0
    simpa only [add_comm] using
      (hDeriv W hW).sub (((hDeriv c hcSmooth).smul hxd).add (hcd.smul (hDeriv x hx)))
  have hgd : HasDerivAt (deriv g)
      (deriv (deriv W) 0 -
        ((deriv (deriv c) 0 • x 0 + deriv c 0 • deriv x 0) +
          (deriv c 0 • deriv x 0 + c 0 • deriv (deriv x) 0))) 0 :=
    hGd.congr_of_eventuallyEq hjet
  have had : HasDerivAt a (deriv a 0) 0 :=
    (hInner hgd hxd).differentiableAt.hasDerivAt
  have hDg : deriv Dg 0 =
      deriv (deriv g) 0 - (deriv a 0 • x 0 + a 0 • deriv x 0) := by
    change deriv (deriv g - a • x) 0 = _
    simpa only [add_comm] using
      (hgd.differentiableAt.hasDerivAt.sub (had.smul hxd)).deriv
  have hθ : ‖θ.val‖ = 1 := by
    have hmem : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    simpa only [dist_zero_right] using Metric.mem_sphere.mp hmem
  have hunit : ⟪θ.val, θ.val⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  have ha₀ : a 0 = -⟪W 0, v⟫_ℝ := by
    change ⟪deriv g 0, x 0⟫_ℝ = _
    rw [hgFirst 0 hWd.differentiableAt hxd.differentiableAt]
    dsimp only [G]
    rw [hcFirst, hx₀, hx₁]
    simp only [inner_sub_left, inner_add_left, real_inner_smul_left,
      hunit, hv, mul_one, mul_zero, add_zero]
    ring
  let P : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro u w
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro r u
        change hmTangentProjection θ (r • u) = r • hmTangentProjection θ u
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hPθ : P θ.val = 0 := by
    change θ.val - ⟪θ.val, θ.val⟫_ℝ • θ.val = 0
    rw [hunit, one_smul, sub_self]
  have hPv : P v = v := by
    change v - ⟪v, θ.val⟫_ℝ • θ.val = v
    rw [hv, zero_smul, sub_zero]
  have hcoeff : (deriv c 0 + deriv c 0) + a 0 =
      2 * ⟪deriv W 0, θ.val⟫_ℝ + ⟪W 0, v⟫_ℝ := by
    rw [hcFirst, hx₀, hx₁, ha₀]
    ring
  change P (deriv Dg 0) = P (deriv (deriv W) 0) - _
  rw [hDg, hgd.deriv, hx₀, hx₁, hx₂]
  simp only [map_sub, map_add, map_smul, map_neg, hPθ, hPv,
    neg_zero, smul_zero, zero_add, add_zero]
  rw [sub_sub, ← add_smul, ← add_smul, hcoeff]

end Schauder
