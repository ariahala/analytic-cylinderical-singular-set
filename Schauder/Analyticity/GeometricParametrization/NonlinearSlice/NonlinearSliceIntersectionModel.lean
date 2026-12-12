import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! The derivative of the slice intersection equation at the model cone. -/

namespace Schauder.Analyticity

open ContinuousLinearMap
open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The radial, angular, and normal derivative of the intersection equation
at the model cone, in a spherical link chart at radius `r`. -/
def unitAnnulusModelIntersectionL (A : LinkAtlas l Γ) (i : Fin A.count) (p : Vec l) (r : ℝ) :
    (ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)) →L[ℝ] Vec d :=
  let N := sphericalNormalFiber Γ (A.param i p)
  let radial := ContinuousLinearMap.fst ℝ ℝ (Vec l × N)
  let angularNormal := ContinuousLinearMap.snd ℝ ℝ (Vec l × N)
  let angular := (ContinuousLinearMap.fst ℝ (Vec l) N).comp angularNormal
  let normal := (ContinuousLinearMap.snd ℝ (Vec l) N).comp angularNormal
  let D := fderiv ℝ (fun q => (A.param i q).val) p
  radial.smulRight (A.param i p).val + r • D.comp angular - N.subtypeL.comp normal

theorem unitAnnulusModelIntersectionL_apply (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : Vec l) (r : ℝ) (v : ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)) :
    unitAnnulusModelIntersectionL A i p r v =
      v.1 • (A.param i p).val + r • fderiv ℝ (fun q => (A.param i q).val) p v.2.1 -
        v.2.2.val :=
  rfl

/-- At every positive radius in a regular spherical link chart, the model
intersection derivative is bijective. -/
theorem unitAnnulusModelIntersectionL_bijective (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) {r : ℝ} (hr : 0 < r) :
    Function.Bijective (unitAnnulusModelIntersectionL A i p r) := by
  let x := A.param i
  let θ := x p
  let D := fderiv ℝ (fun q => (x q).val) p
  let N := sphericalNormalFiber Γ θ
  constructor
  · have hPθ : N.starProjection θ.val = 0 := sphericalNormalProjection_radial θ
    have hPD (t : Vec l) : N.starProjection (D t) = 0 := by
      change (sphericalNormalFiber Γ θ).starProjection (D t) = 0
      rw [sphericalNormalFiber_eq_orthogonal_radial_tangent, Submodule.starProjection_apply_eq_zero_iff]
      apply Submodule.le_orthogonal_orthogonal _
      apply Submodule.mem_sup_right
      change D t ∈ linkTangentFiber Γ (A.param i p)
      rw [A.linkTangentFiber_eq_range_chartDerivative hp]
      exact ⟨t, rfl⟩
    apply (injective_iff_map_eq_zero (unitAnnulusModelIntersectionL A i p r)).2
    rintro ⟨a, t, n⟩ h
    change a • θ.val + r • D t - n.val = 0 at h
    have hPn : N.starProjection n.val = n.val := Submodule.starProjection_eq_self_iff.mpr n.property
    have hN := congrArg (fun w : Vec d => N.starProjection w) h
    simp only [map_sub, map_add, map_smul, hPθ, hPD, smul_zero, add_zero, zero_sub, map_zero,
      hPn, neg_eq_zero] at hN
    have hn : n = 0 := Subtype.ext hN
    subst n
    have hRT : a • θ.val + r • D t = 0 := by simpa only [Submodule.coe_zero, sub_zero] using h
    have hradial : ⟪θ.val, θ.val⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hsphere θ, one_pow]
    have hDT : ⟪θ.val, D t⟫_ℝ = 0 := A.inner_chartDerivative_radial_eq_zero hsphere hp t
    have ha := congrArg (fun w : Vec d => ⟪θ.val, w⟫_ℝ) hRT
    simp only [inner_add_right, real_inner_smul_right, hradial, hDT, mul_one, mul_zero, add_zero,
      inner_zero_right] at ha
    subst a
    have ht : D t = 0 :=
      (smul_eq_zero.mp (by simpa only [zero_smul, zero_add] using hRT)).resolve_left hr.ne'
    have ht0 : t = 0 := A.regular_param i p hp (ht.trans (map_zero D).symm)
    subst t
    rfl
  · intro w
    let u : Vec l := ∑ b : Fin l, linkTangentCoeff x p w b • EuclideanSpace.single b 1
    let n : N := ⟨N.starProjection w, N.starProjection_apply_mem w⟩
    refine ⟨(⟪θ.val, w⟫_ℝ, r⁻¹ • u, -n), ?_⟩
    change ⟪θ.val, w⟫_ℝ • θ.val + r • D (r⁻¹ • u) - (-n).val = w
    have hscale : r • D (r⁻¹ • u) = D u := by
      rw [map_smul, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
    have hDu : D u = ∑ b : Fin l, linkTangentCoeff x p w b • linkChartVector x b p := by
      simp only [u, map_sum, map_smul]
      rfl
    rw [hscale, hDu]
    change ⟪θ.val, w⟫_ℝ • θ.val +
      (∑ b : Fin l, linkTangentCoeff x p w b • linkChartVector x b p) - (-N.starProjection w) = w
    calc
      _ = N.starProjection w + ⟪θ.val, w⟫_ℝ • θ.val +
          ∑ b : Fin l, linkTangentCoeff x p w b • linkChartVector x b p := by abel
      _ = w := (A.ambient_eq_normal_add_radial_add_tangent hsphere hp w).symm

/-- The model cone residual has the radial–angular–normal differential at
the reference intersection, with the normal unknown in the fixed fiber. -/
theorem hasFDerivAt_unitAnnulusModelIntersection (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (r : ℝ) :
    HasFDerivAt
      (fun z : ℝ × Vec l × sphericalNormalFiber Γ (A.param i p) =>
        z.1 • (A.param i z.2.1).val - z.2.2.val)
      (unitAnnulusModelIntersectionL A i p r) (r, p, 0) := by
  let N := sphericalNormalFiber Γ (A.param i p)
  let X := ℝ × Vec l × N
  let z₀ : X := (r, p, 0)
  let radial : X →L[ℝ] ℝ := fst ℝ ℝ (Vec l × N)
  let angularNormal : X →L[ℝ] Vec l × N := snd ℝ ℝ (Vec l × N)
  let angular : X →L[ℝ] Vec l := (fst ℝ (Vec l) N).comp angularNormal
  let normal : X →L[ℝ] Vec d := N.subtypeL.comp ((snd ℝ (Vec l) N).comp angularNormal)
  let chart (q : Vec l) := (A.param i q).val
  let D := fderiv ℝ chart p
  have hChart : HasFDerivAt chart D p :=
    (((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by decide)).hasFDerivAt
  have hAngularInput : HasFDerivAt (fun z : X => z.2.1) angular z₀ := angular.hasFDerivAt
  have hAngular : HasFDerivAt (fun z : X => chart z.2.1) (D.comp angular) z₀ :=
    HasFDerivAt.comp (f := fun z : X => z.2.1) (g := chart) (g' := D) z₀ hChart hAngularInput
  have hRadial : HasFDerivAt (fun z : X => z.1) radial z₀ := radial.hasFDerivAt
  have hNormal : HasFDerivAt (fun z : X => z.2.2.val) normal z₀ := normal.hasFDerivAt
  have hResidual : HasFDerivAt (fun z : X => z.1 • chart z.2.1 - z.2.2.val)
      (r • D.comp angular + radial.smulRight (chart p) - normal) z₀ :=
    (hRadial.smul hAngular).sub hNormal
  have hL : r • D.comp angular + radial.smulRight (chart p) - normal =
      unitAnnulusModelIntersectionL A i p r := by
    apply ContinuousLinearMap.ext
    intro z
    rw [unitAnnulusModelIntersectionL_apply]
    change r • D z.2.1 + z.1 • chart p - z.2.2.val =
      z.1 • chart p + r • D z.2.1 - z.2.2.val
    rw [add_comm (r • D z.2.1)]
  rw [hL] at hResidual
  exact hResidual


end

end Schauder.Analyticity
