import Schauder.Geometry.Link.Charts.LinkProjectedChartVector
import Schauder.Geometry.Sphere.Jets.HmProjectedAmbientFieldSecondChartJet

namespace Schauder

open scoped BigOperators InnerProductSpace

theorem LinkAtlas.sum_projectedChartCoeff_smul_chartVector_eq_hmTangentProjection
    (P : LinkAtlas 2 hmSphere) {i : Fin P.count} {p : Vec 2}
    (hp : p ∈ (P.param i).source) (a : Fin 3) :
    (∑ b : Fin 2, projectedChartCoeff (P.param i) p b a • linkChartVector (P.param i) b p) =
      hmTangentProjection ((P.param i) p) (EuclideanSpace.single a 1 : Vec 3) := by
  rw [P.sum_projectedChartCoeff_smul_chartVector_eq_starProjection hp a]
  let x := P.param i
  let z (q : Vec 2) : Vec 3 := (x q).val
  let J := fderiv ℝ z p
  let K := fderiv ℝ (fun q : ℝ × Vec 2 => q.1 • z q.2) (1, p)
  let W := linkTangentFiber hmSphere (x p)
  have hsphere (η : hmSphere) : ‖η.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp η.property
  have hunit : ⟪z p, z p⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖z p‖ = 1 from hsphere (x p), one_pow]
  have hrad (t : Vec 2) : ⟪z p, J t⟫_ℝ = 0 :=
    P.inner_chartDerivative_radial_eq_zero hsphere hp t
  have hW : W = J.toLinearMap.range :=
    P.linkTangentFiber_eq_range_chartDerivative hp
  have hperp (w : Vec 3) : w ∈ (ℝ ∙ z p)ᗮ ↔ ⟪z p, w⟫_ℝ = 0 := by
    change (∀ y ∈ (ℝ ∙ z p), ⟪y, w⟫_ℝ = 0) ↔ _
    constructor
    · intro hw
      exact hw (z p) (Submodule.mem_span_singleton.mpr ⟨1, one_smul ℝ (z p)⟩)
    · intro hw y hy
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hy
      rw [real_inner_smul_left, hw, mul_zero]
  have hKinj : Function.Injective K := P.injective_fderiv_coneChart hsphere hp
  have hdim : Module.finrank ℝ (ℝ × Vec 2) = Module.finrank ℝ (Vec 3) := by
    norm_num [Vec, Module.finrank_prod]
  have hKsurj : Function.Surjective K := by
    change Function.Surjective K.toLinearMap
    have hrange : K.toLinearMap.range = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hKinj, hdim]
    exact LinearMap.range_eq_top.mp hrange

  -- The cone differential spans the ambient space; radial orthogonality
  -- forces the radial coefficient of its preimage to vanish.
  have hRange : W = (ℝ ∙ z p)ᗮ := by
    ext w
    constructor
    · intro hw
      rw [hW] at hw
      obtain ⟨t, rfl⟩ := hw
      exact (hperp _).mpr (hrad t)
    · intro hw
      have hw' := (hperp w).mp hw
      obtain ⟨⟨r, t⟩, ht⟩ := hKsurj w
      have hDecomp : w = r • z p + J t :=
        ht.symm.trans (P.fderiv_coneChart_apply hp r t)
      have hr : r = 0 := by
        rw [hDecomp, inner_add_right, real_inner_smul_right, hunit, mul_one,
          hrad t, add_zero] at hw'
        exact hw'
      rw [hW]
      refine ⟨t, ?_⟩
      change J t = w
      rw [hr, zero_smul, zero_add] at hDecomp
      exact hDecomp.symm

  let u : Vec 3 := EuclideanSpace.single a 1
  let v := hmTangentProjection (x p) u
  have hv : v ∈ W := by
    rw [hRange, hperp]
    change ⟪z p, u - ⟪u, z p⟫_ℝ • z p⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hunit, mul_one,
      real_inner_comm (z p) u, sub_self]
  have hResidual : u - v ∈ Wᗮ := by
    have heq : u - v = ⟪u, z p⟫_ℝ • z p := by
      change u - (u - ⟪u, z p⟫_ℝ • z p) = _
      abel
    rw [heq]
    change ∀ w ∈ W, ⟪w, ⟪u, z p⟫_ℝ • z p⟫_ℝ = 0
    intro w hw
    rw [hRange] at hw
    have hwRadial : ⟪w, z p⟫_ℝ = 0 :=
      (real_inner_comm (z p) w).trans ((hperp w).mp hw)
    rw [real_inner_smul_right, hwRadial, mul_zero]
  have hproj : W.starProjection u ∈ W := by
    rw [← Submodule.coe_orthogonalProjectionOnto_apply]
    exact (W.orthogonalProjectionOnto u).property
  have hprojResidual : u - W.starProjection u ∈ Wᗮ :=
    W.sub_starProjection_mem_orthogonal u
  have hdiff : W.starProjection u - v ∈ W := W.sub_mem hproj hv
  have hdiffOrth : W.starProjection u - v ∈ Wᗮ := by
    rw [show W.starProjection u - v = (u - v) - (u - W.starProjection u) by abel]
    exact Wᗮ.sub_mem hResidual hprojResidual
  change ∀ w ∈ W, ⟪w, W.starProjection u - v⟫_ℝ = 0 at hdiffOrth
  have hsq : ‖W.starProjection u - v‖ ^ 2 = 0 := by
    simpa only [real_inner_self_eq_norm_sq] using hdiffOrth _ hdiff
  change W.starProjection u = v
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq)))

end Schauder
