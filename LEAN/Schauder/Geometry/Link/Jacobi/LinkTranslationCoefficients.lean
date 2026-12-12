import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi

/-! The normal and tangential derivative formulas for an ambient translation. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.normalProjection_chartPartial_translation (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (v : Vec d) (a : Fin l) :
    let x := A.param i
    let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
    P p (chartPartial a (fun q => P q v) p) =
      -(∑ j : Fin l, linkTangentCoeff x p v j • linkSecondFormCoordChart x a j p) := by
  intro x P
  let f (q : Vec l) := (x q).val
  let X := linkChartVector x
  let T (j : Fin l) (q : Vec l) := linkTangentCoeff x q v j
  let R (q : Vec l) := ⟪f q, v⟫_ℝ
  let B := linkSecondFormCoordChart x
  let U (q : Vec l) := P q v
  let S (q : Vec l) := ∑ j, T j q • X j q
  have hf : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hR : DifferentiableAt ℝ R p := hf.inner ℝ (differentiableAt_const v)
  have hX (j : Fin l) : DifferentiableAt ℝ (X j) p :=
    (A.contDiffAt_linkChartVector hp 1 j).differentiableAt (by norm_num)
  have hT (j : Fin l) : DifferentiableAt ℝ (T j) p :=
    (A.contDiffAt_linkTangentCoeff hp 1 v j).differentiableAt (by norm_num)
  have hU : DifferentiableAt ℝ U p :=
    ((A.contDiffAt_sphericalNormalProjection hsphere hp 1).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hS : DifferentiableAt ℝ S p :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hT j).smul (hX j)).hasFDerivAt).differentiableAt
  have heq : (fun _ : Vec l => v) =ᶠ[𝓝 p] fun q => U q + R q • f q + S q := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    exact A.ambient_eq_normal_add_radial_add_tangent hsphere hq v
  have hr : P p (chartPartial a (fun q => R q • f q) p) = 0 := by
    rw [chartPartial_smul hf hR a, map_add, map_smul, map_smul]
    change R p • P p (X a p) + chartPartial a R p • P p (f p) = 0
    rw [show P p (X a p) = 0 from A.sphericalNormalProjection_linkChartVector hp a,
      show P p (f p) = 0 from sphericalNormalProjection_radial _, smul_zero, smul_zero, add_zero]
  have hs : P p (chartPartial a S p) = ∑ j, T j p • B a j p := by
    rw [show chartPartial a S p = ∑ j, chartPartial a (fun q => T j q • X j q) p from
      chartPartial_sum (fun j => (hT j).smul (hX j)) a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chartPartial_smul (hX j) (hT j) a, map_add, map_smul, map_smul,
      show P p (X j p) = 0 from A.sphericalNormalProjection_linkChartVector hp j,
      smul_zero, add_zero]
    rfl
  have hd := chartPartial_congr_eventuallyEq heq a
  have hadd : chartPartial a (fun q => U q + R q • f q + S q) p =
      chartPartial a U p + chartPartial a (fun q => R q • f q) p + chartPartial a S p := by
    unfold chartPartial
    have hRf : DifferentiableAt ℝ (fun q => R q • f q) p := hR.smul hf
    have hUR : DifferentiableAt ℝ (fun q => U q + R q • f q) p := hU.add hRf
    rw [fderiv_fun_add hUR hS, fderiv_fun_add hU hRf]
    rfl
  have hconst : chartPartial a (fun _ : Vec l => v) p = 0 := by
    rw [chartPartial, fderiv_const_apply, zero_apply]
  rw [hconst, hadd] at hd
  have h := congrArg (P p) hd.symm
  rw [map_add, map_add, hr, add_zero, hs, map_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The tangential derivative of an ambient translation is the shape
operator of its normal part, minus its radial coefficient times the identity. -/
theorem LinkAtlas.chartPartial_linkTangentCoeff_add_christoffel (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (v : Vec d) (a b : Fin l) :
    let x := A.param i
    let σ := (sphericalNormalFiber Γ (x p)).starProjection v
    chartPartial a (fun q => linkTangentCoeff x q v b) p +
      (∑ j : Fin l, linkChristoffel x p a j b * linkTangentCoeff x p v j) =
        (∑ j : Fin l, (linkChartMetric x p)⁻¹ b j * ⟪linkSecondFormCoordChart x a j p, σ⟫_ℝ) -
          ⟪(x p).val, v⟫_ℝ * (Pi.single a (1 : ℝ) : Fin l → ℝ) b := by
  classical
  intro x σ
  let g := linkChartMetric x p
  let H (q : Vec l) := (linkChartMetric x q)⁻¹
  let C : Matrix (Fin l) (Fin l) ℝ := fun b j => linkChristoffel x p a b j
  let X := linkChartVector x
  let R := ⟪(x p).val, v⟫_ℝ
  let β (q : Vec l) (j : Fin l) := ⟪X j q, v⟫_ℝ
  let B (j : Fin l) := ⟪linkSecondFormCoordChart x a j p, σ⟫_ℝ
  let H' : Matrix (Fin l) (Fin l) ℝ := fun j k => chartPartial a (fun q => H q j k) p
  let β' (j : Fin l) := chartPartial a (fun q => β q j) p
  let T' (j : Fin l) := chartPartial a (fun q => linkTangentCoeff x q v j) p
  let e : Fin l → ℝ := Pi.single a 1
  have hX (j : Fin l) : DifferentiableAt ℝ (X j) p :=
    (A.contDiffAt_linkChartVector hp 1 j).differentiableAt (by norm_num)
  have hH (j k : Fin l) : DifferentiableAt ℝ (fun q => H q j k) p :=
    (A.contDiffAt_chartMetric_inv hp 1 j k).differentiableAt (by norm_num)
  have hβ (j : Fin l) : DifferentiableAt ℝ (fun q => β q j) p :=
    (hX j).inner ℝ (differentiableAt_const v)
  have he (j : Fin l) : (g *ᵥ e) j = g a j := by
    rw [show g *ᵥ e = fun j => g j a from Matrix.mulVec_single_one g a]
    exact real_inner_comm _ _
  have hDβ : β' = C *ᵥ β p + B - R • (g *ᵥ e) := by
    funext j
    change fderiv ℝ (fun q => ⟪X j q, v⟫_ℝ) p (EuclideanSpace.single a 1) =
      (∑ k, C j k * β p k) + B j - R * (g *ᵥ e) j
    rw [fderiv_inner_apply ℝ (hX j) (differentiableAt_const v), fderiv_const_apply,
      zero_apply, inner_zero_right, zero_add, he]
    change ⟪chartPartial a (X j) p, v⟫_ℝ = _
    rw [A.chartPartial_linkChartVector_eq hsphere hp a j, inner_add_left, inner_add_left,
      real_inner_smul_left, sum_inner]
    have hB : ⟪linkSecondFormCoordChart x a j p, v⟫_ℝ = B j :=
      (sphericalNormalFiber Γ (x p)).inner_starProjection_left_eq_right _ _
        |>.trans (by
          change ⟪chartPartial a (X j) p, σ⟫_ℝ = _
          unfold B linkSecondFormCoordChart
          rw [(sphericalNormalFiber Γ (x p)).inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)])
    simp only [real_inner_smul_left, neg_mul]
    change ⟪linkSecondFormCoordChart x a j p, v⟫_ℝ + -(g a j * R) +
      (∑ k, C j k * β p k) = (∑ k, C j k * β p k) + B j - R * g a j
    rw [hB]
    ring
  have hDT : T' = H p *ᵥ β' + H' *ᵥ β p := by
    funext j
    change chartPartial a (fun q => ∑ k, H q j k * β q k) p =
      (∑ k, H p j k * β' k) + ∑ k, H' j k * β p k
    rw [chartPartial_sum (f := fun k q => H q j k * β q k)
      (fun k => (hH j k).mul (hβ k)) a, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => chartPartial_smul (hβ k) (hH j k) a
  have hInv : H' = -(H p * C + Cᵀ * H p) := A.chartPartial_inverse_metric hp a
  have hg : H p * g = 1 := Matrix.nonsing_inv_mul g (A.posDef_chartMetric hp).det_pos.ne'.isUnit
  have h : T' + Cᵀ *ᵥ (H p *ᵥ β p) = H p *ᵥ B - R • e := by
    simp only [hDT, hDβ, hInv, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.neg_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, hg, Matrix.one_mulVec]
    abel
  exact congrFun h b

end

end Schauder
