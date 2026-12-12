import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazzi
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Charts.MinimalLink

/-! The contraction of the Codazzi identity for minimal spherical links. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private def contractSecondForm (Q : Matrix (Fin l) (Fin l) ℝ)
    (B : Fin l → Fin l → Vec d) : Vec d :=
  ∑ b : Fin l, ∑ c : Fin l, Q b c • B b c

private theorem contractSecondForm_connection (H C : Matrix (Fin l) (Fin l) ℝ)
    (B : Fin l → Fin l → Vec d) :
    contractSecondForm (H * C + Cᵀ * H) B =
      contractSecondForm H (fun b c =>
        (∑ j, C b j • B j c) + ∑ j, C c j • B b j) := by
  have h₁ :
      (∑ b, ∑ c, ∑ j, (H b j * C j c) • B b c) =
        ∑ b, ∑ c, ∑ j, (H b c * C c j) • B b j :=
    Finset.sum_congr rfl fun b _ => Finset.sum_comm
  have h₂ :
      (∑ b, ∑ c, ∑ j, (C j b * H j c) • B b c) =
        ∑ b, ∑ c, ∑ j, (H b c * C b j) • B j c := calc
    _ = ∑ c, ∑ b, ∑ j, (C j b * H j c) • B b c := Finset.sum_comm
    _ = ∑ c, ∑ j, ∑ b, (C j b * H j c) • B b c :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ j, (H b c * C b j) • B j c :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => congrArg (· • _) (mul_comm _ _)
    _ = _ := Finset.sum_comm
  simp only [contractSecondForm, Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    add_smul, Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_add, smul_smul]
  rw [h₁, h₂, add_comm]

theorem LinkAtlas.linkMeanCurvatureTrace_eq_coord (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : (A.param i).source) :
    linkMeanCurvatureTrace A i p =
      ∑ b : Fin l, ∑ c : Fin l, (linkChartMetric (A.param i) p.val)⁻¹ b c •
        linkSecondFormCoordChart (A.param i) b c p.val := by
  unfold linkMeanCurvatureTrace linkSecondFormFrame
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← Finset.sum_smul, A.sum_projectedChartCoeff_mul p.property]
  rfl

/-- Minimality makes the metric contraction of the covariant derivative
of the second fundamental form vanish. -/
theorem LinkAtlas.trace_linkSecondFormCoordDerivative_eq_zero_of_minimal
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (c : Fin l) :
    let x := A.param i
    ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
      linkSecondFormCoordDerivative x p a b c = 0 := by
  intro x
  let H (q : Vec l) := (linkChartMetric x q)⁻¹
  let C : Matrix (Fin l) (Fin l) ℝ := fun a j => linkChristoffel x p c a j
  let B (a b : Fin l) (q : Vec l) := linkSecondFormCoordChart x a b q
  let P := (sphericalNormalFiber Γ (x p)).starProjection
  have hH (a b : Fin l) : DifferentiableAt ℝ (fun q => H q a b) p :=
    (A.contDiffAt_chartMetric_inv hp 1 a b).differentiableAt (by norm_num)
  have hB (a b : Fin l) : DifferentiableAt ℝ (B a b) p :=
    (A.contDiffAt_linkSecondFormCoordChart hsphere hp 1 a b).differentiableAt (by norm_num)
  have hfix (a b : Fin l) : P (B a b p) = B a b p :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
  have hzero : (fun q => ∑ a : Fin l, ∑ b : Fin l, H q a b • B a b q) =ᶠ[𝓝 p]
      fun _ => (0 : Vec d) := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    rw [← A.linkMeanCurvatureTrace_eq_coord i ⟨q, hq⟩]
    exact hmin.2.2 i ⟨q, hq⟩
  have hD := chartPartial_congr_eventuallyEq hzero c
  rw [chartPartial_sum (f := fun a q => ∑ b, H q a b • B a b q)
    (fun a => (HasFDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((hH a b).smul (hB a b)).hasFDerivAt).differentiableAt) c] at hD
  have hd₁ (a : Fin l) : chartPartial c (fun q => ∑ b, H q a b • B a b q) p =
      ∑ b, chartPartial c (fun q => H q a b • B a b q) p :=
    chartPartial_sum (fun b => (hH a b).smul (hB a b)) c
  simp only [hd₁, chartPartial_smul (hB _ _) (hH _ _) c] at hD
  have hD₀ : chartPartial c (fun _ : Vec l => (0 : Vec d)) p = 0 := by
    rw [chartPartial, fderiv_const_apply, zero_apply]
  rw [hD₀] at hD
  have hPd := congrArg P hD
  have hInv : (fun a b => chartPartial c (fun q => H q a b) p) =
      -(H p * C + Cᵀ * H p) := A.chartPartial_inverse_metric hp c
  have hCoeff (a b : Fin l) : chartPartial c (fun q => H q a b) p =
      -((H p * C + Cᵀ * H p) a b) :=
    congrFun (congrFun hInv a) b
  have hBd (a b : Fin l) : B a b p = B b a p := by
    unfold B linkSecondFormCoordChart
    rw [A.chartPartial_linkChartVector_symm hp a b]
  have hTrace (a b : Fin l) :
      linkSecondFormCoordDerivative x p a b c =
        P (chartPartial c (B a b) p) -
          ((∑ j, C a j • B j b p) + ∑ j, C b j • B a j p) := by
    rw [A.linkSecondFormCoordDerivative_symm hsphere hp a b c]
    have hswap : B a c =ᶠ[𝓝 p] B c a := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      unfold B linkSecondFormCoordChart
      rw [A.chartPartial_linkChartVector_symm hq a c]
    -- Use Codazzi in the first two slots after interchanging the second form slots.
    have hswap' : linkSecondFormCoordDerivative x p b a c =
        linkSecondFormCoordDerivative x p b c a := by
      unfold linkSecondFormCoordDerivative
      change P (chartPartial b (B a c) p) - (∑ j, linkChristoffel x p b a j • B j c p) -
        (∑ j, linkChristoffel x p b c j • B a j p) =
        P (chartPartial b (B c a) p) - (∑ j, linkChristoffel x p b c j • B j a p) -
        (∑ j, linkChristoffel x p b a j • B c j p)
      rw [chartPartial_congr_eventuallyEq hswap b]
      have h₁ : (∑ j, linkChristoffel x p b a j • B j c p) =
          ∑ j, linkChristoffel x p b a j • B c j p :=
        Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hBd j c)
      have h₂ : (∑ j, linkChristoffel x p b c j • B a j p) =
          ∑ j, linkChristoffel x p b c j • B j a p :=
        Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hBd a j)
      rw [h₁, h₂]
      abel
    change linkSecondFormCoordDerivative x p b a c = _
    rw [hswap', A.linkSecondFormCoordDerivative_symm hsphere hp b c a]
    unfold linkSecondFormCoordDerivative
    change P (chartPartial c (B b a) p) - (∑ j, C b j • B j a p) -
      (∑ j, C a j • B b j p) = _
    have hab : B b a =ᶠ[𝓝 p] B a b := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      unfold B linkSecondFormCoordChart
      rw [A.chartPartial_linkChartVector_symm hq b a]
    rw [chartPartial_congr_eventuallyEq hab c]
    have h₁ : (∑ j, C b j • B j a p) = ∑ j, C b j • B a j p :=
      Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hBd j a)
    have h₂ : (∑ j, C a j • B b j p) = ∑ j, C a j • B j b p :=
      Finset.sum_congr rfl fun j _ => congrArg (_ • ·) (hBd b j)
    rw [h₁, h₂]
    abel
  simp only [map_sum, map_add, map_smul, map_neg, hfix, hCoeff, neg_smul, Finset.sum_add_distrib,
    Finset.sum_neg_distrib, map_zero] at hPd
  simp only [hTrace, smul_sub, Finset.sum_sub_distrib]
  change contractSecondForm (H p) (fun a b => P (chartPartial c (B a b) p)) -
    contractSecondForm (H p) (fun a b => (∑ j, C a j • B j b p) + ∑ j, C b j • B a j p) = 0
  rw [← contractSecondForm_connection]
  change contractSecondForm (H p) (fun a b => P (chartPartial c (B a b) p)) +
    -contractSecondForm (H p * C + Cᵀ * H p) (fun a b => B a b p) = 0 at hPd
  rw [sub_eq_add_neg]
  exact hPd

end

end Schauder
