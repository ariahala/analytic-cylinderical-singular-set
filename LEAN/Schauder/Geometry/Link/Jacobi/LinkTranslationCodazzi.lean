import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! The coordinate Codazzi identity and differentiation of the link metric. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.chartPartial_linkChartVector_symm (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    chartPartial a (linkChartVector (A.param i) b) p =
      chartPartial b (linkChartVector (A.param i) a) p :=
  chartPartial_comm ((A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)) a b

/-- The ambient coordinate Hessian splits into the spherical second form,
the sphere's radial second form, and the tangential Christoffel terms. -/
theorem LinkAtlas.chartPartial_linkChartVector_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b : Fin l) :
    let x := A.param i
    chartPartial a (linkChartVector x b) p =
      linkSecondFormCoordChart x a b p + (-linkChartMetric x p a b) • (x p).val +
        ∑ j : Fin l, linkChristoffel x p a b j • linkChartVector x j p := by
  intro x
  let f (q : Vec l) := (x q).val
  let X := linkChartVector x
  have hrad : ⟪f p, chartPartial a (X b) p⟫_ℝ = -linkChartMetric x p a b := by
    have hzero : (fun q => ⟪f q, X b q⟫_ℝ) =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact A.inner_chartDerivative_radial_eq_zero hsphere hq (EuclideanSpace.single b 1)
    have hf : DifferentiableAt ℝ f p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
    have hX : DifferentiableAt ℝ (X b) p :=
      (A.contDiffAt_linkChartVector hp 1 b).differentiableAt (by norm_num)
    have hh := chartPartial_congr_eventuallyEq hzero a
    change fderiv ℝ (fun q => ⟪f q, X b q⟫_ℝ) p (EuclideanSpace.single a 1) =
      fderiv ℝ (fun _ : Vec l => (0 : ℝ)) p (EuclideanSpace.single a 1) at hh
    rw [fderiv_inner_apply ℝ hf hX, fderiv_const_apply, zero_apply] at hh
    exact eq_neg_of_add_eq_zero_left hh
  have hΓ (j : Fin l) :
      linkTangentCoeff x p (chartPartial a (X b) p) j = linkChristoffel x p a b j :=
    Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (real_inner_comm _ _)
  have h := A.ambient_eq_normal_add_radial_add_tangent hsphere hp (chartPartial a (X b) p)
  change chartPartial a (X b) p =
    linkSecondFormCoordChart x a b p + ⟪f p, chartPartial a (X b) p⟫_ℝ • f p +
      ∑ j, linkTangentCoeff x p (chartPartial a (X b) p) j • X j p at h
  simp only [hrad, hΓ] at h
  exact h

/-- The lower Christoffel slots are symmetric. -/
theorem LinkAtlas.linkChristoffel_symm (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a b j : Fin l) :
    linkChristoffel (A.param i) p a b j = linkChristoffel (A.param i) p b a j := by
  unfold linkChristoffel
  rw [A.chartPartial_linkChartVector_symm hp a b]

theorem LinkAtlas.contDiffAt_linkChristoffel (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (a b j : Fin l) :
    ContDiffAt ℝ m (fun q => linkChristoffel (A.param i) q a b j) p := by
  refine ContDiffAt.sum fun k _ => (A.contDiffAt_chartMetric_inv hp m j k).mul ?_
  exact (((A.contDiffAt_linkChartVector hp (m + 1) b).fderiv_right (m := m)
      (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const).inner ℝ
    (A.contDiffAt_linkChartVector hp m k)

private theorem normalProjection_chartPartial_linkSecondForm (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b c : Fin l) :
    let x := A.param i
    let P := (sphericalNormalFiber Γ (x p)).starProjection
    P (chartPartial a (linkSecondFormCoordChart x b c) p) =
      P (chartPartial a (chartPartial b (linkChartVector x c)) p) -
        ∑ j : Fin l, linkChristoffel x p b c j • linkSecondFormCoordChart x a j p := by
  intro x P
  let f (q : Vec l) := (x q).val
  let X := linkChartVector x
  let K (q : Vec l) : ℝ := -linkChartMetric x q b c
  let C (j : Fin l) (q : Vec l) : ℝ := linkChristoffel x q b c j
  let B := linkSecondFormCoordChart x
  let T (q : Vec l) := ∑ j, C j q • X j q
  have hX (j : Fin l) : DifferentiableAt ℝ (X j) p :=
    (A.contDiffAt_linkChartVector hp 1 j).differentiableAt (by norm_num)
  have hK : DifferentiableAt ℝ K p := ((hX b).inner ℝ (hX c)).neg
  have hC (j : Fin l) : DifferentiableAt ℝ (C j) p :=
    (A.contDiffAt_linkChristoffel hp 1 b c j).differentiableAt (by norm_num)
  have hT : DifferentiableAt ℝ T p :=
    (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hC j).smul (hX j)).hasFDerivAt).differentiableAt
  have hf : DifferentiableAt ℝ f p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt (by norm_num)
  have hB : DifferentiableAt ℝ (B b c) p :=
    (A.contDiffAt_linkSecondFormCoordChart hsphere hp 1 b c).differentiableAt (by norm_num)
  have heq : chartPartial b (X c) =ᶠ[𝓝 p] fun q => B b c q + K q • f q + T q := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    exact A.chartPartial_linkChartVector_eq hsphere hq b c
  have hrad : P (chartPartial a (fun q => K q • f q) p) = 0 := by
    rw [chartPartial_smul hf hK a, map_add, map_smul, map_smul]
    change K p • P (X a p) + chartPartial a K p • P (f p) = 0
    rw [show P (X a p) = 0 from A.sphericalNormalProjection_linkChartVector hp a,
      show P (f p) = 0 from sphericalNormalProjection_radial _, smul_zero, smul_zero, add_zero]
  have htan : P (chartPartial a T p) = ∑ j, C j p • B a j p := by
    rw [show chartPartial a T p = ∑ j, chartPartial a (fun q => C j q • X j q) p from
      chartPartial_sum (fun j => (hC j).smul (hX j)) a, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [chartPartial_smul (hX j) (hC j) a, map_add, map_smul, map_smul,
      show P (X j p) = 0 from A.sphericalNormalProjection_linkChartVector hp j,
      smul_zero, add_zero]
    rfl
  have hd := chartPartial_congr_eventuallyEq heq a
  have hadd : chartPartial a (fun q => B b c q + K q • f q + T q) p =
      chartPartial a (B b c) p + chartPartial a (fun q => K q • f q) p + chartPartial a T p := by
    unfold chartPartial
    have hR : DifferentiableAt ℝ (fun q => K q • f q) p := hK.smul hf
    have hS : DifferentiableAt ℝ (fun q => B b c q + K q • f q) p := hB.add hR
    rw [fderiv_fun_add hS hT, fderiv_fun_add hB hR]
    rfl
  change P (chartPartial a (B b c) p) =
    P (chartPartial a (chartPartial b (X c)) p) - ∑ j, C j p • B a j p
  rw [hd, hadd, map_add, map_add, hrad, htan, add_zero, add_sub_cancel_right]

/-- The covariant derivative of the second fundamental form in a link chart. -/
def linkSecondFormCoordDerivative (x : Vec l → Γ) (p : Vec l) (a b c : Fin l) : Vec d :=
  (sphericalNormalFiber Γ (x p)).starProjection (chartPartial a (linkSecondFormCoordChart x b c) p) -
    ∑ j : Fin l, linkChristoffel x p a b j • linkSecondFormCoordChart x j c p -
    ∑ j : Fin l, linkChristoffel x p a c j • linkSecondFormCoordChart x b j p

/-- The covariant derivative is symmetric in the first two slots. -/
theorem LinkAtlas.linkSecondFormCoordDerivative_symm (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (a b c : Fin l) :
    linkSecondFormCoordDerivative (A.param i) p a b c =
      linkSecondFormCoordDerivative (A.param i) p b a c := by
  unfold linkSecondFormCoordDerivative
  rw [normalProjection_chartPartial_linkSecondForm A hsphere hp a b c,
    normalProjection_chartPartial_linkSecondForm A hsphere hp b a c,
    chartPartial_comm (A.contDiffAt_linkChartVector hp 2 c) a b]
  simp only [A.linkChristoffel_symm hp a b]
  abel

private theorem chartPartial_metric (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l) :
    let x := A.param i
    let g := linkChartMetric x p
    let C : Matrix (Fin l) (Fin l) ℝ := fun b j => linkChristoffel x p a b j
    (fun b c => chartPartial a (fun q => linkChartMetric x q b c) p) =
      C * g + g * Cᵀ := by
  intro x g C
  let X := linkChartVector x
  have hX (b : Fin l) : DifferentiableAt ℝ (X b) p :=
    (A.contDiffAt_linkChartVector hp 1 b).differentiableAt (by norm_num)
  have hC (b c : Fin l) : (C * g) b c = ⟪chartPartial a (X b) p, X c p⟫_ℝ := by
    have he (j : Fin l) :
        C b j = linkTangentCoeff x p (chartPartial a (X b) p) j := by
      exact Finset.sum_congr rfl fun k _ => congrArg (_ * ·) (real_inner_comm _ _)
    calc
      _ = ∑ j : Fin l, g c j * linkTangentCoeff x p (chartPartial a (X b) p) j := by
        change (∑ j : Fin l, C b j * g j c) =
          ∑ j : Fin l, g c j * linkTangentCoeff x p (chartPartial a (X b) p) j
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [he, mul_comm]
        exact congrArg (· * _) (real_inner_comm _ _)
      _ = _ := (A.sum_metric_mul_linkTangentCoeff hp _ c).trans (real_inner_comm _ _)
  have hgC (b c : Fin l) : (g * Cᵀ) b c = ⟪X b p, chartPartial a (X c) p⟫_ℝ := by
    calc
      _ = (C * g) c b := by
        change (∑ j : Fin l, g b j * C c j) = ∑ j : Fin l, C c j * g j b
        refine Finset.sum_congr rfl fun j _ => ?_
        change g b j * C c j = C c j * g j b
        rw [mul_comm]
        exact congrArg (_ * ·) (real_inner_comm _ _)
      _ = _ := (hC c b).trans (real_inner_comm _ _)
  funext b c
  change fderiv ℝ (fun q => ⟪X b q, X c q⟫_ℝ) p (EuclideanSpace.single a 1) =
    (C * g) b c + (g * Cᵀ) b c
  rw [fderiv_inner_apply ℝ (hX b) (hX c), hC, hgC, add_comm]
  rfl

theorem LinkAtlas.chartPartial_inverse_metric (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l) :
    let x := A.param i
    let g := linkChartMetric x p
    let C : Matrix (Fin l) (Fin l) ℝ := fun b j => linkChristoffel x p a b j
    (fun b c => chartPartial a (fun q => (linkChartMetric x q)⁻¹ b c) p) =
      -(g⁻¹ * C + Cᵀ * g⁻¹) := by
  intro x g C
  let G : Vec l → Matrix (Fin l) (Fin l) ℝ := linkChartMetric x
  let H (q : Vec l) := (G q)⁻¹
  let G' : Matrix (Fin l) (Fin l) ℝ := fun b c => chartPartial a (fun q => G q b c) p
  let H' : Matrix (Fin l) (Fin l) ℝ := fun b c => chartPartial a (fun q => H q b c) p
  have hG (b c : Fin l) : DifferentiableAt ℝ (fun q => G q b c) p :=
    ((A.contDiffAt_linkChartVector hp 1 b).inner ℝ
      (A.contDiffAt_linkChartVector hp 1 c)).differentiableAt (by norm_num)
  have hH (b c : Fin l) : DifferentiableAt ℝ (fun q => H q b c) p :=
    (A.contDiffAt_chartMetric_inv hp 1 b c).differentiableAt (by norm_num)
  have hid : H' * g + g⁻¹ * G' = 0 := by
    ext b c
    have heq : (fun q => ∑ j, H q b j * G q j c) =ᶠ[𝓝 p]
        fun _ => (1 : Matrix (Fin l) (Fin l) ℝ) b c := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact congrArg (fun M : Matrix (Fin l) (Fin l) ℝ => M b c)
        (Matrix.nonsing_inv_mul (G q) (A.posDef_chartMetric hq).det_pos.ne'.isUnit)
    have h := chartPartial_congr_eventuallyEq heq a
    rw [chartPartial_sum (f := fun j q => H q b j * G q j c)
      (fun j => (hH b j).mul (hG j c)) a] at h
    have hprod (j : Fin l) : chartPartial a (fun q => H q b j * G q j c) p =
        H p b j * G' j c + H' b j * G p j c :=
      chartPartial_smul (hG j c) (hH b j) a
    simp only [hprod, Finset.sum_add_distrib] at h
    change (∑ j, H' b j * G p j c) + (∑ j, H p b j * G' j c) = 0
    change (∑ j, H p b j * G' j c) + (∑ j, H' b j * G p j c) =
      fderiv ℝ (fun _ : Vec l => (1 : Matrix (Fin l) (Fin l) ℝ) b c) p
        (EuclideanSpace.single a 1) at h
    rw [fderiv_const_apply, zero_apply, add_comm] at h
    exact h
  have hR : g * g⁻¹ = 1 := Matrix.mul_nonsing_inv g (A.posDef_chartMetric hp).det_pos.ne'.isUnit
  have hL : g⁻¹ * g = 1 := Matrix.nonsing_inv_mul g (A.posDef_chartMetric hp).det_pos.ne'.isUnit
  have h := congrArg (· * g⁻¹) hid
  rw [add_mul, mul_assoc H' g, hR, mul_one, zero_mul] at h
  change H' = -(g⁻¹ * C + Cᵀ * g⁻¹)
  apply eq_neg_of_add_eq_zero_left
  rw [show G' = C * g + g * Cᵀ from chartPartial_metric A hp a, mul_add, add_mul,
    ← mul_assoc g⁻¹ C g, mul_assoc (g⁻¹ * C) g g⁻¹, hR, mul_one,
    ← mul_assoc g⁻¹ g Cᵀ, hL, one_mul] at h
  exact h

end

end Schauder
