import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth
import Schauder.Geometry.Link.Charts.LinkMetricTrace
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Ambient decomposition and differentiation in a spherical link chart. -/

namespace Schauder

open Filter
open scoped ContDiff InnerProductSpace Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The tangent coordinates of an ambient vector, obtained using the inverse
metric of the link chart. -/
def linkTangentCoeff (x : Vec l → Γ) (p : Vec l) (v : Vec d) (b : Fin l) : ℝ :=
  ∑ j : Fin l, (linkChartMetric x p)⁻¹ b j * ⟪linkChartVector x j p, v⟫_ℝ

/-- The spherical second fundamental form along a chart, with both input
slots in the coordinate basis. -/
def linkSecondFormCoordChart (x : Vec l → Γ) (a b : Fin l) (p : Vec l) : Vec d :=
  (sphericalNormalFiber Γ (x p)).starProjection (chartPartial a (linkChartVector x b) p)

theorem LinkAtlas.contDiffAt_linkChartVector (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (a : Fin l) : ContDiffAt ℝ m (linkChartVector (A.param i) a) p :=
  (((A.smooth_param i (m + 1)).contDiffAt ((A.param i).open_source.mem_nhds hp)).fderiv_right
    (m := m) (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const

theorem LinkAtlas.contDiffAt_linkSecondFormCoordChart (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (m : ℕ) (a b : Fin l) :
    ContDiffAt ℝ m (linkSecondFormCoordChart (A.param i) a b) p :=
  (A.contDiffAt_sphericalNormalProjection hsphere hp m).clm_apply
    (((A.contDiffAt_linkChartVector hp (m + 1) b).fderiv_right (m := m)
      (by exact_mod_cast le_rfl)).clm_apply contDiffAt_const)

theorem LinkAtlas.contDiffAt_linkTangentCoeff (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (m : ℕ) (v : Vec d) (b : Fin l) :
    ContDiffAt ℝ m (fun q => linkTangentCoeff (A.param i) q v b) p :=
  ContDiffAt.sum fun j _ =>
    (A.contDiffAt_chartMetric_inv hp m b j).mul
      ((A.contDiffAt_linkChartVector hp m j).inner ℝ contDiffAt_const)

theorem chartPartial_congr_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : Vec l → F} {p : Vec l} (h : f =ᶠ[𝓝 p] g) (a : Fin l) :
    chartPartial a f p = chartPartial a g p :=
  congrArg (fun L : Vec l →L[ℝ] F => L (EuclideanSpace.single a 1)) h.fderiv_eq

theorem chartPartial_sum {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]
    {f : ι → Vec l → F} {p : Vec l} (hf : ∀ j, DifferentiableAt ℝ (f j) p) (a : Fin l) :
    chartPartial a (fun q => ∑ j, f j q) p = ∑ j, chartPartial a (f j) p := by
  simp only [chartPartial, fderiv_fun_sum (fun j _ => hf j), sum_apply]

theorem chartPartial_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec l → F} {g : Vec l → ℝ} {p : Vec l}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : Fin l) :
    chartPartial a (fun q => g q • f q) p =
      g p • chartPartial a f p + chartPartial a g p • f p := by
  rw [chartPartial, fderiv_fun_smul hg hf]
  rfl

theorem chartPartial_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec l → F} {p : Vec l} (hf : ContDiffAt ℝ 2 f p) (a b : Fin l) :
    chartPartial a (chartPartial b f) p = chartPartial b (chartPartial a f) p := by
  let e (j : Fin l) : Vec l := EuclideanSpace.single j 1
  have hD : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have h (j k : Fin l) : chartPartial j (chartPartial k f) p =
      fderiv ℝ (fderiv ℝ f) p (e j) (e k) := by
    exact congrArg (fun L : Vec l →L[ℝ] F => L (e j))
      ((ContinuousLinearMap.apply ℝ F (e k)).fderiv_comp_left hD)
  rw [h, h]
  exact (hf.isSymmSndFDerivAt (by simp [minSmoothness_of_isRCLikeNormedField])).eq _ _

theorem LinkAtlas.linkChartVector_mem_tangent (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l) :
    linkChartVector (A.param i) a p ∈ linkTangentFiber Γ (A.param i p) := by
  rw [A.linkTangentFiber_eq_range_chartDerivative hp]
  exact ⟨EuclideanSpace.single a 1, rfl⟩

theorem sphericalNormalFiber_eq_orthogonal_radial_tangent (θ : Γ) :
    sphericalNormalFiber Γ θ = ((ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ)ᗮ := by
  rw [sphericalNormalFiber, Submodule.span_insert, linkTangentFiber]

theorem sphericalNormalProjection_radial (θ : Γ) :
    (sphericalNormalFiber Γ θ).starProjection θ.val = 0 := by
  rw [sphericalNormalFiber_eq_orthogonal_radial_tangent, Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal _
    (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _))

theorem LinkAtlas.sphericalNormalProjection_linkChartVector (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin l) :
    (sphericalNormalFiber Γ (A.param i p)).starProjection (linkChartVector (A.param i) a p) = 0 := by
  rw [sphericalNormalFiber_eq_orthogonal_radial_tangent, Submodule.starProjection_apply_eq_zero_iff]
  exact Submodule.le_orthogonal_orthogonal _ (Submodule.mem_sup_right
    (A.linkChartVector_mem_tangent hp a))

theorem LinkAtlas.sum_metric_mul_linkTangentCoeff (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (v : Vec d) (a : Fin l) :
    ∑ b, linkChartMetric (A.param i) p a b * linkTangentCoeff (A.param i) p v b =
      ⟪linkChartVector (A.param i) a p, v⟫_ℝ := by
  let g := linkChartMetric (A.param i) p
  let B (j : Fin l) := ⟪linkChartVector (A.param i) j p, v⟫_ℝ
  change (g *ᵥ (g⁻¹ *ᵥ B)) a = B a
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv g (A.posDef_chartMetric hp).det_pos.ne'.isUnit,
    Matrix.one_mulVec]

/-- The orthogonal decomposition into spherical normal, radial and tangent
components, expressed in the chart tangent basis. -/
theorem LinkAtlas.ambient_eq_normal_add_radial_add_tangent (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (v : Vec d) :
    let x := A.param i
    v = (sphericalNormalFiber Γ (x p)).starProjection v + ⟪(x p).val, v⟫_ℝ • (x p).val +
      ∑ b : Fin l, linkTangentCoeff x p v b • linkChartVector x b p := by
  intro x
  let θ := x p
  let X (b : Fin l) := linkChartVector x b p
  let W := (ℝ ∙ θ.val) ⊔ linkTangentFiber Γ θ
  let T := ∑ b : Fin l, linkTangentCoeff x p v b • X b
  let R := ⟪θ.val, v⟫_ℝ • θ.val
  have hrad (b : Fin l) : ⟪θ.val, X b⟫_ℝ = 0 :=
    A.inner_chartDerivative_radial_eq_zero hsphere hp (EuclideanSpace.single b 1)
  have hR : R ∈ ℝ ∙ θ.val := Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  have hT : T ∈ linkTangentFiber Γ θ :=
    Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ (A.linkChartVector_mem_tangent hp b)
  have htangent (a : Fin l) : ⟪X a, v - (R + T)⟫_ℝ = 0 := by
    have hT' : ⟪X a, T⟫_ℝ = ⟪X a, v⟫_ℝ := by
      simp only [T, inner_sum, real_inner_smul_right, mul_comm (linkTangentCoeff x p v _)]
      exact A.sum_metric_mul_linkTangentCoeff hp v a
    rw [inner_sub_right, inner_add_right, hT', real_inner_smul_right,
      show ⟪X a, θ.val⟫_ℝ = 0 from (real_inner_comm θ.val (X a)).trans (hrad a), mul_zero, zero_add, sub_self]
  have hradial : ⟪θ.val, v - (R + T)⟫_ℝ = 0 := by
    have hr : ⟪θ.val, θ.val⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hsphere θ, one_pow]
    simp only [R, T, inner_sub_right, inner_add_right, real_inner_smul_right, hr, hrad, mul_one,
      inner_sum, mul_zero, Finset.sum_const_zero, add_zero, sub_self]
  have hN : v - (R + T) ∈ Wᗮ := by
    change ∀ w ∈ W, ⟪w, v - (R + T)⟫_ℝ = 0
    intro w hw
    obtain ⟨r, hr, t, ht, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hr
    rw [inner_add_left, real_inner_smul_left, hradial, mul_zero, zero_add]
    change t ∈ linkTangentFiber Γ (A.param i p) at ht
    rw [A.linkTangentFiber_eq_range_chartDerivative hp] at ht
    obtain ⟨a, rfl⟩ := ht
    let e := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
    have ha : (∑ b : Fin l, e.repr a b • EuclideanSpace.single b 1) = a := by
      simpa only [e, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using e.sum_repr a
    change ⟪fderiv ℝ (fun q => (x q).val) p a, v - (R + T)⟫_ℝ = 0
    rw [← ha, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_smul, real_inner_smul_left, show fderiv ℝ (fun q => (x q).val) p
      (EuclideanSpace.single b 1) = X b from rfl, htangent, mul_zero]
  have hproj : v - (R + T) = Wᗮ.starProjection v := by
    symm
    apply Submodule.eq_starProjection_of_mem_orthogonal hN
    rw [show v - (v - (R + T)) = R + T by abel]
    exact Submodule.le_orthogonal_orthogonal _ (Submodule.add_mem _ (Submodule.mem_sup_left hR)
      (Submodule.mem_sup_right hT))
  rw [sphericalNormalFiber_eq_orthogonal_radial_tangent]
  change v = Wᗮ.starProjection v + R + T
  rw [← hproj]
  abel

end

end Schauder
