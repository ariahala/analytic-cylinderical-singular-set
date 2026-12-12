import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularRelativeFrameHessian
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiLaplacianComparison
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMetricVariation
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-! # The angular normal index density of the model cone -/

namespace Schauder.Analyticity

open scoped InnerProductSpace
open private sum_inner_chart_normalProjection_deriv_eq_frame from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyJacobiLaplacianComparison
open private LinkAtlas.inner_chartPartial_normal_chartVector_eq_neg_secondForm from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMetricVariation

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- An affine normal variation of the angular differential has relative area
Hessian equal to the connection energy less the squared shape operator. -/
theorem hasDerivAt_deriv_modelAngularNormalArea (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let x := A.param i
    let U := fun q => (u.val (x q)).val
    let X := fun a => linkChartVector x a p.val
    let D := fun a => chartPartial a U p.val
    let P := (sphericalNormalFiber Γ (x p.val)).starProjection
    let g := linkChartMetric x p.val
    HasDerivAt (deriv (fun t : ℝ =>
      Real.sqrt (Matrix.gram ℝ (fun a => X a+t • D a)).det / Real.sqrt g.det))
      ((g⁻¹ * Matrix.gram ℝ (fun a => P (D a))).trace -
        ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ ^ 2) 0 := by
  classical
  intro x U X D P g
  let B : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪linkSecondFormCoord A i p a b, U p.val⟫_ℝ
  let V := ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i p a b, U p.val⟫_ℝ ^ 2
  let K : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪X a,D b⟫_ℝ + ⟪D a,X b⟫_ℝ
  have hb (a b : Fin l) : B a b = B b a := by
    change ⟪linkSecondFormCoordChart x a b p.val,_⟫_ℝ = ⟪linkSecondFormCoordChart x b a p.val,_⟫_ℝ
    unfold linkSecondFormCoordChart
    rw [A.chartPartial_linkChartVector_symm p.property a b]
  have hK : K = (-2 : ℝ) • B := by
    ext a b
    have hpair (j k : Fin l) : ⟪D j,X k⟫_ℝ = -B j k := by
      exact (LinkAtlas.inner_chartPartial_normal_chartVector_eq_neg_secondForm A u p.property j k).trans
        (congrArg Neg.neg (real_inner_comm _ _))
    change ⟪X a,D b⟫_ℝ + ⟪D a,X b⟫_ℝ = -2 * B a b
    rw [show ⟪X a,D b⟫_ℝ = ⟪D b,X a⟫_ℝ from real_inner_comm _ _,hpair,hpair,hb b a]
    ring
  have htrace : (g⁻¹ * B).trace = 0 := by
    have hm := A.linkMeanCurvatureTrace_eq_coord i p
    rw [hmin.2.2 i p] at hm
    have h := congrArg (fun w : Vec d => ⟪w,U p.val⟫_ℝ) hm.symm
    change (∑ a, ∑ b, g⁻¹ a b * B b a) = 0
    calc
      _ = ∑ a, ∑ b, g⁻¹ a b * B a b := Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hb b a)
      _ = 0 := by
        simpa only [B,g, x,linkSecondFormCoord,linkSecondFormCoordChart,
          Submodule.coe_orthogonalProjectionOnto_apply,sum_inner,real_inner_smul_left,inner_zero_left] using h
  have hsquare : ((g⁻¹ * B) * (g⁻¹ * B)).trace = V := by
    rw [← Matrix.mul_assoc]
    change (∑ a, ∑ b, (g⁻¹ * B * g⁻¹) a b * B b a) = V
    calc
      _ = ∑ a, ∑ b, (g⁻¹ * B * g⁻¹) a b * B a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hb b a)
      _ = V := by simpa only [V, pow_two] using sum_inverseMetric_mul_secondForm_eq_frame A i p (U p.val) (U p.val)
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using hmin.2.1 θ.property
  let pr := fun q => (sphericalNormalFiber Γ (x q)).starProjection
  let T := fun a : Fin l => (fderiv ℝ pr p.val (EuclideanSpace.single a 1)) (U p.val)
  have hpr : DifferentiableAt ℝ pr p.val :=
    (A.contDiffAt_sphericalNormalProjection hsphere p.property 1).differentiableAt (by decide)
  have hU : DifferentiableAt ℝ U p.val :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds p.property)).differentiableAt (by decide)
  have hsplit (a : Fin l) : D a = T a + P (D a) :=
    fderiv_fixed_projection hpr hU (fun q => Submodule.starProjection_eq_self_iff.mpr (u.val _).property) _
  have horth (a b : Fin l) : ⟪P (D a),T b⟫_ℝ = 0 := by
    have he : T b = D b-P (D b) := eq_sub_of_add_eq (hsplit b).symm
    rw [he]
    exact (Submodule.sub_starProjection_mem_orthogonal (K := sphericalNormalFiber Γ (x p.val)) (D b))
      _ (Submodule.starProjection_apply_mem _ _)
  have hgram : Matrix.gram ℝ D = Matrix.gram ℝ (fun a => P (D a)) + Matrix.gram ℝ T := by
    ext a b
    change ⟪D a,D b⟫_ℝ = ⟪P (D a),P (D b)⟫_ℝ + ⟪T a,T b⟫_ℝ
    conv_lhs => rw [hsplit a,hsplit b]
    simp only [inner_add_left, inner_add_right, horth,
      show ∀ j k, ⟪T j,P (D k)⟫_ℝ = 0 from fun j k => (real_inner_comm _ _).trans (horth k j)]
    ring
  have htan : (g⁻¹ * Matrix.gram ℝ T).trace = V := by
    have h := sum_inner_chart_normalProjection_deriv_eq_frame A hsphere i p (u.val _) (u.val _)
    change (∑ I : Fin 2 → Fin l, g⁻¹ (I 0) (I 1) * ⟪T (I 1),T (I 0)⟫_ℝ) = _ at h
    calc
      _ = ∑ ab : Fin l × Fin l, g⁻¹ ab.1 ab.2 * ⟪T ab.2,T ab.1⟫_ℝ := (Fintype.sum_prod_type _).symm
      _ = ∑ I : Fin 2 → Fin l, g⁻¹ (I 0) (I 1) * ⟪T (I 1),T (I 0)⟫_ℝ :=
        (Fintype.sum_equiv (finTwoArrowEquiv (Fin l)) _ _ (fun _ => rfl)).symm
      _ = V := by simpa only [V,pow_two] using h
  have hbase : Matrix.gram ℝ X = g := rfl
  have hh := hasDerivAt_deriv_relativeAffineFrameArea X D (A.posDef_chartMetric p.property).det_pos
  change HasDerivAt _ ((g⁻¹ * K).trace ^ 2/4 + (g⁻¹ * Matrix.gram ℝ D).trace -
    ((g⁻¹ * K) * (g⁻¹ * K)).trace/2) 0 at hh
  apply hh.congr_deriv
  rw [hK,hgram,Matrix.mul_add,Matrix.trace_add,htan]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, htrace,hsquare]
  dsimp only [V]
  ring

/-- Contracting the projected angular derivative against the inverse chart
metric is the squared norm of the first normal jet in the ambient Parseval frame. -/
theorem modelHigh_covariantGram_trace_eq_frame (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) (i : Fin A.count) (p : (A.param i).source) :
    let U := fun q => (u.val (A.param i q)).val
    let P := (sphericalNormalFiber Γ (A.param i p.val)).starProjection
    let g := linkChartMetric (A.param i) p.val
    (g⁻¹ * Matrix.gram ℝ (fun a => P (chartPartial a U p.val))).trace =
      ∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p.val‖^2 := by
  intro U P g
  let z := fun a => P (chartPartial a U p.val)
  have hl : (∑ a : Fin 1 → Fin d, ‖linkFrameJet (A.param i) u.val 1 a p.val‖^2) =
      ∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p.val‖^2 := by
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun a => ?_
    exact congrArg (fun b : Fin 1 → Fin d => ‖linkFrameJet (A.param i) u.val 1 b p.val‖^2)
      (funext fun j => congrArg a (Subsingleton.elim j 0))
  rw [← hl,A.sum_norm_sq_linkFrameJet p.property u.val 1]
  simp only [Fin.prod_univ_one,linkChartJet_one_eq]
  change (∑ a, ∑ b, g⁻¹ a b * ⟪z b,z a⟫_ℝ) =
    ∑ I : Fin 1 → Fin l, ∑ J : Fin 1 → Fin l, g⁻¹ (I 0) (J 0) * ⟪z (I 0),z (J 0)⟫_ℝ
  symm
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l)) _ _ fun a => ?_
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin l)) _ _ fun b => ?_
  exact congrArg (_ * ·) (real_inner_comm _ _)

end Schauder.Analyticity
