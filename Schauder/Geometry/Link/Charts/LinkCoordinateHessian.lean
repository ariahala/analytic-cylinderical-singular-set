import Schauder.Geometry.Link.Charts.LinkCoordinateFrame
import Schauder.Geometry.Link.Charts.LinkMetricTrace
import Schauder.Geometry.Link.Jacobi.LinkScalarGreen
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Immersion

/-! The scalar covariant Hessian in the coordinates used by the link jets. -/

namespace Schauder

open Bundle Filter Manifold Module TauCeti.Manifold
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The scalar covariant Hessian has the chart Christoffel coefficients used
in `linkChartJet`. -/
theorem LinkAtlas.hessian_coordinateField (A : LinkAtlas l Γ) {u : Γ → ℝ}
    (hu : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 u)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
      ⟨A.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
    let x := A.param i
    hessian (𝓘(ℝ, Vec l)) u (x p) (A.coordinateField i a (x p))
      (A.coordinateField i b (x p)) =
      chartPartial a (chartPartial b (u ∘ x)) p -
        ∑ j : Fin l, linkChristoffel x p a b j * chartPartial j (u ∘ x) p := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let I := 𝓘(ℝ, Vec l)
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace I θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  dsimp only
  let x := A.param i
  let X := A.coordinateField i
  let φ := u ∘ x
  let incl : Γ → Vec d := Subtype.val
  let θ := x p
  have hX (j : Fin l) : MDiffAt (T% (X j)) θ :=
    (A.contMDiffAt_coordinateField (x.map_source hp) j).mdifferentiableAt (by simp)
  let e : Basis (Fin l) ℝ (TangentSpace I θ) :=
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.map ((A.mdifferentiable_param i).mfderiv hp).toLinearEquiv
  have he (j : Fin l) : e j = X j θ := by
    change mfderiv I I (A.param i) p ((EuclideanSpace.basisFun (Fin l) ℝ).toBasis j) =
      A.coordinateField i j ((A.param i) p)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (A.coordinateField_param hp j).symm
  have hφ {q : Vec l} (hq : q ∈ x.source) : ContDiffAt ℝ 2 φ q :=
    contMDiffAt_iff_contDiffAt.mp ((hu (x q)).comp q
      ((A.contMDiffAt_param hq).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤))))
  let ψ (y : Γ) := mvfderiv I u y (X b y)
  have hψ : (ψ ∘ x) =ᶠ[𝓝 p] chartPartial b φ := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    exact A.mvfderiv_coordinateField_param hq b ((hφ hq).differentiableAt (by norm_num))
  have hDψ : DifferentiableAt ℝ (chartPartial b φ) p :=
    (((hφ hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  have hv : mvfderiv I ψ θ (X a θ) = chartPartial a (chartPartial b φ) p := by
    rw [A.mvfderiv_coordinateField_param hp a (hDψ.congr_of_eventuallyEq hψ), chartPartial,
      hψ.fderiv_eq] <;> rfl
  let ambient (y : Γ) := mvfderiv I incl y (X b y)
  have hdx {q : Vec l} (hq : q ∈ x.source) (j : Fin l) :
      mvfderiv I incl (x q) (X j (x q)) = linkChartVector x j q :=
    A.mvfderiv_coordinateField_param hq j
      (((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hq)).differentiableAt (by norm_num))
  have hamb : (ambient ∘ x) =ᶠ[𝓝 p] linkChartVector x b := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq using hdx hq b
  have hDamb : DifferentiableAt ℝ (linkChartVector x b) p :=
    (((((A.smooth_param i 2).contDiffAt (x.open_source.mem_nhds hp)).fderiv_right (m := 1)
      (by norm_num)).clm_apply contDiffAt_const)).differentiableAt (by norm_num)
  have hAmbientD : mvfderiv I ambient θ (X a θ) = chartPartial a (linkChartVector x b) p := by
    rw [A.mvfderiv_coordinateField_param hp a (hDamb.congr_of_eventuallyEq hamb), chartPartial,
      hamb.fderiv_eq] <;> rfl
  let w := CovariantDerivative.leviCivitaConnection I Γ (X b) θ (X a θ)
  have hmetric (y : Γ) (v w : TangentSpace I y) :
      ⟪v, w⟫_ℝ = ⟪mvfderiv I incl y v, mvfderiv I incl y w⟫_ℝ := rfl
  have hGauss (j : Fin l) : ⟪e j, w⟫_ℝ =
      ⟪chartPartial a (linkChartVector x b) p, linkChartVector x j p⟫_ℝ := by
    rw [he, real_inner_comm]
    have hLC : CovariantDerivative.IsLeviCivitaConnection I
        (CovariantDerivative.leviCivitaConnection I Γ) :=
      CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection I
    have h := hLC.inner_apply_eq_inner_mvfderiv
      ((A.contMDiff_subtype_val θ).of_le (by simp)) hmetric (hX a) (hX b) (X j θ)
    change ⟪w, X j θ⟫_ℝ = ⟪mvfderiv I ambient θ (X a θ), mvfderiv I incl θ (X j θ)⟫_ℝ at h
    rw [hAmbientD, hdx hp j] at h
    exact h
  have hGram : Matrix.gram ℝ e = linkChartMetric x p := by
    ext j k
    change ⟪e j, e k⟫_ℝ = _
    rw [he j, he k]
    change ⟪A.coordinateField i j ((A.param i) p),
      A.coordinateField i k ((A.param i) p)⟫_ℝ = _
    rw [A.coordinateField_param hp j, A.coordinateField_param hp k]
    exact A.inducedMetric_chart hp j k
  have hre (j : Fin l) : e.repr w j = linkChristoffel x p a b j := by
    have h := congrFun (basis_repr_eq_inverse_gram_mulVec e w) j
    rw [hGram] at h
    change _ = ∑ k, (linkChartMetric x p)⁻¹ j k * ⟪e k, w⟫_ℝ at h
    rw [h]
    exact Finset.sum_congr rfl (fun k _ => congrArg (_ * ·) (hGauss k))
  have hw : w = ∑ j, linkChristoffel x p a b j • X j θ := by
    rw [← e.sum_repr w]
    exact Finset.sum_congr rfl (fun j _ => by rw [hre j, he j])
  change hessian I u θ (X a θ) (X b θ) = _
  rw [hessian_apply_eq_mvfderiv_sub θ (hu θ) (X a) (X b) (hX b)]
  change mvfderiv I ψ θ (X a θ) - mvfderiv I u θ w = _
  rw [hv, hw, map_sum]
  refine congrArg (fun z : ℝ => chartPartial a (chartPartial b φ) p - z)
    (Finset.sum_congr rfl ?_)
  intro j _
  rw [map_smul, smul_eq_mul]
  have hj : mvfderiv I u θ (X j θ) = chartPartial j φ p := by
    change mvfderiv I u ((A.param i) p) (A.coordinateField i j ((A.param i) p)) = _
    exact A.mvfderiv_coordinateField_param hp j ((hφ hp).differentiableAt (by norm_num))
  exact congrArg (fun z : ℝ => linkChristoffel x p a b j * z) hj

/-- The intrinsic scalar Laplacian contracts the chart Hessian with the
same inverse metric used in the geometric angular jets. -/
theorem LinkAtlas.scalarLaplacian_param (A : LinkAtlas l Γ) {u : Γ → ℝ}
    (hu : letI := A.chartedSpace; ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 u)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := A.param i
    A.scalarLaplacian u (x p) =
      ∑ J : Fin 2 → Fin l, (linkChartMetric x p)⁻¹ (J 0) (J 1) *
        (chartPartial (J 0) (chartPartial (J 1) (u ∘ x)) p -
          ∑ a : Fin l, linkChristoffel x p (J 0) (J 1) a * chartPartial a (u ∘ x) p) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let I := 𝓘(ℝ, Vec l)
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace I θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  dsimp only
  let x := A.param i
  let θ := x p
  let e : Basis (Fin l) ℝ (TangentSpace I θ) :=
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.map ((A.mdifferentiable_param i).mfderiv hp).toLinearEquiv
  let T := (CovariantDerivative.leviCivitaConnection I Γ (mgradient I u) θ).toLinearMap
  let g := linkChartMetric x p
  have he (j : Fin l) : e j = A.coordinateField i j θ := by
    change mfderiv I I (A.param i) p ((EuclideanSpace.basisFun (Fin l) ℝ).toBasis j) =
      A.coordinateField i j ((A.param i) p)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact (A.coordinateField_param hp j).symm
  have hg (j k : Fin l) : ⟪e j, e k⟫_ℝ = g j k := by
    rw [he j, he k]
    change ⟪A.coordinateField i j ((A.param i) p),
      A.coordinateField i k ((A.param i) p)⟫_ℝ = g j k
    rw [A.coordinateField_param hp j, A.coordinateField_param hp k]
    exact A.inducedMetric_chart hp j k
  change LinearMap.trace ℝ (TangentSpace I θ) T = _
  rw [trace_eq_sum_inverse_gram_inner e T]
  have hG : (fun j k => ⟪e j, e k⟫_ℝ) = g := funext fun j => funext (hg j)
  rw [hG]
  have hH (j k : Fin l) : ⟪e k, T (e j)⟫_ℝ =
      chartPartial j (chartPartial k (u ∘ x)) p -
        ∑ a : Fin l, linkChristoffel x p j k a * chartPartial a (u ∘ x) p := by
    calc
      _ = hessian I u θ (e j) (e k) := real_inner_comm _ _
      _ = _ := by rw [he j, he k, A.hessian_coordinateField hu hp]
  simp_rw [hH]
  let F : Fin l × Fin l → ℝ := fun jk =>
    g⁻¹ jk.1 jk.2 *
      (chartPartial jk.1 (chartPartial jk.2 (u ∘ x)) p -
        ∑ a : Fin l, linkChristoffel x p jk.1 jk.2 a * chartPartial a (u ∘ x) p)
  change (∑ j : Fin l, ∑ k : Fin l, F (j, k)) =
    ∑ J : Fin 2 → Fin l, F (J 0, J 1)
  calc
    (∑ j : Fin l, ∑ k : Fin l, F (j, k)) = ∑ jk : Fin l × Fin l, F jk :=
      (Fintype.sum_prod_type F).symm
    _ = ∑ J : Fin 2 → Fin l, F (J 0, J 1) :=
      Fintype.sum_equiv (finTwoArrowEquiv (Fin l)).symm F
        (fun J => F (J 0, J 1)) (fun ⟨j, k⟩ => by rfl)

end

end Schauder
