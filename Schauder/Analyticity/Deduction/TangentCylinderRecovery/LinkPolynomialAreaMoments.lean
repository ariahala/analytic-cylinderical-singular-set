import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartDerivative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkNormalHolderChartSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyC2NormalGraphVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphMetricVariation
import Schauder.Analyticity.Foundations.ModelCone.Varifold
import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Topology.ContinuousMap.Algebra
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic
import TauCeti.Analysis.Normed.Algebra.SquareRoot

/-! # Ambient polynomial area moments and their first variation -/

namespace Schauder.Analyticity

open MeasureTheory Set Filter
open scoped InnerProductSpace Matrix.Norms.Operator BoundedContinuousFunction Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The integral of an ambient polynomial over the image, with the normalized
Hausdorff area of the link dimension. -/
def linkPolynomialAreaMoment {X : Type*} (l : ℕ) (P : MvPolynomial (Fin d) ℝ)
    (ψ : X → Vec d) : ℝ :=
  ∫ x in range ψ, MvPolynomial.eval (fun i => x i) P ∂hausdorffArea l

/-- Two parametrizations with the same image have the same area moments. -/
theorem linkPolynomialAreaMoment_eq_of_range_eq {X Y : Type*} (l : ℕ)
    (P : MvPolynomial (Fin d) ℝ) {ψ : X → Vec d} {φ : Y → Vec d}
    (h : range ψ = range φ) : linkPolynomialAreaMoment l P ψ = linkPolynomialAreaMoment l P φ := by
  simp only [linkPolynomialAreaMoment, h]

private theorem analyticAt_polynomialEval {R E : Type*} [NormedCommRing R] [NormedAlgebra ℝ R]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {b : E} {f : Fin d → E → R}
    (hf : ∀ i, AnalyticAt ℝ (f i) b) (P : MvPolynomial (Fin d) ℝ) :
    AnalyticAt ℝ (fun z => MvPolynomial.aeval (fun i => f i z) P) b := by
  induction P using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.aeval_C] using
      (analyticAt_const : AnalyticAt ℝ (fun _ : E => algebraMap ℝ R c) b)
  | add P Q hP hQ => simpa only [map_add] using! hP.add hQ
  | mul_X P j hP => simpa only [map_mul, MvPolynomial.aeval_X] using! hP.mul (hf j)

/-- The ambient polynomial integrated against the Euclidean metric induced on
the embedded link. -/
def intrinsicLinkPolynomialMoment (A : LinkAtlas l Γ) (P : MvPolynomial (Fin d) ℝ) : ℝ :=
  ∫ x, MvPolynomial.eval (fun j => (x : Vec d) j) P ∂A.riemannianVolume

/-- Atlas independence makes the intrinsic polynomial moment a function of
the embedded image. The two atlases may use different parametrizations. -/
theorem intrinsicLinkPolynomialMoment_eq_of_set_eq {Λ : Set (Vec d)} (h : Γ = Λ)
    (A : LinkAtlas l Γ) (B : LinkAtlas l Λ) (P : MvPolynomial (Fin d) ℝ) :
    intrinsicLinkPolynomialMoment A P = intrinsicLinkPolynomialMoment B P := by
  subst Λ
  simp only [intrinsicLinkPolynomialMoment, A.riemannianVolume_eq_for_other_atlas B]

/-- The intrinsic polynomial moment as a function of the embedded set. The
zero extension outside sets admitting a regular atlas makes this a total
function of a family parameter. -/
def embeddedLinkPolynomialMoment (l : ℕ) (S : Set (Vec d)) (P : MvPolynomial (Fin d) ℝ) : ℝ := by
  classical
  exact if h : Nonempty (LinkAtlas l S) then intrinsicLinkPolynomialMoment h.some P else 0

theorem embeddedLinkPolynomialMoment_eq (A : LinkAtlas l Γ) (P : MvPolynomial (Fin d) ℝ) :
    embeddedLinkPolynomialMoment l Γ P = intrinsicLinkPolynomialMoment A P := by
  classical
  unfold embeddedLinkPolynomialMoment
  rw [dite_eq_left ⟨A⟩]
  exact intrinsicLinkPolynomialMoment_eq_of_set_eq rfl _ _ _

open private LinkAtlas.isFiniteMeasure_riemannianVolume LinkAtlas.measurableSet_image_integrationCell
  LinkAtlas.iUnion_image_integrationCell LinkAtlas.pairwiseDisjoint_image_integrationCell from
  Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

private theorem integral_eq_link_chart_sum (A : LinkAtlas l Γ) (f : Γ → ℝ) (hf : Continuous f) :
    ∫ θ, f θ ∂A.riemannianVolume = ∑ i, ∫ q in A.integrationCell i, f (A.param i q) *
      Real.sqrt (linkChartMetric (A.param i) q).det := by
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hInt : Integrable f A.riemannianVolume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    (∫ θ, f θ ∂A.riemannianVolume) =
        ∑ i, ∫ θ in (A.param i) '' A.integrationCell i, f θ ∂A.riemannianVolume := by
      rw [← integral_iUnion_fintype (LinkAtlas.measurableSet_image_integrationCell A)
        (LinkAtlas.pairwiseDisjoint_image_integrationCell A) (fun _ => hInt.integrableOn),
        LinkAtlas.iUnion_image_integrationCell A, setIntegral_univ]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [A.setIntegral_riemannianVolume_param_image (A.measurableSet_integrationCell i)
        (fun _ h => h.1)]
      exact setIntegral_congr_fun (A.measurableSet_integrationCell i) fun _ _ => mul_comm _ _

/-- The intrinsic moment is the sum of ordinary Euclidean chart integrals;
the integration cells assign each embedded point to exactly one chart. -/
theorem intrinsicLinkPolynomialMoment_eq_chart_sum (A : LinkAtlas l Γ)
    (P : MvPolynomial (Fin d) ℝ) :
    intrinsicLinkPolynomialMoment A P = ∑ i, ∫ q in A.integrationCell i,
      MvPolynomial.eval (fun j => (A.param i q).val j) P *
        Real.sqrt (linkChartMetric (A.param i) q).det := by
  let f (x : Vec d) := MvPolynomial.eval (fun j => x j) P
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun x =>
    (analyticAt_polynomialEval (f := fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ))
      (fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).analyticAt x) P).continuousAt
  exact integral_eq_link_chart_sum A (f ∘ Subtype.val) (hf.comp continuous_subtype_val)

private def embeddedLinkAtlas (A : LinkAtlas l Γ) (φ : Γ → Vec d) (he : Topology.IsEmbedding φ)
    (hs : ∀ i n, ContDiffOn ℝ (n : ℕ) (fun p => φ (A.param i p)) (A.param i).source)
    (hr : ∀ i p, p ∈ (A.param i).source →
      Function.Injective (fderiv ℝ (fun q => φ (A.param i q)) p)) : LinkAtlas l (range φ) := by
  let e := he.toHomeomorph
  let c (i : Fin A.count) := (A.param i).trans e.toOpenPartialHomeomorph
  have hc (i : Fin A.count) : (c i).source = (A.param i).source :=
    ((A.param i).trans_source e.toOpenPartialHomeomorph).trans (inter_eq_left.mpr fun _ _ => mem_univ _)
  refine {
    count := A.count
    param := c
    compact_link := ?_
    covers := ?_
    smooth_param := ?_
    regular_param := ?_ }
  · let _ := isCompact_iff_compactSpace.mp A.compact_link
    exact isCompact_range he.continuous
  · intro θ
    obtain ⟨i, hi⟩ := A.covers (e.symm θ)
    exact ⟨i, ⟨mem_univ _, hi⟩⟩
  · intro i n
    rw [hc]
    exact hs i n
  · intro i p hp
    exact hr i p (hc i ▸ hp)

private theorem embeddedLinkAtlas_integrationCell (A : LinkAtlas l Γ) (φ : Γ → Vec d)
    (he : Topology.IsEmbedding φ) (hs hr) (i : Fin A.count) :
    (embeddedLinkAtlas A φ he hs hr).integrationCell i = A.integrationCell i := by
  let e := he.toHomeomorph
  ext p
  change ((p ∈ (A.param i).source ∩ (A.param i) ⁻¹' univ) ∧
      ∀ j : Fin A.count, j < i →
        e (A.param i p) ∉ univ ∩ e.symm ⁻¹' (A.param j).target) ↔ _
  simp only [preimage_univ, inter_univ, univ_inter, mem_preimage, Homeomorph.symm_apply_apply]
  rfl

/-- An arbitrary regular smooth embedding computes the intrinsic moment of
its image in the fixed source chart cells. Any atlas on the image can be used. -/
theorem intrinsicLinkPolynomialMoment_eq_embedded_chart_sum (A : LinkAtlas l Γ)
    (φ : Γ → Vec d) (B : LinkAtlas l (range φ)) (he : Topology.IsEmbedding φ)
    (hs : ∀ i n, ContDiffOn ℝ (n : ℕ) (fun p => φ (A.param i p)) (A.param i).source)
    (hr : ∀ i p, p ∈ (A.param i).source →
      Function.Injective (fderiv ℝ (fun q => φ (A.param i q)) p)) (P : MvPolynomial (Fin d) ℝ) :
    intrinsicLinkPolynomialMoment B P = ∑ i, ∫ q in A.integrationCell i,
      MvPolynomial.eval (fun j => φ (A.param i q) j) P * Real.sqrt
        (Matrix.gram ℝ (fun a => chartPartial a (fun p => φ (A.param i p)) q)).det := by
  let G := embeddedLinkAtlas A φ he hs hr
  rw [intrinsicLinkPolynomialMoment_eq_of_set_eq rfl B G P, intrinsicLinkPolynomialMoment_eq_chart_sum]
  apply Finset.sum_congr rfl
  intro i _
  change ∫ q in (embeddedLinkAtlas A φ he hs hr).integrationCell i, _ = _
  rw [embeddedLinkAtlas_integrationCell A φ he hs hr i]
  rfl

section ChartIntegral

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

private theorem analyticAt_integral_polynomial_mul_sqrt (μ : Measure X) [IsFiniteMeasure μ]
    (P : MvPolynomial (Fin d) ℝ) (ψ : E → X →ᵇ Vec d)
    (F : E → X →ᵇ ℝ) (w : X →ᵇ ℝ) {b : E} (hψ : AnalyticAt ℝ ψ b)
    (hF : AnalyticAt ℝ F b) (hbase : F b = 1) :
    AnalyticAt ℝ (fun z => ∫ x, MvPolynomial.eval (fun j => ψ z x j) P *
      Real.sqrt (F z x) * w x ∂μ) b := by
  let R := X →ᵇ ℝ
  let S (z : E) := TauCeti.sqrtNearOne R (F z)
  have hS : AnalyticAt ℝ S b := TauCeti.analyticAt_sqrtNearOne.comp_of_eq hF hbase
  let C (j : Fin d) := (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).compLeftContinuousBounded X
  let U (z : E) := MvPolynomial.aeval (fun j => C j (ψ z)) P
  have hU : AnalyticAt ℝ U b := analyticAt_polynomialEval (fun j => ((C j).analyticAt _).comp hψ) P
  let I : R →L[ℝ] ℝ := L1.integralCLM.comp (BoundedContinuousFunction.toLp 1 μ ℝ)
  have hI (f : R) : I f = ∫ x, f x ∂μ := by
    change L1.integralCLM _ = _
    rw [← L1.integral_eq, L1.integral_eq_integral]
    exact integral_congr_ae (BoundedContinuousFunction.coeFn_toLp 1 μ ℝ f)
  apply (((I.analyticAt _).comp ((hU.fun_mul hS).fun_mul (analyticAt_const (v := w))))).congr
  have hFt : Tendsto F (𝓝 b) (𝓝 1) := hbase ▸ hF.continuousAt.tendsto
  have hSt : Tendsto S (𝓝 b) (𝓝 1) := by
    simpa only [S, hbase, TauCeti.sqrtNearOne_one] using hS.continuousAt.tendsto
  filter_upwards [hFt.eventually TauCeti.eventually_mul_self_sqrtNearOne,
    hSt.eventually (Metric.ball_mem_nhds 1 zero_lt_one)] with z hsq hnear
  change I (U z * S z * w) = _
  rw [hI]
  apply integral_congr_ae
  filter_upwards with x
  let ev : R →ₐ[ℝ] ℝ :=
    (ContinuousMap.evalAlgHom ℝ ℝ x).comp (BoundedContinuousFunction.toContinuousMapₐ ℝ)
  have hUeval : U z x = MvPolynomial.eval (fun j => ψ z x j) P :=
    MvPolynomial.comp_aeval_apply _ ev P
  have hclose : ‖S z x - 1‖ < 1 := ((S z - 1).norm_coe_le_norm x).trans_lt
    (by simpa only [Metric.mem_ball, dist_eq_norm] using hnear)
  have hpos : 0 ≤ S z x := by
    rw [Real.norm_eq_abs, abs_lt] at hclose
    linarith only [hclose.1]
  have hsqx : S z x * S z x = F z x := congrArg (fun f : R => f x) hsq
  change U z x * S z x * w x = _
  rw [hUeval, ← hsqx, ← sq, Real.sqrt_sq hpos]

/-- For a regular frame on a compact chart, the polynomial area integral
with its relative Gram Jacobian is analytic in the position and tangent
vectors, all in the uniform norm. -/
theorem analyticAt_integral_polynomial_mul_sqrt_gram [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : MvPolynomial (Fin d) ℝ)
    (ψ : E → X →ᵇ Vec d) (T : Fin l → E → X →ᵇ Vec d) {b : E}
    (hψ : AnalyticAt ℝ ψ b) (hT : ∀ a, AnalyticAt ℝ (T a) b)
    (hreg : ∀ x : X, LinearIndependent ℝ (fun a => T a b x)) (w : X →ᵇ ℝ := 1) :
    AnalyticAt ℝ (fun z => ∫ x, MvPolynomial.eval (fun j => ψ z x j) P *
      Real.sqrt ((Matrix.gram ℝ (fun a => T a z x)).det /
        (Matrix.gram ℝ (fun a => T a b x)).det) * w x ∂μ) b := by
  classical
  let C (j : Fin d) := (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).compLeftContinuousBounded X
  let G (z : E) : Matrix (Fin l) (Fin l) (X →ᵇ ℝ) :=
    fun a c => ∑ j, C j (T c z) * C j (T a z)
  have hG (a c : Fin l) : AnalyticAt ℝ (fun z => G z a c) b := by
    apply Finset.analyticAt_fun_sum
    exact fun j _ => (((C j).analyticAt _).comp (hT c)).mul (((C j).analyticAt _).comp (hT a))
  let D (z : E) := (G z).det
  have hD : AnalyticAt ℝ D b := by
    simp only [D, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    apply Finset.analyticAt_fun_sum
    intro σ _
    exact analyticAt_const.mul (Finset.analyticAt_fun_prod _ fun j _ => hG (σ j) j)
  have hDx (z : E) (x : X) : D z x = (Matrix.gram ℝ (fun a => T a z x)).det := by
    let ev : (X →ᵇ ℝ) →ₐ[ℝ] ℝ :=
      (ContinuousMap.evalAlgHom ℝ ℝ x).comp (BoundedContinuousFunction.toContinuousMapₐ ℝ)
    change ev (G z).det = _
    rw [ev.map_det]
    congr 1
    ext a c
    change ev (∑ j, C j (T c z) * C j (T a z)) = _
    simp only [map_sum, map_mul, Matrix.gram_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial]
    rfl
  have hpos (x : X) : 0 < D b x :=
    (hDx b x) ▸ (Matrix.posDef_gram_of_linearIndependent (hreg x)).det_pos
  let W : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨fun x => (D b x)⁻¹, (D b).continuous.inv₀ (fun x => (hpos x).ne')⟩
  have hbase : D b * W = 1 := by
    ext x
    exact mul_inv_cancel₀ (hpos x).ne'
  have h := analyticAt_integral_polynomial_mul_sqrt μ P ψ (fun z => D z * W) w hψ
    (hD.mul analyticAt_const) hbase
  apply h.congr
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with x
  change _ * Real.sqrt (D z x * (D b x)⁻¹) * w x = _
  rw [hDx, hDx, div_eq_mul_inv]

/-- The unnormalized chart density uses ordinary parameter-space measure. -/
theorem analyticAt_integral_polynomial_mul_sqrt_gram_det [CompactSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (P : MvPolynomial (Fin d) ℝ)
    (ψ : E → X →ᵇ Vec d) (T : Fin l → E → X →ᵇ Vec d) {b : E}
    (hψ : AnalyticAt ℝ ψ b) (hT : ∀ a, AnalyticAt ℝ (T a) b)
    (hreg : ∀ x : X, LinearIndependent ℝ (fun a => T a b x)) :
    AnalyticAt ℝ (fun z => ∫ x, MvPolynomial.eval (fun j => ψ z x j) P *
      Real.sqrt (Matrix.gram ℝ (fun a => T a z x)).det ∂μ) b := by
  let g (x : X) := (Matrix.gram ℝ (fun a => T a b x)).det
  have hg : Continuous g := by
    apply Continuous.matrix_det
    exact continuous_matrix fun i j => ((T i b).continuous.inner (T j b).continuous)
  let w : X →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact ⟨_, Real.continuous_sqrt.comp hg⟩
  apply (analyticAt_integral_polynomial_mul_sqrt_gram μ P ψ T hψ hT hreg w).congr
  filter_upwards with z
  apply integral_congr_ae
  filter_upwards with x
  have hpos : 0 < g x := (Matrix.posDef_gram_of_linearIndependent (hreg x)).det_pos
  change _ * Real.sqrt (_ / g x) * Real.sqrt (g x) = _
  rw [Real.sqrt_div' _ hpos.le, mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hpos).ne']

end ChartIntegral

/-- The moment of the moving embedded image is analytic when position and
tangent fields are analytic in the uniform norm on compact chart cores
containing the integration cells. -/
theorem analyticAt_intrinsicLinkPolynomialMoment_of_embedding
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : LinkAtlas l Γ) (φ : E → Γ → Vec d)
    {b : E} (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ᶠ z in 𝓝 b, Topology.IsEmbedding (φ z) ∧
      (∀ i n, ContDiffOn ℝ (n : ℕ) (fun q => φ z (A.param i q)) (A.param i).source) ∧
      ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ z (A.param i q)) p))
    (K : Fin A.count → Set (Vec l)) (hK : ∀ i, IsCompact (K i))
    (hcell : ∀ i, A.integrationCell i ⊆ K i)
    (Y : ∀ i, E → K i →ᵇ Vec d) (T : ∀ i, Fin l → E → K i →ᵇ Vec d)
    (hY : ∀ i, AnalyticAt ℝ (Y i) b) (hT : ∀ i a, AnalyticAt ℝ (T i a) b)
    (hreg : ∀ i (q : K i), LinearIndependent ℝ (fun a => T i a b q))
    (hrepr : ∀ᶠ z in 𝓝 b, ∀ i (q : K i), Y i z q = φ z (A.param i q) ∧
      ∀ a, T i a z q = chartPartial a (fun p => φ z (A.param i p)) q) :
    AnalyticAt ℝ (fun z => embeddedLinkPolynomialMoment l (range (φ z)) P) b := by
  let μ (i : Fin A.count) : Measure (K i) := (volume.restrict (A.integrationCell i)).comap Subtype.val
  let M (z : E) (i : Fin A.count) := ∫ q, MvPolynomial.eval (fun j => Y i z q j) P *
    Real.sqrt (Matrix.gram ℝ (fun a => T i a z q)).det ∂μ i
  have hM (i : Fin A.count) : AnalyticAt ℝ (fun z => M z i) b := by
    let _ : CompactSpace (K i) := isCompact_iff_compactSpace.mp (hK i)
    let _ : IsFiniteMeasure (volume.restrict (A.integrationCell i)) :=
      isFiniteMeasure_restrict.mpr ((measure_mono (hcell i)).trans_lt (hK i).measure_lt_top).ne
    exact analyticAt_integral_polynomial_mul_sqrt_gram_det (μ i) P (Y i) (T i)
      (hY i) (hT i) (hreg i)
  apply (Finset.analyticAt_fun_sum Finset.univ (fun i _ => hM i)).congr
  filter_upwards [he, hrepr] with z hz hrep
  let B := embeddedLinkAtlas A (φ z) hz.1 hz.2.1 hz.2.2
  rw [embeddedLinkPolynomialMoment_eq B,
    intrinsicLinkPolynomialMoment_eq_embedded_chart_sum A (φ z) B hz.1 hz.2.1 hz.2.2]
  apply Finset.sum_congr rfl
  intro i _
  let f (q : Vec l) := MvPolynomial.eval (fun j => φ z (A.param i q) j) P *
    Real.sqrt (Matrix.gram ℝ (fun a => chartPartial a (fun p => φ z (A.param i p)) q)).det
  calc
    M z i = ∫ q : K i, f q ∂μ i := by
      apply integral_congr_ae
      filter_upwards with q
      simp only [f, (hrep i q).1, (hrep i q).2]
    _ = ∫ q in A.integrationCell i, f q := by
      rw [integral_subtype_comap (hK i).measurableSet f, Measure.restrict_restrict (hK i).measurableSet,
        inter_eq_right.mpr (hcell i)]

private def momentCoverAtlas {A : LinkAtlas l Γ} (C : AnnularChartCover A) : LinkAtlas l Γ where
  count := C.count
  param j := (A.param (C.index j)).restrOpen _ (Metric.isOpen_ball (x := C.center j) (ε := C.radius j))
  compact_link := A.compact_link
  covers θ := by
    obtain ⟨j, q, hq, rfl⟩ := C.covers θ
    refine ⟨j, ((A.param (C.index j)).restrOpen _ Metric.isOpen_ball).map_source ⟨?_, hq⟩⟩
    exact (C.good j).2 (Metric.mem_closedBall.mpr ((Metric.mem_ball.mp hq).le.trans
      (by linarith only [(C.good j).1])))
  smooth_param j n := (A.smooth_param (C.index j) n).mono inter_subset_left
  regular_param j q hq := A.regular_param (C.index j) q hq.1

/-- An embedded family has analytic intrinsic polynomial moments if its
positions and first angular derivatives vary analytically in the uniform
norm on the standard compact chart cover. -/
theorem analyticAt_embeddedLinkPolynomialMoment_of_uniformJets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : LinkAtlas l Γ}
    (C : AnnularChartCover A) (φ : E → Γ → Vec d) {b : E} (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ᶠ z in 𝓝 b, Topology.IsEmbedding (φ z) ∧
      (∀ i n, ContDiffOn ℝ (n : ℕ) (fun q => φ z (A.param i q)) (A.param i).source) ∧
      ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ z (A.param i q)) p))
    (Y : ∀ j, E → C.curvatureChartCore j →ᵇ Vec d)
    (T : ∀ j, Fin l → E → C.curvatureChartCore j →ᵇ Vec d)
    (hY : ∀ j, AnalyticAt ℝ (Y j) b) (hT : ∀ j a, AnalyticAt ℝ (T j a) b)
    (hrepr : ∀ᶠ z in 𝓝 b, ∀ j (q : C.curvatureChartCore j), Y j z q = φ z (A.param (C.index j) q) ∧
      ∀ a, T j a z q = chartPartial a (fun p => φ z (A.param (C.index j) p)) q) :
    AnalyticAt ℝ (fun z => embeddedLinkPolynomialMoment l (range (φ z)) P) b := by
  let K := C.curvatureChartCore
  let A' := momentCoverAtlas C
  apply analyticAt_intrinsicLinkPolynomialMoment_of_embedding A' φ P _ K
    (fun j => isCompact_closedBall _ _) (fun _ _ hq => Metric.ball_subset_closedBall hq.1.2)
    Y T hY hT _ hrepr
  · filter_upwards [he] with z hz
    exact ⟨hz.1, fun j n => (hz.2.1 (C.index j) n).mono inter_subset_left,
      fun j q hq => hz.2.2 (C.index j) q hq.1⟩
  · intro j q
    have hsrc : q.val ∈ (A.param (C.index j)).source :=
      (C.good j).2 (Metric.closedBall_subset_closedBall (by linarith only [(C.good j).1]) q.property)
    let L := fderiv ℝ (fun p => φ b (A.param (C.index j) p)) q.val
    have hL := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map' L.toLinearMap
      (LinearMap.ker_eq_bot.mpr (he.self_of_nhds.2.2 (C.index j) q.val hsrc))
    simpa only [(hrepr.self_of_nhds j q).2, chartPartial, Function.comp_def,
      OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] using! hL

set_option maxHeartbeats 1500000 in
/-- The higher Hölder position representatives on the precompact cover used
for the normalized minimal-link family supply both inputs of the intrinsic
moment theorem, including the coordinate tangent fields. -/
theorem analyticAt_embeddedLinkPolynomialMoment_of_chartHolder
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {A : LinkAtlas l Γ}
    (C : AnnularChartCover A) {α : NNReal} (φ : E → Γ → Vec d) {b : E}
    (P : MvPolynomial (Fin d) ℝ)
    (he : ∀ᶠ z in 𝓝 b, Topology.IsEmbedding (φ z) ∧
      (∀ i n, ContDiffOn ℝ (n : ℕ) (fun q => φ z (A.param i q)) (A.param i).source) ∧
      ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ z (A.param i q)) p))
    (H : ∀ j, E → TauCeti.CkHolderSpaceOn 2 α (C.heightChartOpens j) (Vec d))
    (hH : ∀ j, AnalyticAt ℝ (H j) b)
    (hrep : ∀ᶠ z in 𝓝 b, ∀ j (q : C.heightChartOpens j), H j z q = φ z (A.param (C.index j) q)) :
    AnalyticAt ℝ (fun z => embeddedLinkPolynomialMoment l (range (φ z)) P) b := by
  classical
  let K := C.curvatureChartCore
  let Ω := C.heightChartOpens
  have hKS (j) : K j ⊆ (Ω j : Set (Vec l)) :=
    Metric.closedBall_subset_ball (by linarith only [(C.good j).1])
  let incl (j) : C(K j, Ω j) :=
    ⟨fun q => ⟨q.val, hKS j q.property⟩, continuous_subtype_val.subtype_mk _⟩
  let R (j) := BoundedContinuousFunction.compContinuousCLM (Vec d) ℝ (incl j)
  let Y (j) := (R j).comp (TauCeti.CkHolderSpaceOn.toBoundedContinuousFunctionCLM
    (k := 2) (α := α) (Ω := Ω j) (F := Vec d))
  let D (j) := (TauCeti.CkHolderSpaceOn.toBoundedContinuousFunctionCLM
    (k := 1) (α := α) (Ω := Ω j) (F := Vec l →L[ℝ] Vec d)).comp chartFDerivL
  let T (j) (a : Fin l) := (R j).comp
    (((ContinuousLinearMap.apply ℝ (Vec d) (EuclideanSpace.single a 1)).compLeftContinuousBounded
      (Ω j)).comp (D j))
  have hrepr : ∀ᶠ z in 𝓝 b, ∀ j (q : K j), Y j (H j z) q = φ z (A.param (C.index j) q) ∧
      ∀ a, T j a (H j z) q = chartPartial a (fun p => φ z (A.param (C.index j) p)) q := by
    filter_upwards [hrep] with z hz j q
    refine ⟨hz j (incl j q), fun a => ?_⟩
    exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single a 1))
      (chartFDerivL_apply_of_rep (H j z) (fun u => (hz j u).symm) (incl j q))
  exact analyticAt_embeddedLinkPolynomialMoment_of_uniformJets C φ P he
    (fun j z => Y j (H j z)) (fun j a z => T j a (H j z))
    (fun j => ((Y j).analyticAt _).comp (hH j))
    (fun j a => ((T j a).analyticAt _).comp (hH j)) hrepr

private theorem hasDerivAt_det_of_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ℝ → Matrix ι ι ℝ} {D : Matrix ι ι ℝ} {t : ℝ}
    (hM : ∀ i j, HasDerivAt (fun s => M s i j) (D i j) t) (hu : IsUnit (M t).det) :
    HasDerivAt (fun s => (M s).det) ((M t).det * ((M t)⁻¹ * D).trace) t := by
  let e : (ι → ι → ℝ) ≃L[ℝ] Matrix ι ι ℝ := Matrix.ofContinuousLinearEquiv ℝ
  have he : HasDerivAt (fun s i j => M s i j) (fun i j => D i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hM i)
  have hm : HasDerivAt M D t := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he
  exact (Matrix.hasFDerivAt_det hu).comp_hasDerivAt t hm

private theorem linkNormalGraphChart_metric_zero_smul (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : SmoothNormalSection A) (i : Fin A.count) (p : Vec l) :
    linkChartMetric (linkNormalGraphChart A ((0 : ℝ) • v.val) i) p =
      linkChartMetric (A.param i) p := by
  have hx : (fun q => (linkNormalGraphChart A ((0 : ℝ) • v.val) i q).val) =
      fun q => (A.param i q).val := by
    funext q
    change linkDirection ((0 : ℝ) • v.val) (A.param i q) = (A.param i q).val
    simp [linkDirection, hs]
  ext a b
  change ⟪fderiv ℝ _ p _, fderiv ℝ _ p _⟫_ℝ = _
  rw [hx]
  rfl

private theorem hasDerivAt_sqrt_det_gram_of_normal_velocity (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A) (i : Fin A.count)
    {p : Vec l} (hp : p ∈ (A.param i).source) (V : ℝ → Fin l → Vec d)
    (hV₀ : ∀ a, V 0 a = linkChartVector (A.param i) a p)
    (hV : ∀ a, HasDerivAt (fun t => V t a)
      (chartPartial a (fun q => (v.val (A.param i q)).val) p) 0) :
    HasDerivAt (fun t => Real.sqrt (Matrix.gram ℝ (V t)).det) 0 0 := by
  classical
  let x := A.param i
  let g := linkChartMetric x p
  let u := (v.val (x p)).val
  let B (a b : Fin l) := linkSecondFormCoordChart x a b p
  let M (t : ℝ) := Matrix.gram ℝ (V t)
  let D : Matrix (Fin l) (Fin l) ℝ := fun a b => -2 * ⟪u, B a b⟫_ℝ
  have hbase : M 0 = g := by
    ext a b
    exact congrArg₂ (inner ℝ) (hV₀ a) (hV₀ b)
  have hpos : 0 < (M 0).det := hbase ▸ (A.posDef_chartMetric hp).det_pos
  have hM (a b : Fin l) : HasDerivAt (fun t => M t a b) (D a b) 0 :=
    A.hasDerivAt_gram_apply_of_normalChartVariation v hp V hV₀ hV a b
  have hzero : (∑ a, ∑ b, g⁻¹ a b • B a b) = 0 :=
    (A.linkMeanCurvatureTrace_eq_coord i ⟨p, hp⟩).symm.trans (hmin.2.2 i ⟨p, hp⟩)
  have hsymm (a b : Fin l) : B b a = B a b := by
    unfold B linkSecondFormCoordChart
    rw [A.chartPartial_linkChartVector_symm hp b a]
  have htrace : (g⁻¹ * D).trace = 0 := by
    calc
      _ = -2 * ⟪u, ∑ a, ∑ b, g⁻¹ a b • B a b⟫_ℝ := by
        simp only [Matrix.trace, Matrix.diag_apply, inner_sum, real_inner_smul_right,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun b _ => ?_
        change g⁻¹ a b * (-2 * ⟪u, B b a⟫_ℝ) = _
        rw [hsymm a b]
        ring
      _ = 0 := by rw [hzero, inner_zero_right, mul_zero]
  have hdet := hasDerivAt_det_of_entries hM hpos.ne'.isUnit
  rw [hbase, htrace, mul_zero] at hdet
  simpa only [zero_div] using hdet.sqrt hpos.ne'


/-- The area density of the spherical normal deformation has zero pointwise
first variation on a minimal link. -/
theorem hasDerivAt_linkNormalGraphChart_areaDensity_zero (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A) (i : Fin A.count)
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    HasDerivAt (fun t : ℝ => Real.sqrt
      (linkChartMetric (linkNormalGraphChart A (t • v.val) i) p).det) 0 0 := by
  have hs (w : Γ) : ‖w.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 w.property)
  apply hasDerivAt_sqrt_det_gram_of_normal_velocity A hmin v i hp
    (fun t a => linkChartVector (linkNormalGraphChart A (t • v.val) i) a p)
  · intro a
    change chartPartial a (fun q => linkDirection ((0 : ℝ) • v.val) (A.param i q)) p = _
    simp only [zero_smul, linkDirection, Pi.zero_apply, ZeroMemClass.coe_zero, add_zero, hs, inv_one, one_smul]
    rfl
  · exact hasDerivAt_linkNormalGraphChart_vector_zero A hs v i hp

/-- The derivative of the polynomial-weighted chart area along a smooth normal
speed pairs the ambient polynomial differential with the speed. -/
theorem hasDerivAt_linkNormalGraphChart_polynomialDensity_zero (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A) (i : Fin A.count)
    {p : Vec l} (hp : p ∈ (A.param i).source) (P : MvPolynomial (Fin d) ℝ) :
    let θ := A.param i p
    let f := fun x : Vec d => MvPolynomial.eval (fun j => x j) P
    HasDerivAt (fun t : ℝ => f (linkDirection (t • v.val) θ) *
      Real.sqrt (linkChartMetric (linkNormalGraphChart A (t • v.val) i) p).det)
      (fderiv ℝ f θ.val (v.val θ).val *
        Real.sqrt (linkChartMetric (A.param i) p).det) 0 := by
  intro θ f
  have hs (w : Γ) : ‖w.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 w.property)
  have hf : AnalyticAt ℝ f θ.val :=
    analyticAt_polynomialEval (f := fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ))
      (fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).analyticAt _) P
  have hz : linkDirection ((0 : ℝ) • v.val) θ = θ.val := by simp [linkDirection, hs]
  have h := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hasDerivAt_linkDirection_smul_zero v.val θ (hs θ)) hz.symm
  have hg := linkNormalGraphChart_metric_zero_smul A hs v i p
  simpa only [Function.comp_def, hg, mul_zero, add_zero] using!
    h.mul (hasDerivAt_linkNormalGraphChart_areaDensity_zero A hmin v i hp)

open private contDiffAt_spaceSlice_partial from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyC2NormalGraphVariation

open private hasDerivAt_spaceSlice_fderiv from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

/-- Differentiating the chart area integral over a measurable subset of a
compact subchart gives the integral of the ambient differential on the
normal speed, weighted by the original chart area. -/
private theorem hasDerivAt_integral_embedded_polynomialDensity_zero (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A) (i : Fin A.count)
    (φ : ℝ → Γ → Vec d) (hbase : ∀ θ, φ 0 θ = θ.val)
    (hφ : ∀ p ∈ (A.param i).source, ContDiffAt ℝ 2
      (fun z : ℝ × Vec l => φ z.1 (A.param i z.2)) (0, p))
    (hvel : ∀ θ, HasDerivAt (fun t => φ t θ) (v.val θ).val 0)
    {s K : Set (Vec l)} (hs : MeasurableSet s) (hsK : s ⊆ K)
    (hK : IsCompact K) (hKS : K ⊆ (A.param i).source) (P : MvPolynomial (Fin d) ℝ) :
    let f := fun x : Vec d => MvPolynomial.eval (fun j => x j) P
    HasDerivAt (fun t : ℝ => ∫ p in s, f (φ t (A.param i p)) *
      Real.sqrt (Matrix.gram ℝ (fun a => chartPartial a (fun q => φ t (A.param i q)) p)).det)
      (∫ p in s, fderiv ℝ f (A.param i p).val (v.val (A.param i p)).val *
        Real.sqrt (linkChartMetric (A.param i) p).det) 0 := by
  intro f
  let y (z : ℝ × Vec l) := φ z.1 (A.param i z.2)
  let V (t : ℝ) (p : Vec l) (a : Fin l) := chartPartial a (fun q => y (t, q)) p
  let g (z : ℝ × Vec l) := Matrix.gram ℝ (V z.1 z.2)
  have hV₀ (p a) : V 0 p a = linkChartVector (A.param i) a p := by
    simp only [V, y, hbase, linkChartVector]
  have hg₀ (p) : g (0, p) = linkChartMetric (A.param i) p := by
    ext a c
    exact congrArg₂ (inner ℝ) (hV₀ p a) (hV₀ p c)
  let F (z : ℝ × Vec l) := f (y z) * Real.sqrt (g z).det
  let O := {z | ContDiffAt ℝ 1 F z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 F z from hz).eventually (by decide)
  have hzero : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t, p⟩ ⟨ht, hp⟩
    obtain rfl : t = 0 := ht
    have hy : ContDiffAt ℝ (2 : ℕ) y (0, p) :=
      hφ p (hKS hp)
    have htang (a : Fin l) : ContDiffAt ℝ 1
        (fun z : ℝ × Vec l => V z.1 z.2 a)
        (0, p) := contDiffAt_spaceSlice_partial 1 hy a
    have hg : ContDiffAt ℝ 1 g (0, p) := by
      let e : (Fin l → Fin l → ℝ) ≃L[ℝ] Matrix (Fin l) (Fin l) ℝ :=
        Matrix.ofContinuousLinearEquiv ℝ
      exact e.contDiff.contDiffAt.comp _ (contDiffAt_pi.mpr fun a =>
        contDiffAt_pi.mpr fun c => (htang a).inner ℝ (htang c))
    have hpos : (g (0, p)).det ≠ 0 := by
      rw [hg₀]
      exact (A.posDef_chartMetric (hKS hp)).det_pos.ne'
    have hf : AnalyticAt ℝ f (y (0, p)) :=
      analyticAt_polynomialEval (f := fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ))
        (fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).analyticAt _) P
    exact (hf.contDiffAt.comp _ (hy.of_le (by decide))).mul
      ((Matrix.contDiff_det.contDiffAt.comp _ hg).sqrt hpos)
  obtain ⟨U, W, hU, _, h0U, hKV, hUV⟩ := generalized_tube_lemma isCompact_singleton hK hO hzero
  let F' (p : Vec l) := fderiv ℝ (fun t : ℝ => F (t, p)) 0
  have hInt := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume)
    (f := fun t p => F (t, p)) (hU.mem_nhds (h0U (mem_singleton 0))) hK
    ((measure_mono hsK).trans_lt hK.measure_lt_top).ne hsK
    (fun z hz => (hUV ⟨hz.1, hKV hz.2⟩).contDiffWithinAt)
  have hEval : (∫ p in s, F' p) 1 = ∫ p in s, F' p 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm F').symm
  have hDer : ∀ p ∈ s, F' p 1 =
      fderiv ℝ f (A.param i p).val (v.val (A.param i p)).val *
        Real.sqrt (linkChartMetric (A.param i) p).det := by
    intro p hp
    let θ := A.param i p
    have hf : AnalyticAt ℝ f θ.val :=
      analyticAt_polynomialEval (f := fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ))
        (fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).analyticAt _) P
    have hY := hf.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hvel θ) (hbase θ).symm
    have hd (a : Fin l) : HasDerivAt (fun t => V t p a)
        (chartPartial a (fun q => (v.val (A.param i q)).val) p) 0 :=
      hasDerivAt_spaceSlice_fderiv (f := y) (hφ p (hKS (hsK hp)))
        (Eventually.of_forall fun q => hvel (A.param i q)) (EuclideanSpace.single a 1)
    have hJ := hasDerivAt_sqrt_det_gram_of_normal_velocity A hmin v i (hKS (hsK hp))
      (fun t => V t p) (hV₀ p) hd
    have hJ' : HasDerivAt (fun t : ℝ => Real.sqrt (g (t, p)).det) 0 0 := hJ
    simpa only [Function.comp_def, hg₀, mul_zero, add_zero] using! (hY.mul hJ').deriv
  exact hInt.hasDerivAt.congr_deriv (hEval.trans (setIntegral_congr_fun hs hDer))


/-- Differentiating the chart area integral over a measurable subset of a
compact subchart gives the integral of the ambient differential on the
normal speed, weighted by the original chart area. -/
theorem hasDerivAt_integral_linkNormalGraphChart_polynomialDensity_zero (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A) (i : Fin A.count)
    {s K : Set (Vec l)} (hs : MeasurableSet s) (hsK : s ⊆ K)
    (hK : IsCompact K) (hKS : K ⊆ (A.param i).source) (P : MvPolynomial (Fin d) ℝ) :
    let f := fun x : Vec d => MvPolynomial.eval (fun j => x j) P
    HasDerivAt (fun t : ℝ => ∫ p in s, f (linkDirection (t • v.val) (A.param i p)) *
      Real.sqrt (linkChartMetric (linkNormalGraphChart A (t • v.val) i) p).det)
      (∫ p in s, fderiv ℝ f (A.param i p).val (v.val (A.param i p)).val *
        Real.sqrt (linkChartMetric (A.param i) p).det) 0 := by
  have hunit (w : Γ) : ‖w.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 w.property)
  exact hasDerivAt_integral_embedded_polynomialDensity_zero A hmin v i
    (fun t => linkDirection (t • v.val)) (fun θ => by simp [linkDirection, hunit])
    (fun _ hp => contDiffAt_linkNormalGraphChart_variation A hunit v i hp 2)
    (fun θ => hasDerivAt_linkDirection_smul_zero v.val θ (hunit θ)) hs hsK hK hKS P

/-- Along a smooth normal variation of the identity embedding of a minimal
link, the first variation of an intrinsic image moment is the integral of
the ambient polynomial differential on the normal speed. -/
theorem hasDerivAt_embeddedLinkPolynomialMoment_of_normal_velocity (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (v : SmoothNormalSection A)
    (φ : ℝ → Γ → Vec d) (hbase : ∀ θ, φ 0 θ = θ.val)
    (he : ∀ᶠ t in 𝓝 0, Topology.IsEmbedding (φ t) ∧
      (∀ i n, ContDiffOn ℝ (n : ℕ) (fun q => φ t (A.param i q)) (A.param i).source) ∧
      ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ t (A.param i q)) p))
    (hφ : ∀ i p, p ∈ (A.param i).source → ContDiffAt ℝ 2
      (fun z : ℝ × Vec l => φ z.1 (A.param i z.2)) (0, p))
    (hvel : ∀ θ, HasDerivAt (fun t => φ t θ) (v.val θ).val 0) (P : MvPolynomial (Fin d) ℝ) :
    let f := fun x : Vec d => MvPolynomial.eval (fun j => x j) P
    HasDerivAt (fun t => embeddedLinkPolynomialMoment l (range (φ t)) P)
      (∫ θ, fderiv ℝ f θ.val (v.val θ).val ∂A.riemannianVolume) 0 := by
  intro f
  let _ := A.chartedSpace
  let _ := A.isManifold
  let C := annularChartCover A
  let B := momentCoverAtlas C
  let w (θ : Γ) := fderiv ℝ f θ.val (v.val θ).val
  have hfd : Continuous (fderiv ℝ f) := continuous_iff_continuousAt.mpr fun x =>
    ((analyticAt_polynomialEval (f := fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ))
      (fun j => (EuclideanSpace.proj j : Vec d →L[ℝ] ℝ).analyticAt x) P).contDiffAt (n := 2)).continuousAt_fderiv (by decide)
  have hw : Continuous w := (hfd.comp continuous_subtype_val).clm_apply (SmoothNormalSection.contMDiff_ambient A v).continuous
  rw [A.riemannianVolume_eq_for_other_atlas B, integral_eq_link_chart_sum B w hw]
  let J (t : ℝ) (j : Fin C.count) := ∫ p in B.integrationCell j, f (φ t (A.param (C.index j) p)) *
    Real.sqrt (Matrix.gram ℝ (fun a => chartPartial a (fun q => φ t (A.param (C.index j) q)) p)).det
  have hJ (j : Fin C.count) : HasDerivAt (fun t => J t j)
      (∫ p in B.integrationCell j, w (B.param j p) * Real.sqrt (linkChartMetric (B.param j) p).det) 0 := by
    apply hasDerivAt_integral_embedded_polynomialDensity_zero A hmin v (C.index j) φ hbase
      (hφ (C.index j)) hvel (B.measurableSet_integrationCell j)
      (K := C.curvatureChartCore j) (fun _ hp => Metric.ball_subset_closedBall hp.1.2)
      (isCompact_closedBall _ _) _ P
    exact (Metric.closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  apply (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hJ j).congr_of_eventuallyEq
  filter_upwards [he] with t ht
  let D := embeddedLinkAtlas A (φ t) ht.1 ht.2.1 ht.2.2
  rw [embeddedLinkPolynomialMoment_eq D]
  exact intrinsicLinkPolynomialMoment_eq_embedded_chart_sum B (φ t) D ht.1
    (fun j n => (ht.2.1 (C.index j) n).mono inter_subset_left)
    (fun j p hp => ht.2.2 (C.index j) p hp.1) P

end

end Schauder.Analyticity
