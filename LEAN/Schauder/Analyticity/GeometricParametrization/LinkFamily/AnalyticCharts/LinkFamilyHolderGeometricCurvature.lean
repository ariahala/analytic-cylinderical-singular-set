import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderCurvatureOfChartHeight

/-! Evaluation of the Hölder curvature operator on a spherical normal graph. -/

namespace Schauder.Analyticity

open Filter Set TauCeti TopologicalSpace
open scoped InnerProductSpace NNReal Topology

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ}

private theorem chartPartial_add_at {f g : Vec l → Vec d} {p : Vec l}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (a : Fin l) :
    chartPartial a (f + g) p = chartPartial a f p + chartPartial a g p := by
  simp only [chartPartial, fderiv_add hf hg, add_apply]

private theorem chartPartial_chartPartial_add_at {f g : Vec l → Vec d} {p : Vec l}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (a b : Fin l) :
    chartPartial a (chartPartial b (f + g)) p =
      chartPartial a (chartPartial b f) p + chartPartial a (chartPartial b g) p := by
  have h : chartPartial b (f + g) =ᶠ[𝓝 p] chartPartial b f + chartPartial b g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q hq hq'
    exact chartPartial_add_at (hq.differentiableAt (by norm_num)) (hq'.differentiableAt (by norm_num)) b
  have hd {u : Vec l → Vec d} (hu : ContDiffAt ℝ 2 u p) :
      DifferentiableAt ℝ (chartPartial b u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)
  exact (congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single a 1))
    h.fderiv_eq).trans (chartPartial_add_at (hd hf) (hd hg) a)

/-- The radial vector and the coordinate derivatives of a regular unit-sphere chart
form a linearly independent family. -/
theorem linearIndependent_sphericalChartFrame {f : Vec l → Vec d} {p : Vec l}
    (hsphere : ∀ q, ‖f q‖ = 1) (hf : DifferentiableAt ℝ f p)
    (hreg : Function.Injective (fderiv ℝ f p)) :
    LinearIndependent ℝ (Fin.cons (f p) (fun a => chartPartial a f p) : Fin (l + 1) → Vec d) := by
  let D := fderiv ℝ f p
  have hi : LinearIndependent ℝ (fun a : Fin l => chartPartial a f p) := by
    have h := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map' D.toLinearMap
      (LinearMap.ker_eq_bot.mpr hreg)
    simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    exact h
  apply hi.finCons
  have hconst : (fun q => ‖f q‖ ^ 2) = fun _ => (1 : ℝ) := funext fun q => by rw [hsphere, one_pow]
  have hzero : fderiv ℝ (fun _ : Vec l => (1 : ℝ)) p = 0 := (hasFDerivAt_const (x := p) (1 : ℝ)).fderiv
  have horth (z : Vec l) : ⟪f p, D z⟫_ℝ = 0 := by
    have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L z) hf.hasFDerivAt.norm_sq.fderiv
    rw [hconst, hzero, zero_apply, two_nsmul, add_apply,
      ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    dsimp only [D]
    linarith only [h]
  have hspan : Submodule.span ℝ (range (fun a => chartPartial a f p)) ≤ (innerSL ℝ (f p)).ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact horth (EuclideanSpace.single a 1)
  intro hm
  have hz : ⟪f p, f p⟫_ℝ = 0 := hspan hm
  simp only [real_inner_self_eq_norm_sq, hsphere, one_pow, one_ne_zero] at hz

private theorem isUnit_holderChartGram_det [CompactSpace X] [Nonempty X] (hα : 0 < α)
    (T : Fin l → HolderSpace α X (Vec d))
    (hT : ∀ x, LinearIndependent ℝ (fun a => T a x)) : IsUnit (holderChartGram T).det := by
  let g := (holderChartGram T).det
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty g.continuous.norm.continuousOn
  have he := (HolderSpace.evalA (α := α) (A := ℝ) x).toRingHom.map_det (holderChartGram T)
  change g x = ((holderChartGram T).map (HolderSpace.evalA x)).det at he
  rw [holderChartGram_map_eval] at he
  have hn : g x ≠ 0 := he ▸ Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hT x)
  exact isUnit_holderCoefficient_of_uniform_lower_bound hα g
    (δ := ‖g x‖₊) (NNReal.coe_pos.mp (norm_pos_iff.mpr hn)) (fun y => hx (mem_univ y))

private theorem projectedCurvature_of_normalized_chart_fields [CompactSpace X] [Nonempty X]
    {Λ : Set (Vec d)} (hα : 0 < α) (P : HolderSpace α X (Vec d →L[ℝ] Vec d))
    (θ : HolderSpace α X (Vec d)) (T : Fin l → HolderSpace α X (Vec d))
    (K : Fin l → Fin l → HolderSpace α X (Vec d)) (f : Vec l → Λ) (p : X → Vec l)
    (hθ : ∀ x, θ x = (f (p x)).val) (hT : ∀ a x, T a x = linkChartVector f a (p x))
    (hK : ∀ a b x, K a b x = chartPartial a (linkChartVector f b) (p x))
    (hsphere : ∀ q, ‖(f q).val‖ = 1)
    (hd : ∀ x, DifferentiableAt ℝ (fun q => (f q).val) (p x))
    (hreg : ∀ x, Function.Injective (fderiv ℝ (fun q => (f q).val) (p x))) (x : X) :
    projectedChartMeanCurvatureOfHolderCoefficients P (fun a b => (holderChartGram T)⁻¹ a b)
      (holderChartNormalProjection (Fin.cons θ T)) K x =
        P x (sphericalChartMeanCurvatureOfJet (sphericalChartTwoJet f (p x))) := by
  have hi (y : X) : LinearIndependent ℝ (Fin.cons (θ y) (fun a => T a y) : Fin (l + 1) → Vec d) := by
    simp only [hθ, hT]
    exact linearIndependent_sphericalChartFrame (f := fun q => (f q).val) (p := p y)
      hsphere (hd y) (hreg y)
  have hdet (y : X) : (Matrix.gram ℝ
      (fun a => (Fin.cons θ T : Fin (l + 1) → HolderSpace α X (Vec d)) a y)).det ≠ 0 := by
    have he : (fun a => (Fin.cons θ T : Fin (l + 1) → HolderSpace α X (Vec d)) a y) =
        Fin.cons (θ y) (fun a => T a y) := funext (Fin.cases rfl (fun _ => rfl))
    rw [he]
    exact Matrix.det_gram_ne_zero_iff_linearIndependent.mpr (hi y)
  have hu := isUnit_holderChartGram_det hα T (fun y => (linearIndependent_finCons.mp (hi y)).1)
  apply projectedChartMeanCurvatureOfHolderCoefficients_apply_eq_of_jet
  · intro a b
    rw [inverseHolderMatrix_apply_eq _ hu, holderChartGram_map_eval]
    simp only [hT, linkChartVector, chartPartial, sphericalChartTwoJet]
  · simp only [holderChartNormalProjection_augmented_apply_eq hα θ T hdet x
      (fderiv ℝ (fun q => (f q).val) (p x)) (fun a => hT a x), hθ, sphericalChartTwoJet]
  · exact fun a b => hK a b x

/-- On a compact evaluation domain, smallness of the height value in the Hölder norm
suffices for the spherical curvature formula at every Hessian size. -/
theorem eventually_valueJet_projectedChartMeanCurvatureOfCkHolderHeight_eq
    [CompactSpace X] [Nonempty X] {Γ : Set (Vec d)} {Ω : Opens (Vec l)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (hα₀ : 0 < α)
    (ι : X → Ω) (hι : LipschitzWith 1 ι) (hsource : ∀ x, (ι x).val ∈ (A.param i).source)
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
    (G₀ : Fin l → HolderSpace α X (Vec d)) (H₀ : Fin l → Fin l → HolderSpace α X (Vec d))
    (hP₀ : ∀ x, P₀ x = (sphericalNormalFiber Γ (A.param i (ι x))).starProjection)
    (hx₀ : ∀ x, x₀ x = (A.param i (ι x)).val)
    (hG₀ : ∀ a x, G₀ a x = linkChartVector (A.param i) a (ι x))
    (hH₀ : ∀ a b x, H₀ a b x = chartPartial a (linkChartVector (A.param i) b) (ι x)) :
    ∀ᶠ W : HolderSpace α X (Vec d) in 𝓝 0, ∀ V : CkHolderSpaceOn 2 α Ω (Vec d),
      HolderSpace.compLipschitzL ι hι (holderHeightChartValueL hconv hα V) = W → ∀ v : NormalSection Γ,
      (∀ q : Ω, (v (A.param i q)).val = V q) → Topology.IsEmbedding (linkDirection v) →
      (∀ x, Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) (ι x))) →
      ∀ x, projectedChartMeanCurvatureOfCkHolderHeight hconv hα ι hι P₀ x₀ G₀ H₀ V x =
        (projectedLinkMeanCurvatureInChart A v i (ι x)).val := by
  let R := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  let B := R.comp (holderHeightChartValueL hconv hα)
  have hunit (x : X) : ‖x₀ x‖ = 1 := by rw [hx₀, hsphere]
  filter_upwards [eventually_holderNormalGraphScale_apply_eq_inv_norm x₀ hunit] with W₀ hScale
  rintro V rfl v hv hEmb hreg
  let p (x : X) : Vec l := ι x
  let f (q : Vec l) := (A.param i q).val
  let u (q : Vec l) := (v (A.param i q)).val
  let Y := f + u
  let F := linkNormalGraphChart A v i
  have hFUnit (q : Vec l) : ‖(F q).val‖ = 1 := by
    change ‖linkDirection v (A.param i q)‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere v (A.param i q) (hsphere _)
  have hYne (x : X) : Y (p x) ≠ 0 := by
    intro hz
    have h := hFUnit (p x)
    change ‖‖Y (p x)‖⁻¹ • Y (p x)‖ = 1 at h
    simp [hz] at h
  have hf (x : X) : ContDiffAt ℝ 2 f (p x) :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsource x))
  have hu (x : X) : ContDiffAt ℝ 2 u (p x) :=
    (V.contDiffOn (g := u) hv).contDiffAt (Ω.isOpen.mem_nhds (ι x).property)
  have hY (x : X) : ContDiffAt ℝ 2 Y (p x) := (hf x).add (hu x)
  have hF (x : X) : ContDiffAt ℝ 2 (fun q => (F q).val) (p x) :=
    (((hY x).norm ℝ (hYne x)).inv (norm_ne_zero_iff.mpr (hYne x))).smul (hY x)
  let W := B V
  let G (a : Fin l) := G₀ a + R (holderHeightChartPartialL hconv hα a V)
  let H (a b : Fin l) := H₀ a b + R (holderHeightChartHessianL a b V)
  have hW (x : X) : W x = u (p x) := by
    simp only [W, B, R, ContinuousLinearMap.comp_apply, HolderSpace.compLipschitzL_apply,
      holderHeightChartValueL_apply]
    exact (hv (ι x)).symm
  have hPos (x : X) : (x₀ + W) x = Y (p x) := by
    rw [HolderSpace.add_apply, hx₀, hW]
    rfl
  have hc (x : X) : holderNormalGraphScale W x = ‖Y (p x)‖⁻¹ := by
    have ho : ⟪x₀ x, W x⟫_ℝ = 0 := by
      rw [hx₀, hW]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.subset_span (mem_insert _ (linkVelocities Γ (A.param i (ι x)))))
        (v (A.param i (ι x))).property
    exact (hScale x ho).trans (congrArg (fun z : Vec d => ‖z‖⁻¹) (hPos x))
  have hG (a : Fin l) (x : X) : G a x = chartPartial a Y (p x) := by
    simp only [G, R, HolderSpace.add_apply, HolderSpace.compLipschitzL_apply, hG₀,
      holderHeightChartPartialL_apply hconv hα a V (g := u) hv]
    exact (chartPartial_add_at ((hf x).differentiableAt (by norm_num))
      ((hu x).differentiableAt (by norm_num)) a).symm
  have hH (a b : Fin l) (x : X) : H a b x = chartPartial a (chartPartial b Y) (p x) := by
    simp only [H, R, HolderSpace.add_apply, HolderSpace.compLipschitzL_apply, hH₀,
      holderHeightChartHessianL_apply a b V (g := u) hv]
    exact (chartPartial_chartPartial_add_at (hf x) (hu x) a b).symm
  let c := holderNormalGraphScale W
  let θ := holderNormalGraphPosition x₀ W
  let T (a : Fin l) := holderSphericalNormalizationFirstChartJet c (x₀ + W) (G a)
  let K (a b : Fin l) := holderSphericalNormalizationSecondChartJet c (x₀ + W) (G a) (G b) (H a b)
  have hθ (x : X) : θ x = (F (p x)).val := by
    simp only [θ, holderNormalGraphPosition, ContinuousLinearMap.compHolder₂_apply,
      ContinuousLinearMap.lsmul_apply, hc, hPos]
    rfl
  have hT (a : Fin l) (x : X) : T a x = linkChartVector F a (p x) := by
    dsimp only [T, c]
    rw [holderSphericalNormalizationFirstChartJet_apply, hc, hPos, hG]
    exact (chartPartial_sphericalNormalization ((hY x).differentiableAt (by norm_num)) (hYne x) a).symm
  have hK (a b : Fin l) (x : X) : K a b x = chartPartial a (linkChartVector F b) (p x) := by
    dsimp only [K, c]
    rw [holderSphericalNormalizationSecondChartJet_apply, hc, hPos, hG, hG, hH]
    exact (chartPartial_chartPartial_sphericalNormalization (hY x) (hYne x) a b).symm
  intro x
  change projectedChartMeanCurvatureOfHolderCoefficients P₀ (fun a b => (holderChartGram T)⁻¹ a b)
      (holderChartNormalProjection (Fin.cons θ T)) K x = _
  rw [projectedCurvature_of_normalized_chart_fields hα₀ P₀ θ T K F p hθ hT hK hFUnit
    (fun y => (hF y).differentiableAt (by norm_num)) hreg x, hP₀,
    sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A v (hsource x) hEmb (hF x) (hreg x)]
  rfl

/-- For sufficiently small chart heights, the Hölder curvature operator evaluates to the
geometric mean curvature of the embedded spherical graph, projected to the original
normal fiber. The height represents the section throughout the open chart, while the
reference coefficient fields and the immersion condition are needed only on the compact
evaluation domain. -/
theorem eventually_projectedChartMeanCurvatureOfCkHolderHeight_eq_projectedLinkMeanCurvatureInChart
    [CompactSpace X] [Nonempty X] {Γ : Set (Vec d)} {Ω : Opens (Vec l)}
    (A : LinkAtlas l Γ) (i : Fin A.count) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) (hα₀ : 0 < α)
    (ι : X → Ω) (hι : LipschitzWith 1 ι) (hsource : ∀ x, (ι x).val ∈ (A.param i).source)
    (P₀ : HolderSpace α X (Vec d →L[ℝ] Vec d)) (x₀ : HolderSpace α X (Vec d))
    (G₀ : Fin l → HolderSpace α X (Vec d)) (H₀ : Fin l → Fin l → HolderSpace α X (Vec d))
    (hP₀ : ∀ x, P₀ x = (sphericalNormalFiber Γ (A.param i (ι x))).starProjection)
    (hx₀ : ∀ x, x₀ x = (A.param i (ι x)).val)
    (hG₀ : ∀ a x, G₀ a x = linkChartVector (A.param i) a (ι x))
    (hH₀ : ∀ a b x, H₀ a b x = chartPartial a (linkChartVector (A.param i) b) (ι x)) :
    ∀ᶠ V : CkHolderSpaceOn 2 α Ω (Vec d) in 𝓝 0, ∀ v : NormalSection Γ,
      (∀ q : Ω, (v (A.param i q)).val = V q) → Topology.IsEmbedding (linkDirection v) →
      (∀ x, Function.Injective (fderiv ℝ (fun q => (linkNormalGraphChart A v i q).val) (ι x))) →
      ∀ x, projectedChartMeanCurvatureOfCkHolderHeight hconv hα ι hι P₀ x₀ G₀ H₀ V x =
        (projectedLinkMeanCurvatureInChart A v i (ι x)).val := by
  let R := HolderSpace.compLipschitzL (α := α) (Y := Vec d) ι hι
  let B := R.comp (holderHeightChartValueL hconv hα)
  have ht : Tendsto B (𝓝 0) (𝓝 0) := (map_zero B) ▸ B.continuous.continuousAt.tendsto
  filter_upwards [ht.eventually (eventually_valueJet_projectedChartMeanCurvatureOfCkHolderHeight_eq
    A i hsphere hconv hα hα₀ ι hι hsource P₀ x₀ G₀ H₀ hP₀ hx₀ hG₀ hH₀)] with V hV
  exact hV V rfl

end

end Schauder.Analyticity
