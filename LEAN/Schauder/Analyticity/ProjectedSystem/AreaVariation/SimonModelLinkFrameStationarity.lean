import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelConeStationarity
import Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy

/-! # First variation in the moving angular chart frame -/

namespace Schauder.Analyticity
open Bundle MeasureTheory Module TauCeti.Manifold
open scoped InnerProductSpace ContDiff Manifold Topology
open private integrable_continuous_link sum_chartCellIntegral_eq_integral from Schauder.Geometry.Link.Spectral.LinkOrderOneJacobiEnergy
noncomputable section
variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

private theorem gradPair_chart (f g : Γ → ℝ)
    (hf : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 f)
    (hg : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 g)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    letI := A.chartedSpace
    letI := A.isManifold
    letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
    let x := A.param i
    inner ℝ (mgradient (𝓘(ℝ,Vec l)) f (x p)) (mgradient (𝓘(ℝ,Vec l)) g (x p)) =
      ∑ j : Fin l, ∑ k : Fin l, (linkChartMetric x p)⁻¹ j k * (chartPartial k (f ∘ x) p * chartPartial j (g ∘ x) p) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let I := 𝓘(ℝ,Vec l)
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace I θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  let x := A.param i
  let θ := x p
  let e : Basis (Fin l) ℝ (TangentSpace I θ) :=
    (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.map ((A.mdifferentiable_param i).mfderiv hp).toLinearEquiv
  have he (j : Fin l) : e j = A.coordinateField i j θ := by
    change mfderiv I I (A.param i) p ((EuclideanSpace.basisFun (Fin l) ℝ).toBasis j) = A.coordinateField i j ((A.param i) p)
    rw [OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    exact (A.coordinateField_param hp j).symm
  have hG : Matrix.gram ℝ e = linkChartMetric x p := by
    ext j k
    change ⟪e j,e k⟫_ℝ = _
    rw [he j,he k,A.coordinateField_param hp j,A.coordinateField_param hp k]
    exact A.inducedMetric_chart hp j k
  have hd (u : Γ → ℝ) (hu : ContMDiff I 𝓘(ℝ) 1 u) (j : Fin l) :
      ⟪e j,mgradient I u θ⟫_ℝ = chartPartial j (u ∘ x) p := by
    rw [inner_mgradient_right,he]
    exact A.mvfderiv_coordinateField_param hp j ((contMDiffAt_iff_contDiffAt.mp
      ((hu θ).comp p ((A.contMDiffAt_param hp).of_le (by simp)))).differentiableAt one_ne_zero)
  let v := mgradient I f θ
  let w := mgradient I g θ
  change ⟪v,w⟫_ℝ = _
  conv_lhs => rw [← e.sum_repr v]
  simp only [sum_inner,real_inner_smul_left]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hr := congrFun (basis_repr_eq_inverse_gram_mulVec e v) j
  rw [hG] at hr
  change e.repr v j = ∑ k, (linkChartMetric x p)⁻¹ j k * ⟪e k,mgradient I f θ⟫_ℝ at hr
  rw [hr,Finset.sum_mul]
  simp only [w,hd f hf,hd g hg,mul_assoc,x]

private def framePair (X Y : Γ → Vec d) (θ : Γ) : ℝ := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  exact ∑ a : Fin d, inner ℝ (mgradient (𝓘(ℝ,Vec l)) (fun z => X z a) θ)
    (mgradient (𝓘(ℝ,Vec l)) (fun z => Y z a) θ)

private theorem framePair_chart (X Y : Γ → Vec d)
    (hX : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 X)
    (hY : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 Y)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    framePair A X Y (A.param i p) = ∑ j : Fin l, ∑ k : Fin l, (linkChartMetric (A.param i) p)⁻¹ j k *
      ⟪chartPartial k (X ∘ A.param i) p,chartPartial j (Y ∘ A.param i) p⟫_ℝ := by
  let _ := A.chartedSpace
  let x := A.param i
  have hc (F : Γ → Vec d) (hF : ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 F) (a : Fin d) :
      ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 (fun z => F z a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hF
  have hpart (F : Γ → Vec d) (hF : ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 F) (a : Fin d) (j : Fin l) :
      chartPartial j ((fun z => F z a) ∘ x) p = chartPartial j (F ∘ x) p a := by
    let L := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin d) a
    have hd : DifferentiableAt ℝ (F ∘ x) p := (contMDiffAt_iff_contDiffAt.mp
      ((hF (x p)).comp p ((A.contMDiffAt_param hp).of_le (by simp)))).differentiableAt one_ne_zero
    change chartPartial j (L ∘ (F ∘ x)) p = L (chartPartial j (F ∘ x) p)
    rw [chartPartial,L.fderiv_comp_left hd]; rfl
  dsimp only [framePair]
  simp_rw [gradPair_chart A _ _ (hc X hX _) (hc Y hY _) hp]
  change (∑ a : Fin d, ∑ j : Fin l, ∑ k : Fin l, _ * (chartPartial k ((fun z => X z a) ∘ x) p *
    chartPartial j ((fun z => Y z a) ∘ x) p)) = _
  simp_rw [hpart X hX,hpart Y hY]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.mul_sum]
  congr 1
  simp only [PiLp.inner_apply,Real.inner_apply,mul_comm,x]

/-- The first derivative of the relative angular Gram area in an ambient
acceleration field, expressed in the original coordinate frame. -/
def modelLinkFrameAccelerationTrace (X : Γ → Vec d) (i : Fin A.count) (p : Vec l) : ℝ :=
  let x := A.param i
  let C : Matrix (Fin l) (Fin l) ℝ := fun j k => ⟪linkChartVector x j p,chartPartial k (X ∘ x) p⟫_ℝ +
    ⟪chartPartial j (X ∘ x) p,linkChartVector x k p⟫_ℝ
  ((linkChartMetric x p)⁻¹ * C).trace / 2

private theorem framePair_trace (X : Γ → Vec d)
    (hX : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 X)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    modelLinkFrameAccelerationTrace A X i p = framePair A X Subtype.val (A.param i p) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  have hι := A.contMDiff_subtype_val.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)
  have hxy := framePair_chart A X Subtype.val hX hι hp
  have hyx := framePair_chart A Subtype.val X hι hX hp
  have hsame : framePair A Subtype.val X (A.param i p) = framePair A X Subtype.val (A.param i p) :=
    Finset.sum_congr rfl fun _ _ => real_inner_comm _ _
  rw [hsame] at hyx
  have h : modelLinkFrameAccelerationTrace A X i p = (framePair A X Subtype.val (A.param i p) +
        framePair A X Subtype.val (A.param i p)) / 2 := by
    nth_rw 1 [hxy]
    rw [hyx]
    let x := A.param i
    let D := fun j => chartPartial j (Subtype.val ∘ x) p
    let Z := fun j => chartPartial j (X ∘ x) p
    let g := (linkChartMetric x p)⁻¹
    change (∑ j, ∑ k, g j k * (⟪D k,Z j⟫_ℝ + ⟪Z k,D j⟫_ℝ)) / 2 =
      ((∑ j, ∑ k, g j k * ⟪Z k,D j⟫_ℝ) + ∑ j, ∑ k, g j k * ⟪D k,Z j⟫_ℝ) / 2
    simp only [mul_add,Finset.sum_add_distrib]
    rw [add_comm]
  linarith

/-- The frame acceleration trace on every chart is the restriction of a
single continuous function on the compact link. -/
theorem exists_continuous_modelLinkFrameAccelerationTrace (X : Γ → Vec d)
    (hX : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 X) :
    ∃ f : Γ → ℝ, Continuous f ∧ ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
      modelLinkFrameAccelerationTrace A X i p = f (A.param i p) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ,Vec l)) (n := ∞)
    (F := Vec l) (V := fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ)
  refine ⟨framePair A X Subtype.val,continuous_finsetSum _ (fun a _ => ?_),fun _ _ hp => framePair_trace A X hX hp⟩
  apply continuous_inner_mgradient
  · exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hX
  · exact (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp (A.contMDiff_subtype_val.of_le (by simp))

theorem modelLink_integral_frame_acceleration (hmin : is_minimal_spherical_link A)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (X : Γ → Vec d)
    (hX : letI := A.chartedSpace; ContMDiff (𝓘(ℝ,Vec l)) (𝓘(ℝ,Vec d)) 1 X) :
    (∑ i : Fin A.count, ∫ p in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) p).det *
      modelLinkFrameAccelerationTrace A X i p ∂(volume : Measure (Vec l))) =
      (l:ℝ) * ∫ θ, ⟪θ.val,X θ⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ) := ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := 𝓘(ℝ,Vec l)) (n := ∞)
    (F := Vec l) (V := fun θ : Γ => TangentSpace (𝓘(ℝ,Vec l)) θ)
  let f (a : Fin d) (θ : Γ) := X θ a
  let z (a : Fin d) (θ : Γ) := θ.val a
  have hf (a) : ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 (f a) := (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp hX
  have hz (a) : ContMDiff (𝓘(ℝ,Vec l)) 𝓘(ℝ) 1 (z a) :=
    (EuclideanSpace.proj (𝕜 := ℝ) a).contDiff.contMDiff.comp (A.contMDiff_subtype_val.of_le (by simp))
  have hC := fun a => continuous_inner_mgradient (hf a) (hz a)
  have hI (a) := integrable_continuous_link A (hC a)
  calc
    _ = ∑ i : Fin A.count, ∫ p in A.integrationCell i, Real.sqrt (linkChartMetric (A.param i) p).det *
          framePair A X Subtype.val (A.param i p) ∂(volume : Measure (Vec l)) := by
      refine Finset.sum_congr rfl fun i _ => setIntegral_congr_fun (A.measurableSet_integrationCell i) fun p hp => ?_
      rw [framePair_trace A X hX hp.1]
    _ = ∫ θ, framePair A X Subtype.val θ ∂A.riemannianVolume :=
      sum_chartCellIntegral_eq_integral A (integrable_continuous_link A (continuous_finsetSum _ fun a _ => hC a))
    _ = _ := by
      let F (a : Fin d) (θ : Γ) := inner ℝ (mgradient (𝓘(ℝ,Vec l)) (f a) θ) (mgradient (𝓘(ℝ,Vec l)) (z a) θ)
      change (∫ θ, ∑ a, F a θ ∂A.riemannianVolume) = _
      let P (a : Fin d) (θ : Γ) := f a θ * z a θ
      have hPI (a) : Integrable (P a) A.riemannianVolume :=
        integrable_continuous_link A ((hf a).continuous.mul (hz a).continuous)
      calc
        _ = ∑ a : Fin d, ∫ θ, F a θ ∂A.riemannianVolume :=
          integral_finsetSum _ (fun a _ => (hI a : Integrable (F a) A.riemannianVolume))
        _ = ∑ a : Fin d, (l:ℝ) * ∫ θ, P a θ ∂A.riemannianVolume :=
          Finset.sum_congr rfl fun a _ => modelLink_integral_gradient_position A hmin hs a (f a) (hf a)
        _ = (l:ℝ) * ∫ θ, ∑ a, P a θ ∂A.riemannianVolume := by
          rw [integral_finsetSum _ (fun a _ => hPI a),Finset.mul_sum]
        _ = _ := by
          apply congrArg ((l:ℝ) * ·)
          apply integral_congr_ae
          exact Filter.Eventually.of_forall fun θ => by simp only [P,f,z,PiLp.inner_apply,Real.inner_apply,mul_comm]

end
end Schauder.Analyticity
