import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderConeIntegral
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderTangentTrace
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalAreaCells
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonChartCoordinateVolume

/-! # The constant-cylinder first variation in physical chart coordinates -/

namespace Schauder.Analyticity

open Set MeasureTheory Metric Filter
open scoped InnerProductSpace ENNReal

noncomputable section

variable {d l k n : ℕ} {Γ : Set (Vec d)}

open private LinkAtlas.isFiniteMeasure_riemannianVolume
  from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

private theorem integrableOn_linkChartDensity (A : LinkAtlas l Γ) (i : Fin A.count) :
    IntegrableOn (fun x => Real.sqrt (linkChartMetric (A.param i) x).det) (A.integrationCell i) := by
  let := LinkAtlas.isFiniteMeasure_riemannianVolume A
  let J := fun x => Real.sqrt (linkChartMetric (A.param i) x).det
  have hS := A.measurableSet_integrationCell i
  have hsub : A.integrationCell i ⊆ (A.param i).source := fun _ hx => hx.1
  refine ⟨((A.continuousOn_chartDensity i).mono hsub).aestronglyMeasurable hS, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.sqrt_nonneg (linkChartMetric (A.param i) x).det)]
  have h := A.setLIntegral_riemannianVolume_param_image (i := i) hS hsub (fun _ => 1)
  simp only [setLIntegral_one, mul_one] at h
  rw [← h]
  exact measure_lt_top _ _

private theorem integrableOn_cylinderChartDensity (A : LinkAtlas l Γ) (i : Fin A.count)
    {F : Point n × Γ → ℝ} (hF : Continuous F) (hc : HasCompactSupport F) :
    IntegrableOn (fun z : Point n × Vec l => Real.sqrt (linkChartMetric (A.param i) z.2).det *
      F (z.1, A.param i z.2)) ((Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ A.integrationCell i) := by
  let J := fun x => Real.sqrt (linkChartMetric (A.param i) x).det
  let K := Prod.fst '' tsupport F
  have hK := hc.image continuous_fst
  obtain ⟨C, hC⟩ := hF.norm.bddAbove_range_of_hasCompactSupport hc.norm
  have hconst : IntegrableOn (fun _ : Point n => C) K := integrableOn_const hK.measure_lt_top.ne
  have hI := (hconst.integrable_indicator hK.measurableSet).mul_prod (integrableOn_linkChartDensity A i)
  have hS := A.measurableSet_integrationCell i
  have hg : ContinuousOn (fun z : Point n × Vec l => J z.2 * F (z.1, A.param i z.2))
      (univ ×ˢ A.integrationCell i) := by
    have hsub : A.integrationCell i ⊆ (A.param i).source := fun _ hx => hx.1
    have hz : MapsTo (Prod.snd : Point n × Vec l → Vec l)
        (univ ×ˢ A.integrationCell i) (A.param i).source := fun _ hz => hsub hz.2
    exact ((A.continuousOn_chartDensity i).comp continuous_snd.continuousOn hz).mul
      (hF.continuousOn.comp (continuous_fst.continuousOn.prodMk
        ((A.param i).continuousOn.comp continuous_snd.continuousOn hz)) (mapsTo_univ _ _))
  have hI' : IntegrableOn (fun z : Point n × Vec l => J z.2 * F (z.1, A.param i z.2))
      ((univ : Set (Point n)) ×ˢ A.integrationCell i) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    apply hI.mono'
    · have hmeas := hg.aestronglyMeasurable (MeasurableSet.univ.prod hS) (μ := volume)
      simpa only [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ] using hmeas
    · apply Eventually.of_forall
      intro z
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
      by_cases hp : z.1 ∈ K
      · rw [indicator_of_mem hp]
        exact mul_le_mul_of_nonneg_right (hC (mem_range_self (z.1, A.param i z.2))) (Real.sqrt_nonneg _)
      · have hz : F (z.1, A.param i z.2) = 0 := by
          by_contra hn
          exact hp ⟨_, subset_tsupport F hn, rfl⟩
        simp only [indicator_of_notMem hp, hz, abs_zero, zero_mul, le_refl]
  exact hI'.mono_set (prod_mono (subset_univ _) Subset.rfl)

private theorem integral_cylinder_product_reorder {μ₁ : Measure ℝ} {μ₂ : Measure (Vec n)}
    {μ₃ : Measure (Vec l)} [SFinite μ₁] [SFinite μ₂] [SFinite μ₃]
    (F : (ℝ × Vec n) × Vec l → ℝ) (hF : Integrable F ((μ₁.prod μ₂).prod μ₃)) :
    Integrable (fun y => ∫ x, ∫ r, F ((r, y), x) ∂μ₁ ∂μ₃) μ₂ ∧
      (∫ z, F z ∂((μ₁.prod μ₂).prod μ₃)) = ∫ y, ∫ x, ∫ r, F ((r, y), x) ∂μ₁ ∂μ₃ ∂μ₂ := by
  let e : Vec n × (Vec l × ℝ) ≃ᵐ (ℝ × Vec n) × Vec l :=
    (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm
  have he : MeasurePreserving e (μ₂.prod (μ₃.prod μ₁)) ((μ₁.prod μ₂).prod μ₃) :=
    (measurePreserving_prodAssoc μ₁ μ₂ μ₃).symm.comp
      (Measure.measurePreserving_swap.comp (measurePreserving_prodAssoc μ₂ μ₃ μ₁).symm)
  have h := he.integrable_comp_of_integrable hF
  have heq : (fun y => ∫ q, (F ∘ e) (y,q) ∂(μ₃.prod μ₁)) =ᵐ[μ₂]
      fun y => ∫ x, ∫ r, F ((r, y), x) ∂μ₁ ∂μ₃ := by
    filter_upwards [h.prod_right_ae] with y hy
    exact integral_prod _ hy
  refine ⟨h.integral_prod_left.congr heq, ?_⟩
  calc
    _ = ∫ z, (F ∘ e) z ∂(μ₂.prod (μ₃.prod μ₁)) := (he.integral_comp' F).symm
    _ = _ := (integral_prod _ h).trans (integral_congr_ae heq)

private theorem linkCylinderAxialDivergence_eq_zero_of_transverse
    {X : Vec d × Vec n → Vec d × Vec n} (hX : ∀ z, (X z).2 = 0) (x : Vec d) (y : Vec n) :
    linkCylinderAxialDivergence X x y = 0 := by
  unfold linkCylinderAxialDivergence
  rw [show (fun z : Vec n => (X (x, z)).2) = fun _ => 0 from funext fun _ => hX _]
  simp

/-- Reordering the angular, radial and spine integrals of a transverse
ambient test gives the split first variation of the translated cylinder. -/
theorem sum_integral_linkCylinderChartDensity_eq_firstVariation
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (a : Vec d)
    {X : Vec d × Vec n → Vec d × Vec n} (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X)
    (ht : ∀ z, (X z).2 = 0) :
    (∑ i, ∫ z in (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) z.2).det *
        (z.1.1 ^ l * linkCylinderPointDivergence a X (A.param i z.2) z.1)) =
      linkCylinderFirstVariation A a X := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let F (z : Point n × Γ) := z.1.1 ^ l * linkCylinderPointDivergence a X z.2 z.1
  have hF : Continuous F := (continuous_fst.fst.pow l).mul
    (continuous_linkCylinderPointDivergence a X hX (continuous_linkTangentProjection A))
  have hFc : HasCompactSupport F := (hasCompactSupport_linkCylinderPointDivergence a X hs hX hc).mul_left
  let g (i : Fin A.count) (z : Point n × Vec l) :=
    Real.sqrt (linkChartMetric (A.param i) z.2).det * F (z.1, A.param i z.2)
  have hg (i : Fin A.count) := integrableOn_cylinderChartDensity A i hF hFc
  have hcell (i : Fin A.count) :
      Integrable (fun y : Vec n => ∫ x in A.integrationCell i, ∫ r in Ioi (0 : ℝ), g i ((r,y),x)) ∧
        (∫ z in (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ A.integrationCell i, g i z) =
          ∫ y : Vec n, ∫ x in A.integrationCell i, ∫ r in Ioi (0 : ℝ), g i ((r,y),x) := by
    simp only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict,
      Measure.restrict_univ] at hg ⊢
    exact integral_cylinder_product_reorder (g i) (hg i)
  change (∑ i, ∫ z in (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ A.integrationCell i, g i z) = _
  calc
    _ = ∑ i, ∫ y : Vec n, ∫ x in A.integrationCell i, ∫ r in Ioi (0 : ℝ), g i ((r,y),x) :=
      Finset.sum_congr rfl fun i _ => (hcell i).2
    _ = ∫ y : Vec n, ∑ i, ∫ x in A.integrationCell i, ∫ r in Ioi (0 : ℝ), g i ((r,y),x) :=
      (integral_finsetSum _ (fun i _ => (hcell i).1)).symm
    _ = _ := by
      simp only [linkCylinderFirstVariation, linkConeFirstVariation, linkCylinderAxialDivergence_eq_zero_of_transverse ht,
        integral_zero, mul_zero, Finset.sum_const_zero, add_zero, g, F, linkCylinderPointDivergence,
        integral_const_mul]

variable {A : LinkAtlas l Γ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

set_option cleanup.letToHave false in
/-- The sum of the actual Gram first variations in the physical chart
coordinates is the split first variation of the exact constant cylinder.
The test can be given by its chart velocities, realized by one transverse
ambient field. -/
theorem sum_integral_simonConstantCylinderChartVariation_eq_firstVariation
    (v : E → NormalSection Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1)
    (a : Vec d) (b : E) (w : SmoothNormalSection A) (hw : isMinimalLinkGraph A w)
    (hv : v b = w.val) (X : Vec d × Vec n → Vec d × Vec n) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (ht : ∀ z, (X z).2 = 0)
    (V : Fin A.count → Vec (k+n) → Vec (d+n))
    (hV : ∀ i, EqOn ((splitCoords d n).symm ∘ X ∘ splitCoords d n ∘
      simonConstantCylinderChart (A := A) v hk i a b) (V i)
      ((simonEuclideanChartCoords n hk) ⁻¹' ((Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ (A.param i).source))) :
    (∑ i, ∫ z in simonChartIntegrationCell A hk (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
        (fderiv ℝ (V i) z)) = linkCylinderFirstVariation (deformedLinkAtlas A w hw) a X := by
  let T := simonEuclideanChartCoords n hk
  let B := deformedLinkAtlas A w hw
  let P := Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))
  have hP : IsOpen P := isOpen_Ioi.prod isOpen_univ
  have hunit (θ : range (linkDirection w.val)) : ‖θ.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hw.2.2.choose_spec.1.2.1 θ.property)
  have hDivergence (i : Fin A.count) (x : Vec l) (p : Point n) :
      linkCylinderPointDivergence a X (linkNormalGraphPoint (v b) (A.param i x)) p =
        linkCylinderPointDivergence a X (B.param i x) p := by
    calc
      _ = linkCylinderPointDivergence a X (linkNormalGraphPoint w.val (A.param i x)) p :=
        congrArg (fun u : NormalSection Γ => linkCylinderPointDivergence a X
          (linkNormalGraphPoint u (A.param i x)) p) hv
      _ = _ := congrArg (fun θ : range (linkDirection w.val) => linkCylinderPointDivergence a X θ p)
        (Subtype.ext rfl)
  have hDensity (i : Fin A.count) (x : Vec l) :
      regularChartJacobian (fderiv ℝ (fun y => linkDirection (v b) (A.param i y)) x) =
        Real.sqrt (linkChartMetric (B.param i) x).det := by
    calc
      _ = regularChartJacobian (fderiv ℝ (fun y => linkDirection w.val (A.param i y)) x) :=
        congrArg (fun u : NormalSection Γ =>
          regularChartJacobian (fderiv ℝ (fun y => linkDirection u (A.param i y)) x)) hv
      _ = _ := rfl
  let g (i : Fin A.count) (z : Point n × Vec l) :=
    Real.sqrt (linkChartMetric (B.param i) z.2).det *
      (z.1.1 ^ l * linkCylinderPointDivergence a X (B.param i z.2) z.1)
  have hcell (i : Fin A.count) :
      (∫ z in simonChartIntegrationCell A hk P i,
        fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
          (fderiv ℝ (V i) z)) = ∫ z in P ×ˢ A.integrationCell i, g i z := by
    refine (setIntegral_congr_fun (measurableSet_simonChartIntegrationCell A hk hP.measurableSet i) ?_).trans
      ((volumePreserving_simonEuclideanChartCoords n hk).setIntegral_preimage_emb
        T.toHomeomorph.toMeasurableEquiv.measurableEmbedding _ _)
    intro z hz
    have hsrc : (T z).2 ∈ (A.param i).source := hz.2.1
    have hΩ : IsOpen (T ⁻¹' (P ×ˢ (A.param i).source)) :=
      (hP.prod (A.param i).open_source).preimage T.continuous
    have he := (hV i).eventuallyEq_of_mem (hΩ.mem_nhds ⟨hz.1,hsrc⟩)
    have hΘ : ContDiffAt ℝ 2 (fun q => linkDirection (v b) (A.param i q)) (T z).2 := by
      rw [hv]
      exact ((B.smooth_param i 2).contDiffAt ((B.param i).open_source.mem_nhds
        ((deformedLinkAtlas_source A w hw i).symm ▸ hsrc)))
    have hEmbed : Topology.IsEmbedding (linkDirection (v b)) := hv.symm ▸ hw.1
    have hReg : Function.Injective (fderiv ℝ (fun q => linkDirection (v b) (A.param i q)) (T z).2) := by
      rw [hv]
      exact hw.2.1 i _ hsrc
    change fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
      (fderiv ℝ (V i) z) = g i (T z)
    rw [fderiv_regularChartJacobian_simonConstantCylinderChart v hk i a b z hs hz.1.1 hsrc
      hEmbed hΘ hReg X (V i) (hX.differentiable one_ne_zero _) he]
    rw [hDensity i, hDivergence i]
    unfold g
    ac_rfl
  calc
    _ = ∑ i, ∫ z in P ×ˢ A.integrationCell i, g i z := Finset.sum_congr rfl fun i _ => hcell i
    _ = _ := by
      rw [← sum_integral_linkCylinderChartDensity_eq_firstVariation B hunit a hX hc ht]
      apply Finset.sum_congr rfl
      intro i _
      rw [show B.integrationCell i = A.integrationCell i from deformedLinkAtlas_integrationCell A w hw i]

/-- Every transverse ambient variation of the translated minimal cylinder
has zero total physical chart first variation. -/
theorem sum_integral_simonConstantCylinderChartVariation_eq_zero
    (v : E → NormalSection Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1)
    (a : Vec d) (b : E) (w : SmoothNormalSection A) (hw : isMinimalLinkGraph A w)
    (hv : v b = w.val) (X : Vec d × Vec n → Vec d × Vec n) (hX : ContDiff ℝ 1 X)
    (hc : HasCompactSupport X) (ht : ∀ z, (X z).2 = 0)
    (V : Fin A.count → Vec (k+n) → Vec (d+n))
    (hV : ∀ i, EqOn ((splitCoords d n).symm ∘ X ∘ splitCoords d n ∘
      simonConstantCylinderChart (A := A) v hk i a b) (V i)
      ((simonEuclideanChartCoords n hk) ⁻¹' ((Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) ×ˢ (A.param i).source))) :
    ∑ i, ∫ z in simonChartIntegrationCell A hk (Ioi (0 : ℝ) ×ˢ (univ : Set (Vec n))) i,
      fderiv ℝ regularChartJacobian (fderiv ℝ (simonConstantCylinderChart (A := A) v hk i a b) z)
        (fderiv ℝ (V i) z) = 0 := by
  rw [sum_integral_simonConstantCylinderChartVariation_eq_firstVariation v hs hk a b w hw hv X hX hc ht V hV]
  exact linkCylinderFirstVariation_eq_zero _ (is_stationary_link_cone_deformedLinkAtlas A w hw) a hX hc

end

end Schauder.Analyticity
