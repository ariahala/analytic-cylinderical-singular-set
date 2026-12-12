import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjectionVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEmbeddedGraphCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphChartTransfer
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedChartJet
import Schauder.Geometry.Link.Jets.LinkProjectedSectionSecondDerivRecovery
import Schauder.Geometry.Link.Charts.LinkCompactInverseMetricEllipticity

/-! # The quasilinear equation for a minimal spherical graph height

Projecting away from the radial and chart tangent directions removes all
derivatives of the normalization factor. Subtracting the minimal base equation
then leaves a forcing involving only the first jet of the height.
-/

namespace Schauder.Analyticity

open Filter Set
open scoped BigOperators Topology InnerProductSpace ContDiff

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The coefficient of the coordinate Hessian in the projected mean-curvature
equation. Both factors depend only on the first jet of the chart. -/
def sphericalChartHessianCoefficient (x : Vec l → Γ) (p : Vec l) (a b : Fin l) :
    Vec d →L[ℝ] Vec d :=
  (linkChartMetric x p)⁻¹ a b •
    sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)

/-- The moving normal component of a normalized chart Hessian is the inverse
radius times the moving normal component of the original Hessian. -/
theorem sphericalChartNormalProjection_hessian_normalize {Y : Vec l → Vec d} {p : Vec l}
    (hY : ContDiffAt ℝ 2 Y p) (hp : Y p ≠ 0) (a b : Fin l) :
    let X := fun q => ‖Y q‖⁻¹ • Y q
    let P := sphericalChartNormalProjection (X p) (fderiv ℝ X p)
    P (chartPartial a (chartPartial b X) p) =
      ‖Y p‖⁻¹ • P (chartPartial a (chartPartial b Y) p) := by
  intro X P
  have hn : ‖Y p‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr hp)
  have hrad : P (X p) = 0 := by
    simpa only [one_smul, map_zero, add_zero] using
      sphericalChartNormalProjection_apply_radial_add_tangent (X p) (fderiv ℝ X p) 1 0
  have hPY : P (Y p) = 0 := by
    change P (‖Y p‖⁻¹ • Y p) = 0 at hrad
    rwa [map_smul, smul_eq_zero_iff_right hn] at hrad
  have hPG (j : Fin l) : P (chartPartial j Y p) = 0 := by
    have hz : P (chartPartial j X p) = 0 := by
      simpa only [P, chartPartial, zero_smul, zero_add] using
        sphericalChartNormalProjection_apply_radial_add_tangent (X p) (fderiv ℝ X p)
          0 (EuclideanSpace.single j (1 : ℝ))
    change P (chartPartial j (fun q => ‖Y q‖⁻¹ • Y q) p) = 0 at hz
    rwa [chartPartial_sphericalNormalization (hY.differentiableAt (by norm_num)) hp,
      sphericalNormalizationFirstChartJet, map_sub, map_smul, map_smul, hPY, smul_zero,
      sub_zero, smul_eq_zero_iff_right hn] at hz
  change P (chartPartial a (chartPartial b (fun q => ‖Y q‖⁻¹ • Y q)) p) = _
  rw [chartPartial_chartPartial_sphericalNormalization hY hp]
  simp only [sphericalNormalizationSecondChartJet, map_add, map_sub, map_smul, hPY, hPG,
    smul_zero, sub_zero, add_zero]

/-- Minimality of the normalized spherical graph gives a projected Hessian
equation for the unnormalized position in the original chart coordinates. -/
theorem sum_sphericalChartHessianCoefficient_unnormalized_eq_zero_of_isC2MinimalLinkGraph
    (A : LinkAtlas l Γ) (v : NormalSection Γ) (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v i
    let Y := fun q => (A.param i q).val + (v (A.param i q)).val
    ∑ a : Fin l, ∑ b : Fin l,
      sphericalChartHessianCoefficient x p a b (chartPartial a (chartPartial b Y) p) = 0 := by
  intro x Y
  have hY : ContDiffAt ℝ 2 Y p :=
    ((A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)).add
      (((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp))
  have hn : Y p ≠ 0 := by
    intro h
    have hz := Metric.mem_sphere.mp (hv.2.1 (mem_range_self (A.param i p)))
    change dist (‖Y p‖⁻¹ • Y p) 0 = 1 at hz
    simp [h] at hz
  let P := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
  have hH (a b : Fin l) : P (chartPartial a (linkChartVector x b) p) =
      ‖Y p‖⁻¹ • P (chartPartial a (chartPartial b Y) p) :=
    sphericalChartNormalProjection_hessian_normalize hY hn a b
  have hz := sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq_zero_of_isC2MinimalLinkGraph
    A hv hp
  change (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
    P (chartPartial a (linkChartVector x b) p)) = 0 at hz
  apply (smul_eq_zero_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr hn))).mp
  simpa only [sphericalChartHessianCoefficient, smul_apply, Finset.smul_sum,
    P, hH, smul_comm (‖Y p‖⁻¹)] using hz

private theorem chartHessian_add {f g : Vec l → Vec d} {p : Vec l}
    (hf : ContDiffAt ℝ 2 f p) (hg : ContDiffAt ℝ 2 g p) (a b : Fin l) :
    chartPartial a (chartPartial b (f + g)) p =
      chartPartial a (chartPartial b f) p + chartPartial a (chartPartial b g) p := by
  have h : chartPartial b (f + g) =ᶠ[𝓝 p] chartPartial b f + chartPartial b g := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with q hq hq'
    simp only [chartPartial, fderiv_add (hq.differentiableAt (by norm_num))
      (hq'.differentiableAt (by norm_num)), add_apply, Pi.add_apply]
  have hd {u : Vec l → Vec d} (hu : ContDiffAt ℝ 2 u p) :
      DifferentiableAt ℝ (chartPartial b u) p :=
    ((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  change fderiv ℝ _ p _ = _
  rw [h.fderiv_eq, fderiv_add (hd hf) (hd hg)]
  rfl

/-- The height of a minimal normal graph over a minimal link solves the
quasilinear projected equation. Its entire forcing is the change of the
first-jet coefficients applied to the fixed chart Hessian. -/
theorem c2MinimalLinkGraph_height_hessian_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (v : NormalSection Γ) (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v i
    let u := fun q => (v (A.param i q)).val
    let f := fun q => (A.param i q).val
    ∑ a : Fin l, ∑ b : Fin l,
      sphericalChartHessianCoefficient x p a b (chartPartial a (chartPartial b u) p) =
    ∑ a : Fin l, ∑ b : Fin l,
      (sphericalChartHessianCoefficient (A.param i) p a b -
        sphericalChartHessianCoefficient x p a b) (chartPartial a (chartPartial b f) p) := by
  intro x u f
  let K := sphericalChartHessianCoefficient x p
  let B := sphericalChartHessianCoefficient (A.param i) p
  have hnear := (A.param i).open_source.mem_nhds hp
  have hH (a b : Fin l) : chartPartial a (chartPartial b (f + u)) p =
      chartPartial a (chartPartial b f) p + chartPartial a (chartPartial b u) p :=
    chartHessian_add ((A.smooth_param i 2).contDiffAt hnear)
      (((hv.2.2 i).1).contDiffAt hnear) a b
  have hgraph := sum_sphericalChartHessianCoefficient_unnormalized_eq_zero_of_isC2MinimalLinkGraph A v hv hp
  change (∑ a : Fin l, ∑ b : Fin l, K a b (chartPartial a (chartPartial b (f + u)) p)) = 0 at hgraph
  simp only [hH, map_add, Finset.sum_add_distrib] at hgraph
  have hbase := (sphericalChartMeanCurvatureOfJet_eq A hp).trans
    ((coe_sphericalChartMeanCurvature (A.param i) p).trans
      ((A.linkMeanCurvatureTrace_eq_coord i ⟨p, hp⟩).symm.trans (hmin.2.2 i ⟨p, hp⟩)))
  change (∑ a : Fin l, ∑ b : Fin l, B a b (chartPartial a (chartPartial b f) p)) = 0 at hbase
  change _ = ∑ a : Fin l, ∑ b : Fin l, (B a b - K a b) _
  simp only [sub_apply, Finset.sum_sub_distrib, hbase, zero_sub]
  exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans hgraph)

/-- Lower-order terms after completing the projected graph equation in all
ambient components. The height enters through its value and differential. -/
def minimalLinkGraphChartForcing (A : LinkAtlas l Γ) (i : Fin A.count) {Λ : Set (Vec d)}
    (x : Vec l → Λ) (p : Vec l) (u : Vec d) (Du : Vec l →L[ℝ] Vec d) : Vec d :=
  let f := fun q => (A.param i q).val
  let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  ∑ a : Fin l, ∑ b : Fin l,
    ((sphericalChartHessianCoefficient (A.param i) p a b - sphericalChartHessianCoefficient x p a b)
        (chartPartial a (chartPartial b f) p) +
      (linkChartMetric x p)⁻¹ a b •
        ((chartPartial a (chartPartial b P) p) u +
          (chartPartial b P p) (Du (EuclideanSpace.single a 1)) +
          (chartPartial a P p) (Du (EuclideanSpace.single b 1))))

/-- The base normality coefficients multiplying the height and its first
derivatives in the forcing are smooth throughout the chart. -/
theorem contDiffOn_normalProjection_forcing_coefficients (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (a b : Fin l) :
    let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
    ContDiffOn ℝ ∞ (chartPartial b P) (A.param i).source ∧
      ContDiffOn ℝ ∞ (chartPartial a (chartPartial b P)) (A.param i).source := by
  intro P
  have hpart {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : Vec l → F}
      {m : ℕ} {q : Vec l} (hg : ContDiffAt ℝ (m + 1 : ℕ) g q) (j : Fin l) :
      ContDiffAt ℝ m (chartPartial j g) q :=
    (hg.fderiv_right (m := m) (by simp)).clm_apply contDiffAt_const
  constructor
  · exact contDiffOn_infty.mpr fun m q hq =>
      (hpart (A.contDiffAt_sphericalNormalProjection hsphere hq (m + 1)) b).contDiffWithinAt
  · exact contDiffOn_infty.mpr fun m q hq =>
      (hpart (hpart (A.contDiffAt_sphericalNormalProjection hsphere hq (m + 1 + 1)) b) a).contDiffWithinAt

/-- At the reference chart the lower-order forcing vanishes for zero height
and zero height derivative. -/
@[simp] theorem minimalLinkGraphChartForcing_zero (A : LinkAtlas l Γ) (i : Fin A.count) (p : Vec l) :
    minimalLinkGraphChartForcing A i (A.param i) p 0 0 = 0 := by
  simp [minimalLinkGraphChartForcing]

/-- Completing the missing normal components by differentiating the constraint
that the height is a base-normal section yields a single inverse-metric
Hessian trace multiplied by a perturbation of the identity. -/
theorem c2MinimalLinkGraph_height_trace_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (v : NormalSection Γ) (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v i
    let u := fun q => (v (A.param i q)).val
    let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
    let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
    (1 - (P - Q) : Vec d →L[ℝ] Vec d)
      (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
        chartPartial a (chartPartial b u) p) =
      minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p) := by
  intro x u P Q
  let T := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let H (a b : Fin l) := chartPartial a (chartPartial b u) p
  let C (a b : Fin l) := (chartPartial a (chartPartial b T) p) (u p) +
    (chartPartial b T p) (chartPartial a u p) + (chartPartial a T p) (chartPartial b u p)
  let M := (linkChartMetric x p)⁻¹
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  have hT : ContDiffAt ℝ 2 T p := A.contDiffAt_sphericalNormalProjection hunit hp 2
  have hu : ContDiffAt ℝ 2 u p := ((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hfixed : (fun q => T q (u q)) =ᶠ[𝓝 p] u :=
    Filter.Eventually.of_forall fun q => Submodule.starProjection_eq_self_iff.mpr
      (v (A.param i q)).property
  have hcomp (a b : Fin l) : H a b - P (H a b) = C a b :=
    sub_projected_second_fderiv_eq_of_eventually_fixed hT hu hfixed
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)
  have hsplit (a b : Fin l) : (1 - (P - Q) : Vec d →L[ℝ] Vec d) (H a b) =
      Q (H a b) + C a b := by
    rw [← hcomp]
    change H a b - (P (H a b) - Q (H a b)) = _
    abel
  let F (a b : Fin l) := (sphericalChartHessianCoefficient (A.param i) p a b -
    sphericalChartHessianCoefficient x p a b) (chartPartial a (linkChartVector (A.param i) b) p)
  have hgraph := c2MinimalLinkGraph_height_hessian_equation A hmin v hv hp
  change (∑ a : Fin l, ∑ b : Fin l, M a b • Q (H a b)) = ∑ a : Fin l, ∑ b : Fin l, F a b at hgraph
  change (1 - (P - Q) : Vec d →L[ℝ] Vec d) (∑ a : Fin l, ∑ b : Fin l, M a b • H a b) =
    ∑ a : Fin l, ∑ b : Fin l, (F a b + M a b • C a b)
  simp only [map_sum, map_smul, hsplit, smul_add, Finset.sum_add_distrib, hgraph]

/-- Any continuous function of the normalized graph first jet tends uniformly
to its base-chart value on a compact subchart as the height tends to zero in
coordinate value and first derivative. -/
theorem uniform_normalGraph_firstJet_on_compact_of_differentiableAt {E : Type*} [PseudoMetricSpace E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source)
    (F : Vec d × (Vec l →L[ℝ] Vec d) → E)
    (hF : ∀ p ∈ K, ContinuousAt F ((A.param i p).val, fderiv ℝ (fun q => (A.param i q).val) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ) (p : Vec l), p ∈ K →
      let u := fun q => (v (A.param i q)).val
      let x := fun q => (linkNormalGraphChart A v i q).val
      DifferentiableAt ℝ u p → ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
        dist (F ((A.param i p).val, fderiv ℝ (fun q => (A.param i q).val) p))
          (F (x p, fderiv ℝ x p)) < ε := by
  let f := fun q => (A.param i q).val
  let J := fun p => (f p, fderiv ℝ f p)
  let N := fun y : Vec d => ‖y‖⁻¹ • y
  let B := fun z : Vec d × (Vec l →L[ℝ] Vec d) => (N z.1, (fderiv ℝ N z.1).comp z.2)
  have hf (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 2 f p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsub hp))
  have hN (p : Vec l) : ContDiffAt ℝ 2 N (f p) :=
    (analyticAt_sphericalNormalization (hsphere (A.param i p))).contDiffAt
  have hNf : N ∘ f = f := by
    funext p
    change ‖(A.param i p).val‖⁻¹ • (A.param i p).val = _
    rw [hsphere, inv_one, one_smul]
  have hBfix (p : Vec l) (hp : p ∈ K) : B (J p) = J p := by
    apply Prod.ext
    · exact congrFun hNf p
    · have hd := (((hN p).differentiableAt (by decide)).hasFDerivAt.comp p
        ((hf p hp).differentiableAt (by decide)).hasFDerivAt).fderiv
      rw [hNf] at hd
      exact hd.symm
  have hJ : ContinuousOn J K := fun p hp => ((hf p hp).continuousAt.prodMk
    ((hf p hp).fderiv_right (m := 1) (by decide)).continuousAt).continuousWithinAt
  have hFB : ∀ z ∈ J '' K, ContinuousAt (F ∘ B) z := by
    rintro _ ⟨p, hp, rfl⟩
    have hfst : ContinuousAt (Prod.fst : Vec d × (Vec l →L[ℝ] Vec d) → Vec d) (J p) := continuousAt_fst
    have hcN : ContinuousAt (fun z : Vec d × (Vec l →L[ℝ] Vec d) => N z.1) (J p) :=
      (hN p).continuousAt.comp_of_eq hfst rfl
    have hcD : ContinuousAt (fun z : Vec d × (Vec l →L[ℝ] Vec d) => fderiv ℝ N z.1) (J p) :=
      ((hN p).fderiv_right (m := 1) (by decide)).continuousAt.comp_of_eq hfst rfl
    have hcB : ContinuousAt B (J p) := hcN.prodMk (hcD.clm_comp continuousAt_snd)
    apply ContinuousAt.comp _ hcB
    rw [hBfix p hp]
    exact hF p hp
  obtain ⟨δ, hδ, h⟩ := Metric.mem_uniformity_dist.mp
    ((hK.image_of_continuousOn hJ).uniformContinuousAt_of_continuousAt (F ∘ B) hFB
      (Metric.dist_mem_uniformity hε))
  refine ⟨δ, hδ, ?_⟩
  intro v p hp u x hd hu hDu
  let Z := (f p + u p, fderiv ℝ f p + fderiv ℝ u p)
  have hclose : dist (J p) Z < δ := by
    change dist (f p, fderiv ℝ f p) (f p + u p, fderiv ℝ f p + fderiv ℝ u p) < δ
    rw [Prod.dist_eq, max_lt_iff]
    simpa only [dist_eq_norm, sub_add_eq_sub_sub, sub_self, zero_sub, norm_neg] using And.intro hu hDu
  have hne : f p + u p ≠ 0 := by
    intro hz
    have hunit := Metric.mem_sphere.mp (linkDirection_mem_sphere v (A.param i p)
      (hsphere (A.param i p)))
    change dist (‖f p + u p‖⁻¹ • (f p + u p)) 0 = 1 at hunit
    simp [hz] at hunit
  have hZd := ((hf p hp).differentiableAt (by decide)).hasFDerivAt.add
    hd.hasFDerivAt
  have hNZ : DifferentiableAt ℝ N (f p + u p) :=
    ((differentiableAt_id.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul differentiableAt_id
  have hBZ : B Z = (x p, fderiv ℝ x p) := Prod.ext rfl (hNZ.hasFDerivAt.comp p hZd).fderiv.symm
  have he := h hclose (mem_image_of_mem J hp)
  change dist (F (B (J p))) (F (B Z)) < ε at he
  rwa [hBfix p hp, hBZ] at he

/-- The scalar inverse-metric principal coefficients of a normal graph are
uniformly elliptic on every compact subchart for sufficiently small C¹ heights.
The ellipticity and entrywise upper bounds depend only on the reference chart and compact set. -/
theorem uniform_normalGraph_inverseMetric_bounds_of_differentiableAt
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ c Λ : ℝ, 0 < δ ∧ 0 < c ∧ 0 < Λ ∧ ∀ (v : NormalSection Γ) (p : Vec l), p ∈ K →
      let u := fun q => (v (A.param i q)).val
      let x := linkNormalGraphChart A v i
      DifferentiableAt ℝ u p → ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
        (∀ ξ : Vec l, c * ‖ξ‖ ^ 2 ≤ ∑ a : Fin l, ∑ b : Fin l, ξ a * (linkChartMetric x p)⁻¹ a b * ξ b) ∧
        ∀ a b : Fin l, |(linkChartMetric x p)⁻¹ a b| ≤ Λ := by
  obtain ⟨c, hc, hbase⟩ := A.exists_pos_le_inverse_chartMetric_on_compact i hK hsub
  let f := fun q => (A.param i q).val
  let X := fun (z : Vec d × (Vec l →L[ℝ] Vec d)) (j : Fin l) => z.2 (EuclideanSpace.single j 1)
  let F := fun z (a b : Fin l) => (Matrix.gram ℝ (X z))⁻¹ a b
  have hF (p : Vec l) (hp : p ∈ K) : ContinuousAt F (f p, fderiv ℝ f p) := by
    have hX : ContinuousAt X (f p, fderiv ℝ f p) := by
      apply continuousAt_pi.mpr
      intro a
      exact continuousAt_snd.clm_apply continuousAt_const
    apply continuousAt_pi.mpr
    intro a
    apply continuousAt_pi.mpr
    intro b
    have hc := (analyticAt_inverseChartGram_apply A (hsub hp) a b).continuousAt.comp_of_eq hX rfl
    exact hc
  have hcont : ContinuousOn (fun p => F (f p, fderiv ℝ f p)) K := by
    intro p hp
    have hf : ContDiffAt ℝ 2 f p :=
      (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds (hsub hp))
    have hJ : ContinuousAt (fun q => (f q, fderiv ℝ f q)) p :=
      hf.continuousAt.prodMk ((hf.fderiv_right (m := 1) (by decide)).continuousAt)
    exact ((hF p hp).comp_of_eq hJ rfl).continuousWithinAt
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont
  let ε := (c / 2) / ((l : ℝ) ^ 2 + 1)
  have hε : 0 < ε := div_pos (half_pos hc) (by positivity)
  have hfactor : (l : ℝ) ^ 2 * ε ≤ c / 2 := by
    calc
      _ ≤ ((l : ℝ) ^ 2 + 1) * ε := mul_le_mul_of_nonneg_right (by linarith) hε.le
      _ = c / 2 := mul_div_cancel₀ _ (by positivity : (l : ℝ) ^ 2 + 1 ≠ 0)
  obtain ⟨δ, hδ, h⟩ :=
    uniform_normalGraph_firstJet_on_compact_of_differentiableAt A hsphere i hK hsub F hF hε
  refine ⟨δ, c / 2, ε + |B|, hδ, half_pos hc, add_pos_of_pos_of_nonneg hε (abs_nonneg _), ?_⟩
  intro v p hp u x hd hu hDu
  let M := fun a b : Fin l => (linkChartMetric (A.param i) p)⁻¹ a b
  let G := fun a b : Fin l => (linkChartMetric x p)⁻¹ a b
  have hdist : dist M G < ε := h v p hp hd hu hDu
  refine ⟨fun ξ => ?_, fun a b => ?_⟩
  · have hcoord (a b : Fin l) : |M a b - G a b| ≤ ε :=
      ((dist_le_pi_dist (M a) (G a) b).trans (dist_le_pi_dist M G a)).trans hdist.le
    have hcomp (a : Fin l) : |ξ a| ≤ ‖ξ‖ := PiLp.norm_apply_le ξ a
    have hterm (a b : Fin l) : ξ a * M a b * ξ b - ξ a * G a b * ξ b ≤ ε * ‖ξ‖ ^ 2 := by
      calc
        _ = ξ a * (M a b - G a b) * ξ b := by ring
        _ ≤ |ξ a * (M a b - G a b) * ξ b| := le_abs_self _
        _ = |ξ a| * |M a b - G a b| * |ξ b| := by rw [abs_mul, abs_mul]
        _ ≤ ‖ξ‖ * ε * ‖ξ‖ := mul_le_mul (mul_le_mul (hcomp a) (hcoord a b)
          (abs_nonneg _) (norm_nonneg _)) (hcomp b) (abs_nonneg _) (mul_nonneg (norm_nonneg _) hε.le)
        _ = _ := by ring
    have hdiff : (∑ a : Fin l, ∑ b : Fin l, ξ a * M a b * ξ b) -
        (∑ a : Fin l, ∑ b : Fin l, ξ a * G a b * ξ b) ≤ (c / 2) * ‖ξ‖ ^ 2 := by
      calc
        _ = ∑ a : Fin l, ∑ b : Fin l, (ξ a * M a b * ξ b - ξ a * G a b * ξ b) := by
          simp only [Finset.sum_sub_distrib]
        _ ≤ ∑ _a : Fin l, ∑ _b : Fin l, ε * ‖ξ‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hterm a b
        _ = ((l : ℝ) ^ 2 * ε) * ‖ξ‖ ^ 2 := by simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactor (sq_nonneg _)
    have h₀ : c * ‖ξ‖ ^ 2 ≤ ∑ a : Fin l, ∑ b : Fin l, ξ a * M a b * ξ b := hbase p hp ξ
    change c / 2 * ‖ξ‖ ^ 2 ≤ ∑ a : Fin l, ∑ b : Fin l, ξ a * G a b * ξ b
    linarith only [h₀, hdiff]
  · have hMG : ‖G‖ ≤ dist M G + ‖M‖ := by
      simpa only [dist_zero_right, dist_comm G M] using dist_triangle G M 0
    have hMB : ‖M‖ ≤ |B| := (hB p hp).trans (le_abs_self _)
    exact ((norm_le_pi_norm (G a) b).trans (norm_le_pi_norm G a)).trans
      (hMG.trans (add_le_add hdist.le hMB))

/-- Uniform lower ellipticity for a graph height differentiable at the point. -/
theorem uniform_normalGraph_inverseMetric_lower_bound_of_differentiableAt
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (v : NormalSection Γ) (p : Vec l), p ∈ K →
      let u := fun q => (v (A.param i q)).val
      let x := linkNormalGraphChart A v i
      DifferentiableAt ℝ u p → ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ → ∀ ξ : Vec l,
      c * ‖ξ‖ ^ 2 ≤ ∑ a : Fin l, ∑ b : Fin l, ξ a * (linkChartMetric x p)⁻¹ a b * ξ b := by
  obtain ⟨δ, c, Λ, hδ, hc, _, h⟩ :=
    uniform_normalGraph_inverseMetric_bounds_of_differentiableAt A hsphere i hK hsub
  exact ⟨δ, c, hδ, hc, fun v p hp hd hu hDu => (h v p hp hd hu hDu).1⟩

/-- Uniform first-jet smallness keeps the graph and base normal projections
within unit operator distance on a compact subchart. -/
theorem uniform_normalGraph_projection_gap_lt_one
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ) (p : Vec l), p ∈ K →
      let u := fun q => (v (A.param i q)).val
      let x := fun q => (linkNormalGraphChart A v i q).val
      DifferentiableAt ℝ u p → ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
        ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
          sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1 := by
  let f := fun q => (A.param i q).val
  let proj := fun z : Vec d × (Vec l →L[ℝ] Vec d) => sphericalChartNormalProjection z.1 z.2
  have hproj (p : Vec l) (hp : p ∈ K) : ContinuousAt proj (f p, fderiv ℝ f p) :=
    (analyticAt_sphericalChartNormalProjection (f p) (fderiv ℝ f p) (hsphere _)
      (A.regular_param i p (hsub hp)) (A.inner_chartDerivative_radial_eq_zero hsphere (hsub hp))).continuousAt
  obtain ⟨δ, hδ, h⟩ := uniform_normalGraph_firstJet_on_compact_of_differentiableAt
    A hsphere i hK hsub proj hproj zero_lt_one
  refine ⟨δ, hδ, ?_⟩
  intro v p hp u x hd hu hDu
  let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
  have hbase : P = proj (f p, fderiv ℝ f p) := congrArg (fun W : Submodule ℝ (Vec d) => W.starProjection)
    (sphericalNormalFiber_eq_orthogonal_radialChartDerivative A (hsub hp))
  change ‖P - proj (x p, fderiv ℝ x p)‖ < 1
  rw [hbase, ← dist_eq_norm]
  exact h v p hp hd hu hDu

/-- On a compact subchart the full ambient height satisfies an equation with
scalar principal coefficients, the inverse metric of the actual graph.
The right hand side depends on the height only through its first jet. -/
theorem c2MinimalLinkGraph_height_scalar_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : NormalSection Γ), isC2MinimalLinkGraph A v →
      ∀ p ∈ K, let x := linkNormalGraphChart A v i
               let J := ((x p).val, fderiv ℝ (fun q => (x q).val) p)
               let u := fun q => (v (A.param i q)).val
               let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
               ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
               ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
                   chartPartial a (chartPartial b u) p =
                 (Ring.inverse (1 - (P - sphericalChartNormalProjection J.1 J.2)))
                   (minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p)) := by
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  obtain ⟨δ, hδ, hgap⟩ := uniform_normalGraph_projection_gap_lt_one A hunit i hK hsub
  refine ⟨δ, hδ, ?_⟩
  intro v hv p hp x J u P hu hDu
  let L : Vec d →L[ℝ] Vec d := 1 - (P - sphericalChartNormalProjection J.1 J.2)
  have hd : DifferentiableAt ℝ u p :=
    (((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds (hsub hp))).differentiableAt
      (by decide)
  have hL : IsUnit L := by
    have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
    exact isUnit_one_sub_of_norm_lt_one (hgap v p hp hd hu hDu)
  have htrace := c2MinimalLinkGraph_height_trace_equation A hmin v hv (hsub hp)
  let tr := ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
    chartPartial a (chartPartial b u) p
  change L tr = _ at htrace
  change tr = (Ring.inverse L) _
  rw [← htrace]
  change tr = (Ring.inverse L * L) tr
  rw [Ring.inverse_mul_cancel _ hL]
  rfl

/-- The smooth-section specialization of `sum_sphericalChartHessianCoefficient_unnormalized_eq_zero_of_isC2MinimalLinkGraph`. -/
theorem sum_sphericalChartHessianCoefficient_unnormalized_eq_zero
    (A : LinkAtlas l Γ) (v : SmoothNormalSection A) (hv : isMinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v.val i
    let Y := fun q => (A.param i q).val + (v.val (A.param i q)).val
    ∑ a : Fin l, ∑ b : Fin l,
      sphericalChartHessianCoefficient x p a b (chartPartial a (chartPartial b Y) p) = 0 :=
  sum_sphericalChartHessianCoefficient_unnormalized_eq_zero_of_isC2MinimalLinkGraph A v.val
    (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv) hp

/-- The smooth-section specialization of `c2MinimalLinkGraph_height_hessian_equation`. -/
theorem minimalLinkGraph_height_hessian_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (v : SmoothNormalSection A) (hv : isMinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v.val i
    let u := fun q => (v.val (A.param i q)).val
    let f := fun q => (A.param i q).val
    ∑ a : Fin l, ∑ b : Fin l,
      sphericalChartHessianCoefficient x p a b (chartPartial a (chartPartial b u) p) =
    ∑ a : Fin l, ∑ b : Fin l,
      (sphericalChartHessianCoefficient (A.param i) p a b -
        sphericalChartHessianCoefficient x p a b) (chartPartial a (chartPartial b f) p) :=
  c2MinimalLinkGraph_height_hessian_equation A hmin v.val
    (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv) hp

/-- The smooth-section specialization of `c2MinimalLinkGraph_height_trace_equation`. -/
theorem minimalLinkGraph_height_trace_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A)
    (v : SmoothNormalSection A) (hv : isMinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v.val i
    let u := fun q => (v.val (A.param i q)).val
    let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
    let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun q => (x q).val) p)
    (1 - (P - Q) : Vec d →L[ℝ] Vec d)
      (∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
        chartPartial a (chartPartial b u) p) =
      minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p) :=
  c2MinimalLinkGraph_height_trace_equation A hmin v.val
    (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv) hp

/-- The smooth-section specialization of `uniform_normalGraph_firstJet_on_compact_of_differentiableAt`. -/
theorem uniform_normalGraph_firstJet_on_compact {E : Type*} [PseudoMetricSpace E]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source)
    (F : Vec d × (Vec l →L[ℝ] Vec d) → E)
    (hF : ∀ p ∈ K, ContinuousAt F ((A.param i p).val, fderiv ℝ (fun q => (A.param i q).val) p))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : SmoothNormalSection A) (p : Vec l), p ∈ K →
      let u := fun q => (v.val (A.param i q)).val
      let x := fun q => (linkNormalGraphChart A v.val i q).val
      ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
        dist (F ((A.param i p).val, fderiv ℝ (fun q => (A.param i q).val) p))
          (F (x p, fderiv ℝ x p)) < ε := by
  obtain ⟨δ, hδ, h⟩ := uniform_normalGraph_firstJet_on_compact_of_differentiableAt
    A hsphere i hK hsub F hF hε
  refine ⟨δ, hδ, ?_⟩
  intro v p hp
  exact h v.val p hp (((v.property i 1).contDiffAt
    ((A.param i).open_source.mem_nhds (hsub hp))).differentiableAt (by decide))

/-- The smooth-section specialization of `uniform_normalGraph_inverseMetric_lower_bound_of_differentiableAt`. -/
theorem uniform_normalGraph_inverseMetric_lower_bound
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ (v : SmoothNormalSection A) (p : Vec l), p ∈ K →
      let u := fun q => (v.val (A.param i q)).val
      let x := linkNormalGraphChart A v.val i
      ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ → ∀ ξ : Vec l,
      c * ‖ξ‖ ^ 2 ≤ ∑ a : Fin l, ∑ b : Fin l, ξ a * (linkChartMetric x p)⁻¹ a b * ξ b := by
  obtain ⟨δ, c, hδ, hc, h⟩ := uniform_normalGraph_inverseMetric_lower_bound_of_differentiableAt
    A hsphere i hK hsub
  refine ⟨δ, c, hδ, hc, ?_⟩
  intro v p hp
  exact h v.val p hp (((v.property i 1).contDiffAt
    ((A.param i).open_source.mem_nhds (hsub hp))).differentiableAt (by decide))

/-- The smooth-section specialization of `c2MinimalLinkGraph_height_scalar_equation`. -/
theorem minimalLinkGraph_height_scalar_equation
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsub : K ⊆ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (v : SmoothNormalSection A), isMinimalLinkGraph A v →
      ∀ p ∈ K, let x := linkNormalGraphChart A v.val i
               let J := ((x p).val, fderiv ℝ (fun q => (x q).val) p)
               let u := fun q => (v.val (A.param i q)).val
               let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
               ‖u p‖ < δ → ‖fderiv ℝ u p‖ < δ →
               ∑ a : Fin l, ∑ b : Fin l, (linkChartMetric x p)⁻¹ a b •
                   chartPartial a (chartPartial b u) p =
                 (Ring.inverse (1 - (P - sphericalChartNormalProjection J.1 J.2)))
                   (minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p)) := by
  obtain ⟨δ, hδ, h⟩ := c2MinimalLinkGraph_height_scalar_equation A hmin i hK hsub
  exact ⟨δ, hδ, fun v hv => h v.val (isC2MinimalLinkGraph_of_isMinimalLinkGraph A v hv)⟩

end

end Schauder.Analyticity
