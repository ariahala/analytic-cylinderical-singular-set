import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureResidual
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartScalarResidualVariation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-! # The moving scalar-principal curvature derivative in one chart -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Set
open scoped BigOperators ContDiff Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem chartPartial_add_smul {u v : Vec l → Vec d} {p : Vec l}
    (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) (a : Fin l) (t : ℝ) :
    chartPartial a (fun q => u q + t • v q) p =
      chartPartial a u p + t • chartPartial a v p := by
  have h := hu.hasFDerivAt.add (hv.hasFDerivAt.const_smul t)
  change HasFDerivAt (fun q => u q + t • v q) _ p at h
  exact congrArg (fun L : Vec l →L[ℝ] Vec d => L (EuclideanSpace.single a 1)) h.fderiv

private theorem chartHessian_affine {u v : Vec l → Vec d} {p : Vec l}
    (hu : ContDiffAt ℝ 2 u p) (hv : ContDiffAt ℝ 2 v p) (a b : Fin l) (t : ℝ) :
    chartPartial a (chartPartial b (fun q => u q + t • v q)) p =
      chartPartial a (chartPartial b u) p + t • chartPartial a (chartPartial b v) p := by
  have he : chartPartial b (fun q => u q + t • v q) =ᶠ[𝓝 p]
      (fun q => chartPartial b u q + t • chartPartial b v q) := by
    filter_upwards [hu.eventually (by simp), hv.eventually (by simp)] with q hU hV
    exact chartPartial_add_smul (hU.differentiableAt (by norm_num))
      (hV.differentiableAt (by norm_num)) b t
  have hd {f : Vec l → Vec d} (hf : ContDiffAt ℝ 2 f p) :
      DifferentiableAt ℝ (chartPartial b f) p :=
    ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)
  rw [chartPartial_congr_eventuallyEq he]
  exact chartPartial_add_smul (hd hu) (hd hv) a t

private abbrev HeightChartJet (l d : ℕ) := Vec l × Vec d × (Vec l →L[ℝ] Vec d)

set_option maxHeartbeats 2800000 in
/-- An affine variation of the height gives the scalar inverse-metric
principal operator, the first-jet coefficient variation, and the transformed
projected curvature derivative at the minimal base graph. -/
theorem exists_minimalLinkGraph_chart_linearized_residual
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (v : NormalSection Γ)
    (hv : isC2MinimalLinkGraph A v) (i : Fin A.count) :
    ∃ (a : Fin l → Fin l → HeightChartJet l d → ℝ)
      (F : HeightChartJet l d → Vec d) (B : HeightChartJet l d → Vec d →L[ℝ] Vec d),
    let U := fun p => (v (A.param i p)).val
    let x := fun p => (linkNormalGraphChart A v i p).val
    let J := fun p => (p, U p, fderiv ℝ U p)
    (∀ p ∈ (A.param i).source,
      ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
        sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1 →
      (∀ m n, a m n (J p) = (linkChartMetric (linkNormalGraphChart A v i) p)⁻¹ m n ∧
        ContDiffAt ℝ ∞ (a m n) (J p)) ∧ ContDiffAt ℝ ∞ F (J p) ∧ ContDiffAt ℝ ∞ B (J p)) ∧
    ∀ (w : NormalSection Γ) (p : Vec l), p ∈ (A.param i).source →
      let V := fun q => (w (A.param i q)).val
      let dJ := ((0 : Vec l), V p, fderiv ℝ V p)
      let xₜ (t : ℝ) := fun q => (linkNormalGraphChart A (v + t • w) i q).val
      let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
      let G (t : ℝ) := (projectedLinkMeanCurvatureInChart A (v + t • w) i p).val
      ‖P - sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1 →
      ContDiffAt ℝ 2 V p →
      (∀ᶠ t in 𝓝 (0 : ℝ), Topology.IsEmbedding (linkDirection (v + t • w)) ∧
        Function.Injective (fderiv ℝ (xₜ t) p) ∧
        ‖P - sphericalChartNormalProjection (xₜ t p) (fderiv ℝ (xₜ t) p)‖ < 1) →
      ∀ g, HasDerivAt G g 0 →
      (∑ m : Fin l, ∑ n : Fin l, a m n (J p) • chartPartial m (chartPartial n V) p) +
        (∑ m : Fin l, ∑ n : Fin l, fderiv ℝ (a m n) (J p) dJ •
          chartPartial m (chartPartial n U) p) = fderiv ℝ F (J p) dJ + B (J p) g := by
  obtain ⟨a, F, B, hGeom, hSmooth⟩ :=
    exists_minimalLinkGraph_chart_smooth_curvature_data A hmin hv i
  have hsphere (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  refine ⟨a, F, B, ?_⟩
  intro U x J
  constructor
  · intro p hp hgap
    have hd : DifferentiableAt ℝ U p :=
      (((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt (by norm_num)
    obtain ⟨ha, _, _⟩ := hGeom v p hp hd
    obtain ⟨hda, hdF, hdB⟩ := hSmooth p hp hgap
    exact ⟨fun m n => ⟨ha m n, hda m n⟩, hdF, hdB⟩
  intro w p hp V dJ xₜ P G hgap hV hnear g hg
  have hU : ContDiffAt ℝ 2 U p :=
    ((hv.2.2 i).1).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hFchart : ContDiffAt ℝ 2 (fun q => (A.param i q).val) p :=
    (A.smooth_param i 2).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hG0 : G 0 = 0 := by
    have hz := congrArg Subtype.val (projectedLinkMeanCurvatureInChart_eq_zero_of_isC2MinimalLinkGraph
      A hv hp)
    simpa only [G, zero_smul, add_zero, ZeroMemClass.coe_zero] using hz
  have hs := hSmooth p hp hgap
  let baseH (mn : Fin l × Fin l) := chartPartial mn.1 (chartPartial mn.2 U) p
  let diffH (mn : Fin l × Fin l) := chartPartial mn.1 (chartPartial mn.2 V) p
  have he : ∀ᶠ t in 𝓝 (0 : ℝ),
      (∑ mn : Fin l × Fin l, a mn.1 mn.2 (J p + t • dJ) • (baseH mn + t • diffH mn)) =
        F (J p + t • dJ) + B (J p + t • dJ) (G t) := by
    filter_upwards [hnear] with t ht
    let s := v + t • w
    let u := fun q => (s (A.param i q)).val
    let y := fun q => (A.param i q).val + u q
    let Q := sphericalChartNormalProjection (xₜ t p) (fderiv ℝ (xₜ t) p)
    let L : Vec d →L[ℝ] Vec d := 1 - (P - Q)
    let R : Vec d →L[ℝ] Vec d := 1 - (Q - P)
    let T := ∑ m : Fin l, ∑ n : Fin l, (linkChartMetric (linkNormalGraphChart A s i) p)⁻¹ m n •
      chartPartial m (chartPartial n u) p
    have hu : ContDiffAt ℝ 2 u p := hU.add (hV.const_smul t)
    have hJet : (p, u p, fderiv ℝ u p) = J p + t • dJ := by
      refine Prod.ext (by simp [J, dJ]) (Prod.ext rfl ?_)
      change fderiv ℝ (fun q => U q + t • V q) p = fderiv ℝ U p + t • fderiv ℝ V p
      have h := (hU.differentiableAt (by norm_num)).hasFDerivAt.add
        ((hV.differentiableAt (by norm_num)).hasFDerivAt.const_smul t)
      change HasFDerivAt (fun q => U q + t • V q) _ p at h
      exact h.fderiv
    have hY : y p ≠ 0 := by
      intro hz
      have hh := Metric.mem_sphere.mp (linkDirection_mem_sphere s (A.param i p) (hsphere _))
      change dist (‖y p‖⁻¹ • y p) 0 = 1 at hh
      simp [hz] at hh
    have hy : ContDiffAt ℝ 2 y p := hFchart.add hu
    have hx : ContDiffAt ℝ 2 (xₜ t) p :=
      (((hy.norm ℝ hY).inv (norm_ne_zero_iff.mpr hY))).smul hy
    letI : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
    have hPQ : ‖P - Q‖ < 1 := ht.2.2
    have hQP : ‖Q - P‖ < 1 := (norm_sub_rev Q P).trans_lt hPQ
    have hL : IsUnit L := isUnit_one_sub_of_norm_lt_one hPQ
    have hR : IsUnit R := isUnit_one_sub_of_norm_lt_one hQP
    have hres := linkNormalGraphChart_height_trace_residual A hmin s hp hu ht.1 hx ht.2.1
    change R (L T - minimalLinkGraphChartForcing A i (linkNormalGraphChart A s i) p
      (u p) (fderiv ℝ u p)) = ‖y p‖ • G t at hres
    have hEq := eq_inverse_trace_forcing_add_curvature hL hR hres
    have hA : ∀ m n, a m n (J p + t • dJ) =
          (linkChartMetric (linkNormalGraphChart A s i) p)⁻¹ m n := by
      intro m n
      rw [← hJet]
      exact (hGeom s p hp (hu.differentiableAt (by norm_num))).1 m n
    have hF : F (J p + t • dJ) =
        Ring.inverse L (minimalLinkGraphChartForcing A i (linkNormalGraphChart A s i) p
          (u p) (fderiv ℝ u p)) := by
      rw [← hJet]
      exact (hGeom s p hp (hu.differentiableAt (by norm_num))).2.1
    have hB : B (J p + t • dJ) = ‖y p‖ • (Ring.inverse L).comp (Ring.inverse R) := by
      rw [← hJet]
      exact (hGeom s p hp (hu.differentiableAt (by norm_num))).2.2
    have hH (m n : Fin l) :
        chartPartial m (chartPartial n u) p = baseH (m, n) + t • diffH (m, n) :=
      chartHessian_affine hU hV m n t
    rw [hF, hB, smul_apply, ← map_smul]
    rw [← hEq, Fintype.sum_prod_type]
    simp only [T, hA, hH]
  have h := linearized_scalar_trace_of_firstJet (fun mn : Fin l × Fin l => a mn.1 mn.2)
    F B (J p) dJ baseH diffH G (fun mn => (hs.1 mn.1 mn.2).differentiableAt (by simp))
    (hs.2.1.differentiableAt (by simp)) (hs.2.2.differentiableAt (by simp)) hg hG0 he
  simpa only [Fintype.sum_prod_type, baseH, diffH] using h

set_option maxHeartbeats 1500000 in
/-- On an open subchart of a smooth minimal graph, the moving curvature
linearization is a scalar-principal system with smooth lower-order coefficients.
The forcing is the projected variation multiplied by a smooth linear map. -/
theorem exists_minimalLinkGraph_chart_smooth_linearized_operator
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) (v : NormalSection Γ)
    (hv : isC2MinimalLinkGraph A v) (i : Fin A.count) {O : Set (Vec l)}
    (hO : IsOpen O) (hsource : O ⊆ (A.param i).source)
    (hU : ContDiffOn ℝ ∞ (fun q => (v (A.param i q)).val) O)
    (hgap : ∀ p ∈ O, let x := fun q => (linkNormalGraphChart A v i q).val
      ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
        sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) :
    ∃ (a : Fin l → Fin l → Vec l → ℝ)
      (b : Vec l → (Vec l →L[ℝ] Vec d) →L[ℝ] Vec d)
      (c D : Vec l → Vec d →L[ℝ] Vec d),
    (∀ m n, EqOn (a m n) (fun p => (linkChartMetric (linkNormalGraphChart A v i) p)⁻¹ m n) O ∧
      ContDiffOn ℝ ∞ (a m n) O) ∧
    ContDiffOn ℝ ∞ b O ∧ ContDiffOn ℝ ∞ c O ∧ ContDiffOn ℝ ∞ D O ∧
    ∀ (w : NormalSection Γ) (p : Vec l), p ∈ O →
      let V := fun q => (w (A.param i q)).val
      let xₜ (t : ℝ) := fun q => (linkNormalGraphChart A (v + t • w) i q).val
      let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
      let G (t : ℝ) := (projectedLinkMeanCurvatureInChart A (v + t • w) i p).val
      ContDiffAt ℝ 2 V p →
      (∀ᶠ t in 𝓝 (0 : ℝ), Topology.IsEmbedding (linkDirection (v + t • w)) ∧
        Function.Injective (fderiv ℝ (xₜ t) p) ∧
        ‖P - sphericalChartNormalProjection (xₜ t p) (fderiv ℝ (xₜ t) p)‖ < 1) →
      ∀ g, HasDerivAt G g 0 →
      (∑ m : Fin l, ∑ n : Fin l, a m n p • chartPartial m (chartPartial n V) p) +
        b p (fderiv ℝ V p) + c p (V p) = D p g := by
  obtain ⟨a, F, B, hData, hLinear⟩ :=
    exists_minimalLinkGraph_chart_linearized_residual A hmin v hv i
  let U := fun p => (v (A.param i p)).val
  let J (p : Vec l) : HeightChartJet l d := (p, U p, fderiv ℝ U p)
  let H (m n : Fin l) (p : Vec l) := chartPartial m (chartPartial n U) p
  let S (p : Vec l) : HeightChartJet l d →L[ℝ] Vec d :=
    (∑ m : Fin l, ∑ n : Fin l, (fderiv ℝ (a m n) (J p)).smulRight (H m n p)) -
      fderiv ℝ F (J p)
  let i₀ : Vec d →L[ℝ] HeightChartJet l d :=
    (inr ℝ (Vec l) _).comp (inl ℝ (Vec d) (Vec l →L[ℝ] Vec d))
  let i₁ : (Vec l →L[ℝ] Vec d) →L[ℝ] HeightChartJet l d :=
    (inr ℝ (Vec l) _).comp (inr ℝ (Vec d) (Vec l →L[ℝ] Vec d))
  have hUat (p : Vec l) (hp : p ∈ O) : ContDiffAt ℝ ∞ U p :=
    (hU p hp).contDiffAt (hO.mem_nhds hp)
  have hJ (p : Vec l) (hp : p ∈ O) : ContDiffAt ℝ ∞ J p :=
    contDiffAt_id.prodMk ((hUat p hp).prodMk ((hUat p hp).fderiv_right (m := ∞) (by simp)))
  have hH (m n : Fin l) (p : Vec l) (hp : p ∈ O) : ContDiffAt ℝ ∞ (H m n) p := by
    have dpartial {u : Vec l → Vec d} (hu : ContDiffAt ℝ ∞ u p) (k : Fin l) :
        ContDiffAt ℝ ∞ (chartPartial k u) p :=
      (hu.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
    exact dpartial (dpartial (hUat p hp) n) m
  have hS (p : Vec l) (hp : p ∈ O) : ContDiffAt ℝ ∞ S p := by
    have hd := hData p (hsource hp) (hgap p hp)
    unfold S
    refine ContDiffAt.sub (ContDiffAt.sum fun m _ => ContDiffAt.sum fun n _ => ?_) ?_
    · exact (((hd.1 m n).2.fderiv_right (m := ∞) (by simp)).comp p (hJ p hp)).smulRight
        (hH m n p hp)
    · exact (hd.2.1.fderiv_right (m := ∞) (by simp)).comp p (hJ p hp)
  refine ⟨fun m n p => a m n (J p), fun p => (S p).comp i₁, fun p => (S p).comp i₀,
    B ∘ J, ?_, ?_, ?_, ?_, ?_⟩
  · intro m n
    exact ⟨fun p hp => (hData p (hsource hp) (hgap p hp)).1 m n |>.1,
      fun p hp => (((hData p (hsource hp) (hgap p hp)).1 m n).2.comp p (hJ p hp)).contDiffWithinAt⟩
  · exact fun p hp => ((hS p hp).clm_comp contDiffAt_const).contDiffWithinAt
  · exact fun p hp => ((hS p hp).clm_comp contDiffAt_const).contDiffWithinAt
  · exact fun p hp => ((hData p (hsource hp) (hgap p hp)).2.2.comp p (hJ p hp)).contDiffWithinAt
  · intro w p hp V xₜ P G hV hnear g hg
    have hl := hLinear w p (hsource hp) (hgap p hp) hV hnear g hg
    let dJ : HeightChartJet l d := (0, V p, fderiv ℝ V p)
    have hsplit : i₁ (fderiv ℝ V p) + i₀ (V p) = dJ := by
      simp [i₀, i₁, dJ]
    change (∑ m : Fin l, ∑ n : Fin l, a m n (J p) • chartPartial m (chartPartial n V) p)
      + S p (i₁ (fderiv ℝ V p)) + S p (i₀ (V p)) = B (J p) g
    rw [add_assoc, ← map_add, hsplit]
    simp only [S, sub_apply, sum_apply, smulRight_apply]
    rw [← add_sub_assoc, hl]
    abel

end
end Schauder.Analyticity
