import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphEllipticEquation

/-! # First derivatives of the scalar minimal graph equation coefficients

The first jet of a C² immersed spherical chart varies in the regular locus
of the inverse Gram matrix and of the normal projection. The inverse of the
operator completing its normal equation is regular near every point at which
the two normal projections differ by less than one.
-/

namespace Schauder.Analyticity

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem contDiffAt_chartPartial_of_succ {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : Vec l → E} {p : Vec l} {n : ℕ}
    (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) (a : Fin l) :
    ContDiffAt ℝ n (chartPartial a F) p :=
  (hF.fderiv_right (m := n) (by simp)).clm_apply contDiffAt_const

private theorem contDiffAt_c2MinimalLinkGraph_chart
    (A : LinkAtlas l Γ) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    ContDiffAt ℝ 2 (fun q => (linkNormalGraphChart A v i q).val) p := by
  let Y := fun q => (A.param i q).val + (v (A.param i q)).val
  have hnear := (A.param i).open_source.mem_nhds hp
  have hY : ContDiffAt ℝ 2 Y p :=
    ((A.smooth_param i 2).contDiffAt hnear).add (((hv.2.2 i).1).contDiffAt hnear)
  have hne : Y p ≠ 0 := by
    intro hz
    have hunit := Metric.mem_sphere.mp (hv.2.1 (mem_range_self (A.param i p)))
    change dist (‖Y p‖⁻¹ • Y p) 0 = 1 at hunit
    simp [hz] at hunit
  exact ((hY.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hY

/-- The inverse metric entries in the scalar height equation are C¹ on the
whole source of a C² minimal graph chart. -/
theorem contDiffAt_c2MinimalLinkGraph_inverseMetric
    (A : LinkAtlas l Γ) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a b : Fin l) :
    ContDiffAt ℝ 1 (fun q => (linkChartMetric (linkNormalGraphChart A v i) q)⁻¹ a b) p := by
  let x := linkNormalGraphChart A v i
  let D := fderiv ℝ (fun q => (x q).val)
  let X := fun (q : Vec l) (j : Fin l) => D q (EuclideanSpace.single j 1)
  have hD : ContDiffAt ℝ 1 D p :=
    (contDiffAt_c2MinimalLinkGraph_chart A hv hp).fderiv_right (by decide)
  have hX : ContDiffAt ℝ 1 X p := contDiffAt_pi.mpr fun _ => hD.clm_apply contDiffAt_const
  have hinj : Function.Injective (D p) := ((hv.2.2 i).2 p hp).1
  have hlin : LinearIndependent ℝ (X p) := by
    have h := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis.linearIndependent.map'
      (D p).toLinearMap (LinearMap.ker_eq_bot.mpr hinj)
    simp only [Function.comp_def, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
    exact h
  exact (analyticAt_inverseGram_apply (Matrix.posDef_gram_of_linearIndependent hlin).det_pos.ne'
    a b).contDiffAt.comp p hX

private theorem contDiffAt_normalProjection_of_chart {f : Vec l → Vec d} {p : Vec l}
    (hf : ContDiffAt ℝ 2 f p) (hunit : ∀ q, ‖f q‖ = 1)
    (hinj : Function.Injective (fderiv ℝ f p)) :
    ContDiffAt ℝ 1 (fun q => sphericalChartNormalProjection (f q) (fderiv ℝ f q)) p := by
  have horth (v : Vec l) : ⟪f p, fderiv ℝ f p v⟫_ℝ = 0 := by
    have hconst : (fun q => ‖f q‖ ^ 2) = fun _ => (1 : ℝ) := by
      funext q
      rw [hunit, one_pow]
    have h := congrArg (fun L : Vec l →L[ℝ] ℝ => L v)
      ((hf.differentiableAt (by decide)).hasFDerivAt.norm_sq).fderiv
    have hzero : fderiv ℝ (fun _ : Vec l => (1 : ℝ)) p = 0 :=
      (hasFDerivAt_const (x := p) (1 : ℝ)).fderiv
    rw [hconst, hzero, zero_apply, two_nsmul,
      add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply] at h
    linarith only [h]
  have hJ := (hf.of_le (by decide : (1 : ℕ∞ω) ≤ 2)).prodMk
    (hf.fderiv_right (m := 1) (by decide))
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  exact (analyticAt_sphericalChartNormalProjection (f p) (fderiv ℝ f p)
    (hunit p) hinj horth).contDiffAt.comp p hJ

private theorem contDiffAt_graphProjection
    (A : LinkAtlas l Γ) {v : NormalSection Γ} (hv : isC2MinimalLinkGraph A v)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := fun q => (linkNormalGraphChart A v i q).val
    ContDiffAt ℝ 1 (fun q => sphericalChartNormalProjection (x q) (fderiv ℝ x q)) p := by
  intro x
  apply contDiffAt_normalProjection_of_chart (contDiffAt_c2MinimalLinkGraph_chart A hv hp)
    _ (((hv.2.2 i).2 p hp).1)
  intro q
  exact dist_zero_right (x q) ▸ Metric.mem_sphere.mp (hv.2.1 (mem_range_self (A.param i q)))

/-- Substitution of a C² height into the first-jet forcing gives a C¹
ambient vector field throughout the chart source. -/
theorem contDiffAt_c2MinimalLinkGraph_chartForcing
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) :
    let x := linkNormalGraphChart A v i
    let u := fun q => (v (A.param i q)).val
    ContDiffAt ℝ 1 (fun q => minimalLinkGraphChartForcing A i x q (u q) (fderiv ℝ u q)) p := by
  intro x u
  let f := fun q => (A.param i q).val
  let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  have hnear := (A.param i).open_source.mem_nhds hp
  have hP (a : Fin l) : ContDiffAt ℝ 1 (chartPartial a P) p :=
    contDiffAt_chartPartial_of_succ (A.contDiffAt_sphericalNormalProjection hunit hp 2) a
  have hPP (a b : Fin l) : ContDiffAt ℝ 1 (chartPartial a (chartPartial b P)) p :=
    contDiffAt_chartPartial_of_succ
      (contDiffAt_chartPartial_of_succ (A.contDiffAt_sphericalNormalProjection hunit hp 3) b) a
  have hff (a b : Fin l) : ContDiffAt ℝ 1 (chartPartial a (chartPartial b f)) p :=
    contDiffAt_chartPartial_of_succ
      (contDiffAt_chartPartial_of_succ ((A.smooth_param i 3).contDiffAt hnear) b) a
  have hu : ContDiffAt ℝ 2 u p := ((hv.2.2 i).1).contDiffAt hnear
  have hbase := contDiffAt_normalProjection_of_chart ((A.smooth_param i 2).contDiffAt hnear)
    (fun q => hunit (A.param i q)) (A.regular_param i p hp)
  have hgraph := contDiffAt_graphProjection A hv hp
  have hM := contDiffAt_c2MinimalLinkGraph_inverseMetric A hv hp
  unfold minimalLinkGraphChartForcing
  refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ContDiffAt.add ?_ ?_
  · exact (((A.contDiffAt_chartMetric_inv hp 1 a b).smul hbase).sub
      ((hM a b).smul hgraph)).clm_apply (hff a b)
  · exact (hM a b).smul ((((hPP a b).clm_apply (hu.of_le (by decide))).add
      ((hP b).clm_apply (contDiffAt_chartPartial_of_succ hu a))).add
      ((hP a).clm_apply (contDiffAt_chartPartial_of_succ hu b)))

/-- The vector-valued forcing in the scalar inverse-metric equation for the
graph height, after undoing the difference of the normal projections. -/
def c2MinimalLinkGraphChartRHS (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (i : Fin A.count) (p : Vec l) : Vec d :=
  let x := linkNormalGraphChart A v i
  let u := fun q => (v (A.param i q)).val
  let P := (sphericalNormalFiber Γ (A.param i p)).starProjection
  let Q := sphericalChartNormalProjection (x p).val (fderiv ℝ (fun z => (x z).val) p)
  (Ring.inverse (1 - (P - Q))) (minimalLinkGraphChartForcing A i x p (u p) (fderiv ℝ u p))

/-- The actual right-hand side of the scalar nondivergence equation is C¹
near each chart point where the base and graph projections differ by less
than one in operator norm. -/
theorem contDiffAt_c2MinimalLinkGraph_scalarRHS
    (A : LinkAtlas l Γ) (hmin : is_minimal_spherical_link A) {v : NormalSection Γ}
    (hv : isC2MinimalLinkGraph A v) {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source)
    (hgap : let x := fun q => (linkNormalGraphChart A v i q).val
            ‖(sphericalNormalFiber Γ (A.param i p)).starProjection -
              sphericalChartNormalProjection (x p) (fderiv ℝ x p)‖ < 1) :
    ContDiffAt ℝ 1 (c2MinimalLinkGraphChartRHS A v i) p := by
  let x := linkNormalGraphChart A v i
  let Q := fun q => sphericalChartNormalProjection (x q).val (fderiv ℝ (fun z => (x z).val) q)
  let P := fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection
  let L := fun q => (1 - (P q - Q q) : Vec d →L[ℝ] Vec d)
  have hunit (θ : Γ) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp (hmin.2.1 θ.property)
  have hP : ContDiffAt ℝ 1 P p := A.contDiffAt_sphericalNormalProjection hunit hp 1
  have hQ : ContDiffAt ℝ 1 Q p := contDiffAt_graphProjection A hv hp
  have hL : ContDiffAt ℝ 1 L p := contDiffAt_const.sub (hP.sub hQ)
  have : CompleteSpace (Vec d →L[ℝ] Vec d) := FiniteDimensional.completeSpace ℝ _
  obtain ⟨w, hw⟩ : IsUnit (L p) := isUnit_one_sub_of_norm_lt_one hgap
  have hinv : ContDiffAt ℝ 1 Ring.inverse (L p) := hw ▸ contDiffAt_ringInverse ℝ w
  exact (hinv.comp p hL).clm_apply (contDiffAt_c2MinimalLinkGraph_chartForcing A hmin hv hp)

end

end Schauder.Analyticity
