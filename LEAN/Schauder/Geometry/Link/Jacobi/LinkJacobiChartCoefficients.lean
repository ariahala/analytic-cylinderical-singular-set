import Schauder.Geometry.Link.Jacobi.LinkJacobiAmbientPrincipalPart
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth

/-! Ambient differential coefficients of the normal Jacobi operator. -/

namespace Schauder

open scoped ContDiff BigOperators

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private def normalProjectionChart (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : Vec l) : Vec d →L[ℝ] Vec d :=
  (sphericalNormalFiber Γ (A.param i p)).starProjection

private theorem contDiffAt_chartPartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Vec l → F} {p : Vec l} {m : ℕ} (hf : ContDiffAt ℝ (m + 1 : ℕ) f p) (a : Fin l) :
    ContDiffAt ℝ m (chartPartial a f) p := by
  have hd : ContDiffAt ℝ m (fderiv ℝ f) p := hf.fderiv_right (by simp)
  exact hd.clm_apply contDiffAt_const

/-- The order-one coefficient contributed by one inverse-metric component. -/
private def jacobiFirstCoefficientTerm (A : LinkAtlas l Γ) (i : Fin A.count)
    (a b c : Fin l) (p : Vec l) : Vec d →L[ℝ] Vec d :=
  let P := normalProjectionChart A i
  (if c = a then -chartPartial b P p else 0) +
    (if c = b then (P p).comp (chartPartial a P p) - chartPartial a P p else 0) -
    linkChristoffel (A.param i) p a b c • P p

/-- The coefficient of the ordinary derivative in direction `c` in the
ambient-coordinate extension of the Jacobi operator. -/
def linkJacobiChartFirstCoefficient (A : LinkAtlas l Γ) (i : Fin A.count) (c : Fin l)
    (p : Vec l) : Vec d →L[ℝ] Vec d :=
  ∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
    jacobiFirstCoefficientTerm A i (I 0) (I 1) c p

/-- The Jacobi potential and the zeroth-order correction from differentiating
the ambient normal projection twice. -/
def linkJacobiChartZeroCoefficient (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : Vec l) : Vec d →L[ℝ] Vec d :=
  linkJacobiPotentialChart A i p -
    ∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
      chartPartial (I 0) (chartPartial (I 1) (normalProjectionChart A i)) p

/-- The first-order ambient coefficients are smooth on each chart source. -/
theorem LinkAtlas.contDiffOn_linkJacobiChartFirstCoefficient (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (c : Fin l) :
    ContDiffOn ℝ ∞ (linkJacobiChartFirstCoefficient A i c) (A.param i).source := by
  rw [contDiffOn_infty]
  intro m p hp
  have hpN := (A.param i).open_source.mem_nhds hp
  let P := normalProjectionChart A i
  have hP : ContDiffAt ℝ m P p := A.contDiffAt_sphericalNormalProjection hsphere hp m
  have hDP (a : Fin l) : ContDiffAt ℝ m (chartPartial a P) p :=
    contDiffAt_chartPartial (A.contDiffAt_sphericalNormalProjection hsphere hp (m + 1)) a
  apply ContDiffAt.contDiffWithinAt
  unfold linkJacobiChartFirstCoefficient
  apply ContDiffAt.sum
  intro I _
  apply (A.contDiffAt_chartMetric_inv hp m (I 0) (I 1)).smul
  unfold jacobiFirstCoefficientTerm
  apply ContDiffAt.sub
  · apply ContDiffAt.add
    · by_cases h : c = I 0
      · simp only [h, ite_true]
        exact (hDP _).neg
      · simp only [h, ite_false]
        exact contDiffAt_const
    · by_cases h : c = I 1
      · simp only [h, ite_true]
        exact (hP.clm_comp (hDP _)).sub (hDP _)
      · simp only [h, ite_false]
        exact contDiffAt_const
  · exact ((A.contDiffOn_linkChristoffel i (I 0) (I 1) c m).contDiffAt hpN).smul hP

/-- The zeroth-order ambient coefficient is smooth on each chart source. -/
theorem LinkAtlas.contDiffOn_linkJacobiChartZeroCoefficient (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (linkJacobiChartZeroCoefficient A i) (A.param i).source := by
  rw [contDiffOn_infty]
  intro m p hp
  have hpN := (A.param i).open_source.mem_nhds hp
  apply ContDiffAt.contDiffWithinAt
  unfold linkJacobiChartZeroCoefficient
  apply ContDiffAt.sub
  · exact ((contDiffOn_infty.mp (A.contDiffOn_linkJacobiPotentialChart hsphere i) m)).contDiffAt hpN
  · apply ContDiffAt.sum
    intro I _
    apply (A.contDiffAt_chartMetric_inv hp m (I 0) (I 1)).smul
    exact contDiffAt_chartPartial
      (contDiffAt_chartPartial
        (A.contDiffAt_sphericalNormalProjection hsphere hp (m + 1 + 1)) (I 1)) (I 0)

private theorem jacobiFirstCoefficientTerm_sum_apply (A : LinkAtlas l Γ)
    (i : Fin A.count) (p : Vec l) (a b : Fin l) (v : Fin l → Vec d) :
    let P := normalProjectionChart A i
    (∑ c, jacobiFirstCoefficientTerm A i a b c p (v c)) =
      -(chartPartial b P p) (v a) -
        (chartPartial a P p) (v b) +
        P p ((chartPartial a P p) (v b)) -
        ∑ c, linkChristoffel (A.param i) p a b c • P p (v c) := by
  intro P
  have hterm (c : Fin l) :
      jacobiFirstCoefficientTerm A i a b c p (v c) =
        (if c = a then -(chartPartial b P p) (v c) else 0) +
        (if c = b then P p ((chartPartial a P p) (v c)) -
          (chartPartial a P p) (v c) else 0) -
        linkChristoffel (A.param i) p a b c • P p (v c) := by
    unfold jacobiFirstCoefficientTerm
    dsimp only
    simp only [sub_apply, add_apply, smul_apply]
    rw [apply_ite (fun L : Vec d →L[ℝ] Vec d => L (v c)),
      apply_ite (fun L : Vec d →L[ℝ] Vec d => L (v c))]
    simp only [P, neg_apply, zero_apply, sub_apply, ContinuousLinearMap.comp_apply]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  abel

/-- A smooth normal section satisfies the ambient differential expression
for the actual Jacobi operator on a chart. The second-order coefficient
is the inverse metric times the identity on the ambient vector space. -/
theorem LinkAtlas.linkJacobiAt_eq_chart_differential_operator (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let f (q : Vec l) := (u.val (A.param i q)).val
    linkJacobiAt A u i p =
      (∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
        chartPartial (I 0) (chartPartial (I 1) f) p.val) +
      (∑ c, linkJacobiChartFirstCoefficient A i c p.val (chartPartial c f p.val)) +
      linkJacobiChartZeroCoefficient A i p.val (f p.val) := by
  intro f
  let P := normalProjectionChart A i
  let g := (linkChartMetric (A.param i) p.val)⁻¹
  have hfirst :
      (∑ c, linkJacobiChartFirstCoefficient A i c p.val (chartPartial c f p.val)) =
        ∑ I : Fin 2 → Fin l, g (I 0) (I 1) •
          (-(chartPartial (I 1) P p.val) (chartPartial (I 0) f p.val) -
          (chartPartial (I 0) P p.val) (chartPartial (I 1) f p.val) +
          P p.val ((chartPartial (I 0) P p.val) (chartPartial (I 1) f p.val)) -
          ∑ c, linkChristoffel (A.param i) p.val (I 0) (I 1) c •
            P p.val (chartPartial c f p.val)) := by
    unfold linkJacobiChartFirstCoefficient
    simp only [sum_apply, smul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, jacobiFirstCoefficientTerm_sum_apply]
    rfl
  rw [hfirst]
  have hrough := A.linkNormalLaplacianAt_eq_ambient_principal_part hsphere u i p
  dsimp only at hrough
  unfold linkJacobiAt linkJacobiChartZeroCoefficient
  rw [hrough, sub_apply, linkJacobiPotentialChart_apply]
  simp only [sum_apply, smul_apply,
    smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  dsimp only [P, g, f]
  delta normalProjectionChart
  simp only [smul_neg, Finset.sum_neg_distrib]
  abel

end

end Schauder
