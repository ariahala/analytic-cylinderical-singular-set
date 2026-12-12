import Schauder.Geometry.Sphere.Jacobi.HmChartJetTwoDifferential
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol
import Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison

/-! Smooth lower-order coefficients for the tangent rough Laplacian. -/

namespace Schauder

open Set
open scoped ContDiff InnerProductSpace

noncomputable section

open private smooth_chartPartial from Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison

private def hmChartProjectionPartial (A : LinkAtlas 2 hmSphere) (i : Fin A.count) (a : Fin 2) :
    Vec 2 → Vec 3 →L[ℝ] Vec 3 :=
  chartPartial a (fun p => hmTangentProjectionCLM ((A.param i) p))

private def hmNegativeSecondJetFirstCoefficient (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (a b c : Fin 2) (p : Vec 2) : Vec 3 →L[ℝ] Vec 3 :=
  (if a = c then hmChartProjectionPartial A i b p else 0) +
    (if b = c then hmChartProjectionPartial A i a p else 0) +
    linkChristoffel (A.param i) p a b c • ContinuousLinearMap.id ℝ _

private def hmSecondJetZeroCoefficient (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (a b : Fin 2) (p : Vec 2) : Vec 3 →L[ℝ] Vec 3 :=
  (hmChartProjectionPartial A i a p).comp (hmChartProjectionPartial A i b p) -
    chartPartial a (hmChartProjectionPartial A i b) p +
      ∑ c : Fin 2, linkChristoffel (A.param i) p a b c • hmChartProjectionPartial A i c p

/-- The zeroth and first order coefficients of `shift - Δ^∇` in a sphere chart. -/
def hmShiftedAngularChartLowerCoefficient (A : LinkAtlas 2 hmSphere) (i : Fin A.count)
    (shift : ℝ) : Option (Fin 2) → Vec 2 → Vec 3 →L[ℝ] Vec 3
  | none => fun p => shift • ContinuousLinearMap.id ℝ _ -
      ∑ I : Fin 2 → Fin 2, (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
        hmSecondJetZeroCoefficient A i (I 0) (I 1) p
  | some c => fun p => ∑ I : Fin 2 → Fin 2,
      (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
        hmNegativeSecondJetFirstCoefficient A i (I 0) (I 1) c p

theorem LinkAtlas.contDiffOn_hmShiftedAngularChartLowerCoefficient
    (A : LinkAtlas 2 hmSphere) (i : Fin A.count) (shift : ℝ) (j : Option (Fin 2)) :
    ContDiffOn ℝ ∞ (hmShiftedAngularChartLowerCoefficient A i shift j) (A.param i).source := by
  let S := (A.param i).source
  have hP : ContDiffOn ℝ ∞ (fun p => hmTangentProjectionCLM ((A.param i) p)) S := by
    rw [contDiffOn_infty]
    intro m p hp
    exact (contDiffAt_hmTangentProjectionCLM A hp m).contDiffWithinAt
  have hS : IsOpen S := (A.param i).open_source
  have hB (a : Fin 2) : ContDiffOn ℝ ∞ (hmChartProjectionPartial A i a) S :=
    smooth_chartPartial hS hP a
  have hΓ (a b c : Fin 2) : ContDiffOn ℝ ∞ (fun p => linkChristoffel (A.param i) p a b c) S := by
    rw [contDiffOn_infty]
    exact fun m => A.contDiffOn_linkChristoffel i a b c m
  have hg (a b : Fin 2) : ContDiffOn ℝ ∞ (fun p => (linkChartMetric (A.param i) p)⁻¹ a b) S := by
    rw [contDiffOn_infty]
    intro m p hp
    exact (A.contDiffAt_chartMetric_inv hp m a b).contDiffWithinAt
  cases j with
  | none =>
    apply contDiffOn_const.sub
    refine ContDiffOn.sum fun I _ => (hg (I 0) (I 1)).smul ?_
    exact (((hB (I 0)).clm_comp (hB (I 1))).sub (smooth_chartPartial hS (hB (I 1)) (I 0))).add
      (ContDiffOn.sum fun c _ => (hΓ (I 0) (I 1) c).smul (hB c))
  | some c =>
    refine ContDiffOn.sum fun I _ => (hg (I 0) (I 1)).smul ?_
    have hfirst (a b : Fin 2) : ContDiffOn ℝ ∞
        (fun p => if a = c then hmChartProjectionPartial A i b p else 0) S := by
      by_cases h : a = c
      · simpa only [ite_eq_left h] using hB b
      · simpa only [ite_eq_right h] using (contDiffOn_const (c := (0 : Vec 3 →L[ℝ] Vec 3)))
    exact ((hfirst (I 0) (I 1)).add (hfirst (I 1) (I 0))).add
      ((hΓ (I 0) (I 1) c).smul contDiffOn_const)

/-- The geometric tangent operator has inverse-metric scalar principal
part in each sphere chart. -/
theorem LinkAtlas.hmShiftedAngular_eq_chart_differential_operator
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin A.count) {p : Vec 2} (hp : p ∈ (A.param i).source) (shift : ℝ) :
    let x := A.param i
    let F (q : Vec 2) := u (x q)
    shift • F p - (∑ I : Fin 2 → Fin 2, (linkChartMetric x p)⁻¹ (I 0) (I 1) • hmChartJet x u 2 p I) =
      (∑ I : Fin 2 → Fin 2, (-(linkChartMetric x p)⁻¹ (I 0) (I 1)) •
        chartPartial (I 0) (chartPartial (I 1) F) p) +
      (∑ c : Fin 2, hmShiftedAngularChartLowerCoefficient A i shift (.some c) p (chartPartial c F p)) +
      hmShiftedAngularChartLowerCoefficient A i shift .none p (F p) := by
  intro x F
  let g (I : Fin 2 → Fin 2) := (linkChartMetric x p)⁻¹ (I 0) (I 1)
  let D (c : Fin 2) := chartPartial c F p
  let H (I : Fin 2 → Fin 2) := chartPartial (I 0) (chartPartial (I 1) F) p
  let J (I : Fin 2 → Fin 2) := hmChartJet x u 2 p I
  let L (I : Fin 2 → Fin 2) (c : Fin 2) := hmNegativeSecondJetFirstCoefficient A i (I 0) (I 1) c p
  let Z (I : Fin 2 → Fin 2) := hmSecondJetZeroCoefficient A i (I 0) (I 1) p
  have hFirst (I : Fin 2 → Fin 2) : (∑ c : Fin 2, L I c (D c)) =
      hmChartProjectionPartial A i (I 1) p (D (I 0)) +
      hmChartProjectionPartial A i (I 0) p (D (I 1)) +
        ∑ c : Fin 2, linkChristoffel x p (I 0) (I 1) c • D c := by
    simp only [L, hmNegativeSecondJetFirstCoefficient, add_apply,
      smul_apply, ContinuousLinearMap.id_apply, Finset.sum_add_distrib]
    simp [DFunLike.ite_apply, x]
  have hJet (I : Fin 2 → Fin 2) : -J I = -H I + (∑ c : Fin 2, L I c (D c)) - Z I (F p) := by
    have hi : Fin.cons (I 0) (fun _ : Fin 1 => I 1) = I := by
      funext a
      fin_cases a <;> rfl
    have hd := A.hmChartJet_two_eq_differential u htan hsmooth i hp (I 0) (I 1)
    rw [hi] at hd
    change J I = H I - hmChartProjectionPartial A i (I 1) p (D (I 0)) -
      hmChartProjectionPartial A i (I 0) p (D (I 1)) -
      (∑ c : Fin 2, linkChristoffel x p (I 0) (I 1) c • D c) + Z I (F p) at hd
    rw [hd, hFirst]
    abel
  change shift • F p - (∑ I, g I • J I) =
    (∑ I, -g I • H I) + (∑ c, hmShiftedAngularChartLowerCoefficient A i shift (.some c) p (D c)) +
      hmShiftedAngularChartLowerCoefficient A i shift .none p (F p)
  have hfirst : (∑ c, hmShiftedAngularChartLowerCoefficient A i shift (.some c) p (D c)) =
      ∑ I, g I • ∑ c, L I c (D c) := by
    simp only [hmShiftedAngularChartLowerCoefficient, sum_apply, smul_apply, g, L, x]
    rw [Finset.sum_comm]
    simp only [Finset.smul_sum]
  have hzero : hmShiftedAngularChartLowerCoefficient A i shift .none p (F p) =
      shift • F p - ∑ I, g I • Z I (F p) := by
    simp only [hmShiftedAngularChartLowerCoefficient, sub_apply,
      smul_apply, ContinuousLinearMap.id_apply, sum_apply, g, Z, x]
  rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
  simp only [← smul_neg, hJet, smul_sub, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hfirst, hzero]
  simp only [smul_neg, neg_smul]
  abel

end

end Schauder
