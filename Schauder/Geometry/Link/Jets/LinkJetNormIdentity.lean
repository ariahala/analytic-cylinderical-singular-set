import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-! Parseval's identity for the projected ambient coordinate frame in each
slot of the covariant link jets. -/

namespace Schauder

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)

/-- Contracting the projected ambient frame in two chart coordinate slots
gives the inverse chart metric. -/
theorem LinkAtlas.sum_projectedChartCoeff_mul {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (u v : Fin l) :
    ∑ a : Fin d, projectedChartCoeff (A.param i) p u a *
        projectedChartCoeff (A.param i) p v a =
      (linkChartMetric (A.param i) p)⁻¹ u v := by
  let g := linkChartMetric (A.param i) p
  let x (b : Fin l) := linkChartVector (A.param i) b p
  let y (b : Fin l) : Vec d := ∑ c : Fin l, g⁻¹ b c • x c
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hcoeff (b : Fin l) (a : Fin d) :
      projectedChartCoeff (A.param i) p b a = ⟪y b, e a⟫_ℝ := by
    simp only [projectedChartCoeff, y, sum_inner, real_inner_smul_left,
      EuclideanSpace.basisFun_apply, e, g, x]
  have hcancel : g⁻¹ * g = 1 :=
    Matrix.nonsing_inv_mul g (ne_of_gt (A.posDef_chartMetric hp).det_pos).isUnit
  have hpair (b c : Fin l) : ⟪y b, x c⟫_ℝ = (1 : Matrix (Fin l) (Fin l) ℝ) b c := by
    have heq := congrArg (fun m : Matrix (Fin l) (Fin l) ℝ => m b c) hcancel
    simpa only [y, sum_inner, real_inner_smul_left, Matrix.mul_apply, g, x, linkChartMetric]
      using heq
  calc
    _ = ⟪y v, y u⟫_ℝ := by
      rw [← e.sum_inner_mul_inner (y v) (y u)]
      exact Finset.sum_congr rfl fun a _ => by
        rw [hcoeff u, hcoeff v, real_inner_comm (y u) (e a), mul_comm]
    _ = g⁻¹ u v := by
      rw [show y u = ∑ c : Fin l, g⁻¹ u c • x c from rfl, inner_sum]
      simp only [real_inner_smul_right, hpair, Matrix.one_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The squared ambient-frame norm of one jet is its coordinate contraction
by the inverse metric in every covariant slot. -/
theorem LinkAtlas.sum_norm_sq_linkFrameJet {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (u : NormalSection Γ) (j : ℕ) :
    ∑ a : Fin j → Fin d, ‖linkFrameJet (A.param i) u j a p‖ ^ 2 =
      ∑ I : Fin j → Fin l, ∑ J : Fin j → Fin l,
        (∏ b : Fin j, (linkChartMetric (A.param i) p)⁻¹ (I b) (J b)) *
          ⟪linkChartJet (A.param i) u j p I, linkChartJet (A.param i) u j p J⟫_ℝ := by
  let x : Vec l → Γ := A.param i
  let v (I : Fin j → Fin l) := linkChartJet x u j p I
  let C (I : Fin j → Fin l) (a : Fin j → Fin d) :=
    ∏ b : Fin j, projectedChartCoeff x p (I b) (a b)
  have hframe (a : Fin j → Fin d) :
      ‖linkFrameJet x u j a p‖ ^ 2 =
        ∑ I : Fin j → Fin l, ∑ J : Fin j → Fin l,
          (C I a * C J a) * ⟪v I, v J⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪∑ I, C I a • v I, ∑ J, C J a • v J⟫_ℝ = _
    simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right, mul_assoc]
  have hslot (I J : Fin j → Fin l) : ∑ a, C I a * C J a =
      ∏ b : Fin j, (linkChartMetric x p)⁻¹ (I b) (J b) := by
    have hprod := Fintype.prod_sum fun (b : Fin j) (a : Fin d) =>
      projectedChartCoeff x p (I b) a * projectedChartCoeff x p (J b) a
    simp_rw [C, ← Finset.prod_mul_distrib]
    rw [← hprod]
    exact Finset.prod_congr rfl fun b _ => A.sum_projectedChartCoeff_mul hp (I b) (J b)
  change ∑ a : Fin j → Fin d, ‖linkFrameJet x u j a p‖ ^ 2 =
    ∑ I : Fin j → Fin l, ∑ J : Fin j → Fin l,
      (∏ b : Fin j, (linkChartMetric x p)⁻¹ (I b) (J b)) * ⟪v I, v J⟫_ℝ
  simp_rw [hframe]
  calc
    _ = ∑ I : Fin j → Fin l, ∑ J : Fin j → Fin l, ∑ a : Fin j → Fin d,
          (C I a * C J a) * ⟪v I, v J⟫_ℝ := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp_rw [← Finset.sum_mul, hslot]

/-- On an integration cell the squared weighted jet components sum to the
Riemannian density of the squared norm of that order of covariant derivative. -/
theorem LinkAtlas.sum_norm_sq_weightedJetComponent {s : ℕ} (u : SmoothNormalSection A)
    (j : Fin (s + 1)) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ A.integrationCell i) :
    ∑ a : Fin j.val → Fin d, ‖weightedJetComponent A u ⟨j, i, a⟩ p‖ ^ 2 =
      linkChartJetDensity (A.param i) u.val j.val p := by
  let x : Vec l → Γ := A.param i
  let η := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  have hweight (a : Fin j.val → Fin d) :
      weightedJetComponent A u ⟨j, i, a⟩ p = η • linkFrameJet x u.val j.val a p := by
    unfold weightedJetComponent
    rw [Set.indicator_of_mem hp]
  calc
    _ = η ^ 2 * ∑ a : Fin j.val → Fin d, ‖linkFrameJet x u.val j.val a p‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [hweight, norm_smul, Real.norm_of_nonneg (show 0 ≤ η from Real.sqrt_nonneg _), mul_pow]
    _ = _ := by
      rw [A.sum_norm_sq_linkFrameJet hp.1 u.val j.val,
        show η ^ 2 = Real.sqrt (linkChartMetric x p).det from Real.sq_sqrt (Real.sqrt_nonneg _)]
      exact mul_comm _ _

/-- The stored jet of a smooth section has exactly the covariant Sobolev
norm given by the chart densities, at every order. -/
theorem norm_sq_smoothLinkJet {s : ℕ} (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    ‖v‖ ^ 2 = linkSobolevNormSq A s u := by
  let μ : Measure (Vec l) := volume
  let W (t : LinkJetIndex A s) (p : Vec l) := ‖weightedJetComponent A u t p‖ ^ 2
  have hW (t : LinkJetIndex A s) :
      (fun p => ‖(v t) p‖ ^ 2) =ᵐ[μ] W t :=
    (hv t).mono fun p hp => congrArg (fun z : Vec d => ‖z‖ ^ 2) hp
  have hWint (t : LinkJetIndex A s) : Integrable (W t) μ := by
    have h : Integrable (fun p => ‖(v t) p‖ ^ 2) μ := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (v t) (v t)
    exact h.congr (hW t)
  have hnorm (t : LinkJetIndex A s) : ‖v t‖ ^ 2 = ∫ p, W t p ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simp only [real_inner_self_eq_norm_sq]
    exact integral_congr_ae (hW t)
  have hcell (j : Fin (s + 1)) (i : Fin A.count) :
      (∑ a : Fin j.val → Fin d, ∫ p, W ⟨j, i, a⟩ p ∂μ) =
        ∫ p in A.integrationCell i, linkChartJetDensity (A.param i) u.val j.val p ∂μ := by
    rw [← integral_finsetSum Finset.univ (fun a _ => hWint ⟨j, i, a⟩)]
    have heq : (fun p => ∑ a : Fin j.val → Fin d, W ⟨j, i, a⟩ p) =
        (A.integrationCell i).indicator (fun p =>
          linkChartJetDensity (A.param i) u.val j.val p) := by
      funext p
      by_cases hp : p ∈ A.integrationCell i
      · rw [Set.indicator_of_mem hp]
        exact A.sum_norm_sq_weightedJetComponent u j hp
      · rw [Set.indicator_of_notMem hp]
        refine Finset.sum_eq_zero fun a _ => ?_
        unfold W weightedJetComponent
        rw [Set.indicator_of_notMem hp, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    rw [heq, integral_indicator (A.measurableSet_integrationCell i)]
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  simp_rw [hnorm, hcell]
  exact Fin.sum_univ_eq_sum_range (fun j => ∑ i : Fin A.count,
    ∫ p in A.integrationCell i, linkChartJetDensity (A.param i) u.val j p) (s + 1)

end

end Schauder
