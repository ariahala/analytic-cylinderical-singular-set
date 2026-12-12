import Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! Supremum bounds for the ordinary chart jets of smooth link sections control their Sobolev norms. -/

namespace Schauder

open MeasureTheory Bundle Set
open scoped ContDiff ENNReal Manifold

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem linkChartOrdinaryDerivativeSquareSum_le (A : LinkAtlas l Γ)
    (i : Fin A.count) (m : ℕ) (u : SmoothNormalSection A) (p : Vec l) {M : ℝ}
    (hM : 0 ≤ M)
    (hderiv : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun q => (u.val (A.param i q)).val) p‖ ≤ M) :
    linkChartOrdinaryDerivativeSquareSum A i m u p ≤
      (Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin l)) : ℝ) * M ^ 2 := by
  classical
  unfold linkChartOrdinaryDerivativeSquareSum
  calc
    _ ≤ ∑ j : Fin (m + 1), ∑ _a : Fin j.val → Fin l, M ^ 2 := by
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
      apply (sq_le_sq₀ (norm_nonneg _) hM).mpr
      have h := (iteratedFDeriv ℝ j.val (fun q => (u.val (A.param i q)).val) p).le_opNorm
        (fun b => EuclideanSpace.single (a b) 1)
      have hunit (b : Fin j.val) : ‖(EuclideanSpace.single (a b) 1 : Vec l)‖ = 1 := by
        simpa only [EuclideanSpace.basisFun_apply] using
          (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one (a b)
      simp only [hunit, Finset.prod_const_one, mul_one] at h
      exact h.trans (hderiv j.val (Nat.le_of_lt_succ j.isLt))
    _ = _ := by
      rw [← Fintype.sum_sigma (fun _ : (j : Fin (m + 1)) × (Fin j.val → Fin l) => M ^ 2)]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

set_option cleanup.letToHave false in
/-- On a fixed finite precompact chart cover, uniform ordinary derivative bounds through order
`m` control the completed `H^m` norm of a smooth normal section. -/
theorem LinkAtlas.exists_norm_smoothLinkSobolev_le_of_chart_derivative_bounds
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ)
    {k : ℕ} (i : Fin k → Fin A.count) (K : Fin k → Set (Vec l))
    (hK : ∀ b, IsCompact (K b)) (hsource : ∀ b, K b ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (M : ℝ), 0 ≤ M →
      (∀ b j, j ≤ m → ∀ p ∈ K b,
        ‖iteratedFDeriv ℝ j (fun q => (u.val (A.param (i b) q)).val) p‖ ≤ M) →
      ‖smoothLinkSobolev A hsphere m u‖ ≤ C * M := by
  classical
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  choose c hc hcomp using fun b : Fin k =>
    A.exists_linkChartJet_squareNorm_comparison_on_compact hsphere (i b) m (hK b) (hsource b)
  let N : ℝ := Fintype.card ((j : Fin (m + 1)) × (Fin j.val → Fin l))
  let B := (∑ b : Fin k, c b) * N
  let V := (A.riemannianVolume univ).toReal
  have hB : 0 ≤ B := mul_nonneg (Finset.sum_nonneg fun b _ => hc b) (Nat.cast_nonneg _)
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  refine ⟨Real.sqrt (B * V), Real.sqrt_nonneg _, ?_⟩
  intro u M hM hderiv
  let w := smoothLinkSobolev A hsphere m u
  obtain ⟨F, hFcont, hFchart, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere u w.val
      (ae_smoothLinkSobolev A hsphere u)
  let J := (j : Fin (m + 1)) × (Fin j.val → Fin d)
  let f (t : J) (θ : Γ) : ℝ≥0∞ := ENNReal.ofReal (‖F t.1 t.2 θ‖ ^ 2)
  have hf (t : J) : Measurable (f t) := ((hFcont t.1 t.2).norm.pow 2).measurable.ennreal_ofReal
  have hpoint (θ : Γ) : (∑ t : J, f t θ) ≤ ENNReal.ofReal (B * M ^ 2) := by
    obtain ⟨b, p, hp, rfl⟩ := hcover θ
    have henergy : (∑ t : J, f t (A.param (i b) p)) =
        ENNReal.ofReal (linkChartFrameDerivativeSquareSum A (i b) m u p) := by
      unfold linkChartFrameDerivativeSquareSum
      rw [Fintype.sum_sigma, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      refine Finset.sum_congr rfl fun a _ => ?_
      change ENNReal.ofReal (‖F j a (A.param (i b) p)‖ ^ 2) = _
      rw [hFchart j a (i b) p (hsource b hp)]
    rw [henergy]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ c b * linkChartOrdinaryDerivativeSquareSum A (i b) m u p := (hcomp b u p hp).2
      _ ≤ c b * (N * M ^ 2) := mul_le_mul_of_nonneg_left
        (linkChartOrdinaryDerivativeSquareSum_le A (i b) m u p hM
          (fun j hj => hderiv b j hj p hp)) (hc b)
      _ ≤ B * M ^ 2 := by
        change c b * (N * M ^ 2) ≤ ((∑ b : Fin k, c b) * N) * M ^ 2
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun b _ => hc b) (Finset.mem_univ b))
          (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))
  have hsq : ENNReal.ofReal (‖w‖ ^ 2) ≤ ENNReal.ofReal ((B * V) * M ^ 2) := by
    calc
      _ = ∑ t : J, ∫⁻ θ, f t θ ∂A.riemannianVolume := by
        rw [Fintype.sum_sigma]
        exact hnorm
      _ = ∫⁻ θ, ∑ t : J, f t θ ∂A.riemannianVolume :=
        (lintegral_finsetSum _ (fun t _ => hf t)).symm
      _ ≤ ∫⁻ _ : Γ, ENNReal.ofReal (B * M ^ 2) ∂A.riemannianVolume := lintegral_mono hpoint
      _ = _ := by
        rw [lintegral_const, mul_right_comm B V (M ^ 2),
          ENNReal.ofReal_mul (mul_nonneg hB (sq_nonneg _)),
          ENNReal.ofReal_toReal (measure_ne_top _ _)]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM)).mp
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hB hV)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hB hV) (sq_nonneg _))).mp hsq

/-- On the same chart cover, the estimate applies to differences of realized smooth normal sections. -/
theorem LinkAtlas.exists_norm_sub_smoothLinkSobolev_le_of_chart_derivative_bounds
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (m : ℕ)
    {k : ℕ} (i : Fin k → Fin A.count) (K : Fin k → Set (Vec l))
    (hK : ∀ b, IsCompact (K b)) (hsource : ∀ b, K b ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' K b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u v : SmoothNormalSection A) (M : ℝ), 0 ≤ M →
      (∀ b j, j ≤ m → ∀ p ∈ K b,
        ‖iteratedFDeriv ℝ j (fun q =>
          (u.val (A.param (i b) q)).val - (v.val (A.param (i b) q)).val) p‖ ≤ M) →
      ‖smoothLinkSobolev A hsphere m u - smoothLinkSobolev A hsphere m v‖ ≤ C * M := by
  obtain ⟨C, hC, hbound⟩ :=
    A.exists_norm_smoothLinkSobolev_le_of_chart_derivative_bounds hsphere m i K hK hsource hcover
  refine ⟨C, hC, fun u v M hM hderiv => ?_⟩
  let w : SmoothNormalSection A := ⟨fun θ => u.val θ - v.val θ, fun b j => (u.2 b j).sub (v.2 b j)⟩
  have hw : smoothLinkSobolev A hsphere m w =
      smoothLinkSobolev A hsphere m u - smoothLinkSobolev A hsphere m v := by
    simpa only [one_smul, neg_smul, sub_eq_add_neg] using
      smoothLinkSobolev_linear_combination A hsphere m u v w 1 (-1)
        (fun θ => by simp only [w, one_smul, neg_smul, sub_eq_add_neg])
  rw [← hw]
  exact hbound w M hM hderiv

end

end Schauder
