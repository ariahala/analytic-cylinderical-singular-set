import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightInterpolation

/-! # Uniform Cauchy convergence of smooth height jets from angular convergence -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped NNReal ContDiff Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private def subSmoothNormalSection (U V : SmoothNormalSection A) : SmoothNormalSection A := by
  refine ⟨fun θ => U.val θ - V.val θ, ?_⟩
  intro j m
  simpa only [Submodule.coe_sub] using (U.property j m).sub (V.property j m)

private theorem smoothLinkSobolev_subSmoothNormalSection
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U V : SmoothNormalSection A) :
    smoothLinkSobolev A hsphere 0 (subSmoothNormalSection U V) =
      smoothLinkSobolev A hsphere 0 U - smoothLinkSobolev A hsphere 0 V := by
  have hsub (θ : Γ) : (subSmoothNormalSection U V).val θ =
      (1 : ℝ) • U.val θ + (-1 : ℝ) • V.val θ := by
    change U.val θ - V.val θ = _
    rw [one_smul, neg_one_smul, sub_eq_add_neg]
  simpa only [one_smul, neg_one_smul, sub_eq_add_neg] using
    smoothLinkSobolev_linear_combination A hsphere 0 U V (subSmoothNormalSection U V) 1 (-1) hsub

private theorem smoothLinkHolderHeight_subSmoothNormalSection
    (C : AnnularChartCover A) (hα : α ≤ 1) (U V : SmoothNormalSection A) :
    smoothLinkHolderHeight C hα (subSmoothNormalSection U V) =
      smoothLinkHolderHeight C hα U - smoothLinkHolderHeight C hα V := by
  apply Subtype.ext
  funext j
  apply CkHolderSpaceOn.ext
  intro p
  let X := (smoothLinkHolderHeight C hα U).val j
  let Y := (smoothLinkHolderHeight C hα V).val j
  let θ := A.param (C.index j) p
  have hsub : (X - Y) p = X p - Y p := by
    rw [show X - Y = X + (-1 : ℝ) • Y by rw [neg_one_smul, sub_eq_add_neg],
      CkHolderSpaceOn.coe_add, Pi.add_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply,
      neg_one_smul, ← sub_eq_add_neg]
  change (smoothLinkHolderHeight C hα (subSmoothNormalSection U V)).val j p = (X - Y) p
  calc
    _ = ((subSmoothNormalSection U V).val θ).val := smoothLinkHolderHeight_apply C hα _ j p
    _ = (U.val θ).val - (V.val θ).val :=
      Submodule.coe_sub (sphericalNormalFiber Γ θ) (U.val θ) (V.val θ)
    _ = X p - Y p := congrArg₂ Sub.sub (smoothLinkHolderHeight_apply C hα U j p).symm
      (smoothLinkHolderHeight_apply C hα V j p).symm
    _ = _ := hsub.symm

private theorem two_term_cauchy_bound {ε M B : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hB : 0 ≤ B)
    {a b : ℝ} (ha : a ≤ 2 * M) (hb : b < ε / (2 * (B + 1))) (hb₀ : 0 ≤ b) :
    (ε / (4 * (M + 1))) * a + B * b < ε := by
  have hMden : 0 < 4 * (M + 1) := by positivity
  have hBden : 0 < B + 1 := by positivity
  have h₁ : (ε / (4 * (M + 1))) * a ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left ha (div_nonneg hε.le hMden.le)).trans
      (by rw [div_mul_eq_mul_div]; exact (div_le_iff₀ hMden).2 (by linarith only [hε]))
  have h₂ : B * b < ε / 2 := by
    calc
      _ ≤ (B + 1) * b := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hb₀
      _ < (B + 1) * (ε / (2 * (B + 1))) := mul_lt_mul_of_pos_left hb hBden
      _ = _ := by field_simp [hBden.ne']
  linarith only [h₁, h₂]

set_option maxHeartbeats 900000 in
/-- A uniformly bounded sequence of smooth Hölder heights whose angular
`L²` values are Cauchy is Cauchy in every derivative sup norm through order
two on each enlarged height chart. -/
theorem AnnularChartCover.cauchySeq_iteratedFDeriv_smoothLinkHolderHeight
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα₀ : 0 < α) (hα₁ : α ≤ 1) (U : ℕ → SmoothNormalSection A) {M : ℝ}
    (hM : ∀ n, ‖smoothLinkHolderHeight C hα₁ (U n)‖ ≤ M)
    (hL₂ : CauchySeq fun n => smoothLinkSobolev A hsphere 0 (U n))
    (j : Fin C.count) (i : Fin 3) :
    CauchySeq fun n => ((smoothLinkHolderHeight C hα₁ (U n)).val j).iteratedFDeriv i := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hM₀ : 0 ≤ M := by
    have h := hM 0
    change ‖(smoothLinkHolderHeight C hα₁ (U 0)).val‖ ≤ M at h
    exact (norm_nonneg _).trans h
  let t := ε / (4 * (M + 1))
  have ht : 0 < t := by dsimp only [t]; positivity
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  obtain ⟨B, hB, hInterp⟩ := C.exists_c2_jet_interpolation_on_compact_charts
    hsphere hα₀ hα₁ K (fun j => isCompact_closedBall _ _) (fun j => (C.good j).2) ht
  have hδ : 0 < ε / (2 * (B + 1)) := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hL₂ _ hδ
  refine ⟨N, fun m hm n hn => ?_⟩
  let W := subSmoothNormalSection (U m) (U n)
  let V := (smoothLinkHolderHeight C hα₁ W).val j
  have hjets : V.iteratedFDeriv i =
      ((smoothLinkHolderHeight C hα₁ (U m)).val j).iteratedFDeriv i -
      ((smoothLinkHolderHeight C hα₁ (U n)).val j).iteratedFDeriv i := by
    dsimp only [V, W]
    rw [smoothLinkHolderHeight_subSmoothNormalSection]
    change (((smoothLinkHolderHeight C hα₁ (U m)).val j) -
      ((smoothLinkHolderHeight C hα₁ (U n)).val j)).iteratedFDeriv i = _
    rw [← CkHolderSpaceOn.iteratedFDerivL_apply, map_sub]
    simp only [CkHolderSpaceOn.iteratedFDerivL_apply]
  let a := ‖smoothLinkHolderHeight C hα₁ W‖
  let b := ‖smoothLinkSobolev A hsphere 0 W‖
  have ha₀ : 0 ≤ a := by
    change 0 ≤ ‖(smoothLinkHolderHeight C hα₁ W).val‖
    exact norm_nonneg _
  have hb₀ : 0 ≤ b := by
    change 0 ≤ ‖(smoothLinkSobolev A hsphere 0 W).val‖
    exact norm_nonneg _
  have ha : a ≤ 2 * M := by
    dsimp only [a, W]
    rw [smoothLinkHolderHeight_subSmoothNormalSection, two_mul]
    change ‖(smoothLinkHolderHeight C hα₁ (U m)).val -
      (smoothLinkHolderHeight C hα₁ (U n)).val‖ ≤ M + M
    exact (norm_sub_le _ _).trans (add_le_add (hM m) (hM n))
  have hb : b < ε / (2 * (B + 1)) := by
    dsimp only [b, W]
    rw [smoothLinkSobolev_subSmoothNormalSection, ← dist_eq_norm]
    exact hN m hm n hn
  have hs₀ : 0 ≤ t * a + B * b := add_nonneg (mul_nonneg ht.le ha₀) (mul_nonneg hB hb₀)
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le hs₀).2 ?_)
    (two_term_cauchy_bound hε hM₀ hB ha hb hb₀)
  intro p
  let u (q : Vec l) := (W.val (A.param (C.index j) q)).val
  have hrep (q : C.heightChartOpens j) : u q = V q :=
    (smoothLinkHolderHeight_apply C hα₁ W j q).symm
  have hjetp := DFunLike.congr_fun hjets p
  rw [sub_apply] at hjetp
  rw [dist_eq_norm, ← hjetp, ← V.iteratedFDeriv_eq (g := u) hrep i p]
  exact hInterp W j i p (ball_subset_closedBall p.property)

end

end Schauder.Analyticity
