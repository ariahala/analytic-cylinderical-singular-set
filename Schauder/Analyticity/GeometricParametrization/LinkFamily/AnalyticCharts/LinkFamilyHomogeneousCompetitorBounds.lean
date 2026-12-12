import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyAnalyticHigherFamily
import Mathlib.Analysis.Analytic.Constructions
import TauCeti.Analysis.Holder.MeanValue

/-! # Homogeneous higher Hölder estimates for small minimal link graphs -/

namespace Schauder.Analyticity

open Metric Set
open scoped NNReal ContDiff Topology

/-- An analytic map vanishing at zero has a homogeneous norm bound on every
smaller closed parameter ball. The choice of ball is independent of the target norm. -/
theorem exists_norm_le_mul_of_analyticOnNhd_ball
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : E → F) {R r : ℝ} (hr : 0 ≤ r) (hRr : r < R)
    (hV : AnalyticOnNhd ℝ V (ball 0 R)) (hV0 : V 0 = 0) :
    ∃ B : ℝ, 0 < B ∧ ∀ z ∈ closedBall (0 : E) r, ‖V z‖ ≤ B * ‖z‖ := by
  let K := closedBall (0 : E) r
  have hsub : K ⊆ ball (0 : E) R := closedBall_subset_ball hRr
  have hC : ContDiffOn ℝ 1 V K := fun z hz =>
    ((hV z (hsub hz)).contDiffAt (n := 1)).contDiffWithinAt
  obtain ⟨B, hB⟩ := hC.exists_holderOnWith (convex_closedBall _ _) (isCompact_closedBall _ _)
    (α := 1) le_rfl
  refine ⟨(B : ℝ) + 1, by positivity, fun z hz => ?_⟩
  have hdist := hB.dist_le hz (mem_closedBall_self hr)
  rw [hV0, dist_zero_right, dist_zero_right, NNReal.coe_one, Real.rpow_one] at hdist
  exact hdist.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

private theorem exists_pos_operator_bound
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (P : E →L[ℝ] F) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : E, ‖P x‖ ≤ c * ‖x‖ := by
  refine ⟨‖P‖ + 1, by positivity, fun x => (P.le_opNorm x).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg x)

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option cleanup.letToHave false in
set_option maxHeartbeats 3800000 in
/-- All sufficiently small `C²` minimal competitors satisfy a homogeneous
`C^{2+n,α}` estimate. The compact chart sets and smallness threshold are
chosen once for every order. The nonnegative bound `t` controls the
competitor and its chart derivatives through order two on those sets. -/
theorem exists_c2MinimalLinkGraph_uniform_higherHolder_estimate
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hα : 0 < α) (hα₁ : α < 1)
    (hint : DegreeOneIntegrable A k) :
    ∃ (K : Fin A.count → Set (Vec l)) (η : ℝ), 0 < η ∧
      (∀ i, IsCompact (K i) ∧ K i ⊆ (A.param i).source) ∧
      (∀ θ : Γ, ∃ i, θ ∈ (A.param i) '' interior (K i)) ∧
      ∀ n : ℕ, ∃ D : ℝ, 0 < D ∧ ∀ (v : NormalSection Γ) (t : ℝ),
        isC2MinimalLinkGraph A v → 0 ≤ t → t < η →
        (∀ (i : Fin A.count) (m : ℕ), m ≤ 2 → ∀ p ∈ K i,
          ‖iteratedFDeriv ℝ m (fun q => (v (A.param i q)).val) p‖ ≤ t) →
        ∃ W : linkNormalChartHolderSpace C (2 + n) α,
          holderHeightSection C (linkHigherHolderHeightInclusionL C hα₁.le n W) = v ∧
          ‖W‖ ≤ D * t := by
  obtain ⟨V, ρ, K₀, η₀, hρ, hη₀, hV0, _, hπ, _, hHigher, hK₀, hCover₀, hClass⟩ :=
    exists_normalized_minimalLinkFamily_analytic_higher C hsphere hk hmin hα hα₁ hint
  obtain ⟨ε, M, hε, hM, hGeo₀, hMzero⟩ :=
    exists_analyticOnNhd_projectedMeanCurvature_on_normalHolderSections A C hsphere hα₁.le hα
  have hGeo : RepresentsProjectedLinkCurvature C ε M := hGeo₀
  have hM₀ : AnalyticAt ℝ M 0 := hM 0 (mem_ball_self hε)
  have hBij : Function.Bijective (holderComplementaryCurvatureDerivative C hsphere hα₁.le k M) :=
    (C.bijective_and_norm_le_holderComplementaryCurvatureDerivative
      hsphere k hk hα hα₁ M hε hM₀ hGeo).1
  obtain ⟨B, δ, hB, hδ, hBound⟩ :=
    exists_c2MinimalLinkGraph_uniform_holder_estimate C hmin hsphere hα hα₁
      hk M hε hM₀ (hMzero hmin) hGeo hBij
  obtain ⟨K₁, hK₁, _, hDouble⟩ := C.exists_compact_cores_containing_doubled_balls
  let K (i : Fin A.count) := K₀ i ∪ K₁ i
  have hK (i : Fin A.count) : IsCompact (K i) ∧ K i ⊆ (A.param i).source :=
    ⟨(hK₀ i).1.union (hK₁ i).1, union_subset (hK₀ i).2 (hK₁ i).2⟩
  have hCover (θ : Γ) : ∃ i, θ ∈ (A.param i) '' interior (K i) := by
    obtain ⟨i, hi⟩ := hCover₀ θ
    exact ⟨i, image_mono (interior_mono subset_union_left) hi⟩
  let π := holderHeightDegreeOneL C hα₁.le k
  obtain ⟨c, hc, hπBound⟩ := exists_pos_operator_bound
    (E := ↥(linkNormalHolderHeightSpace C α)) (F := ↥(linkDegreeOneSubspace A k)) π
  let r : ℝ := ρ / 2
  have hr : 0 < r := half_pos hρ
  have hrρ : r < ρ := half_lt_self hρ
  let η : ℝ := min η₀ (min δ (r / (c * B)))
  have hη : 0 < η := lt_min hη₀ (lt_min hδ (div_pos hr (mul_pos hc hB)))
  have hη₀' : η ≤ η₀ := min_le_left _ _
  have hηδ : η ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have hηr : η ≤ r / (c * B) := (min_le_right _ _).trans (min_le_right _ _)
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) :=
    finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.proper ℝ _
  refine ⟨K, η, hη, hK, hCover, ?_⟩
  intro n
  obtain ⟨W, hW, hRepr⟩ := hHigher n
  let _ : CompleteSpace ↥(linkNormalChartHolderSpace C (2 + n) α) :=
    (isClosed_linkNormalChartHolderSpace C (2 + n) α).completeSpace_coe
  have hW0 : W 0 = 0 := by
    apply linkHigherHolderHeightInclusionL_injective C hα₁.le n
    rw [hRepr 0 (mem_ball_self hρ), hV0, map_zero]
  obtain ⟨D, hD, hLinear⟩ := exists_norm_le_mul_of_analyticOnNhd_ball W hr.le hrρ hW hW0
  refine ⟨D * (c * B), mul_pos hD (mul_pos hc hB), ?_⟩
  intro v t hv ht₀ ht hJets
  obtain ⟨b, hb, _⟩ := hClass v hv fun i m hm p hp =>
    (hJets i m hm p (Or.inl hp)).trans_lt (ht.trans_le hη₀')
  have hBase : ‖V b.val‖ ≤ B * t := by
    by_contra! hBad
    have htδ : t < δ := ht.trans_le hηδ
    have htDiv : t < ‖V b.val‖ / B := (lt_div_iff₀ hB).mpr (by simpa only [mul_comm] using hBad)
    let a : ℝ := min δ (‖V b.val‖ / B)
    have htMin : t < a := lt_min htδ htDiv
    let s : ℝ := (t + a) / 2
    have hts : t < s := by
      change t < (t + a) / 2
      linarith only [htMin]
    have hsMin : s < a := by
      change (t + a) / 2 < a
      linarith only [htMin]
    obtain ⟨W₀, hW₀, hW₀norm⟩ := hBound v s hv (ht₀.trans_lt hts)
      (hsMin.trans_le (min_le_left _ _)) fun j m p hp =>
        (hJets (C.index j) m.val (by omega) p (Or.inr (hDouble j hp))).trans_lt hts
    have hEq : V b.val = W₀ := holderHeightSection_injective C (hb.trans hW₀.symm)
    have hsBound : B * s < ‖V b.val‖ := by
      rw [mul_comm]
      exact (lt_div_iff₀ hB).mp (hsMin.trans_le (min_le_right _ _))
    exact (not_lt_of_ge hW₀norm) (hEq ▸ hsBound)
  have hbNorm : ‖b.val‖ ≤ (c * B) * t := by
    calc
      ‖b.val‖ = ‖π (V b.val)‖ := congrArg norm (hπ b.val).symm
      _ ≤ c * ‖V b.val‖ := hπBound _
      _ ≤ c * (B * t) := mul_le_mul_of_nonneg_left hBase hc.le
      _ = (c * B) * t := (mul_assoc _ _ _).symm
  have hbSmall : ‖b.val‖ < r := hbNorm.trans_lt (by
    rw [mul_comm]
    exact (lt_div_iff₀ (mul_pos hc hB)).mp (ht.trans_le hηr))
  have hbClosed : b.val ∈ closedBall (0 : ↥(linkDegreeOneSubspace A k)) r := by
    rw [mem_closedBall, dist_zero_right]
    exact hbSmall.le
  refine ⟨W b.val, ?_, ?_⟩
  · rw [hRepr b.val b.property]
    exact hb
  · calc
      ‖W b.val‖ ≤ D * ‖b.val‖ := hLinear b.val hbClosed
      _ ≤ D * ((c * B) * t) := mul_le_mul_of_nonneg_left hbNorm hD.le
      _ = (D * (c * B)) * t := (mul_assoc _ _ _).symm

end Schauder.Analyticity
