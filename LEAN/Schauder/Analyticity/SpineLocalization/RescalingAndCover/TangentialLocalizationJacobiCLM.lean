import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHigh
import Schauder.Geometry.Link.Jacobi.LinkGlobalJacobiEstimate
import Schauder.Geometry.Link.Jacobi.LinkJacobiH2GraphClosed
import Schauder.Geometry.Link.Jacobi.LinkJacobiImageUniqueness
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiGraph
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiUpperBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevRestrictionInjective

/-!
# The completed angular Jacobi operator for localization

The smooth upper estimate constructs the Jacobi image on completed sections.
Closedness at order two identifies that image with the stored chart graph.
The smooth elliptic estimate then controls the higher-order input by the
image and the value jet.
-/

namespace Schauder.Analyticity

open Filter Set
open scoped Topology

open private has_jacobi_value_zero_smul
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuotHigh

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem isClosed_jacobi_pair (A : LinkAtlas l Γ) (shift : ℝ)
    {r s : ℕ} (hr : 2 ≤ r) :
    IsClosed {uv : LinkSobolev A r × LinkSobolev A s |
      has_jacobi_value A shift hr uv.1 uv.2} := by
  let F : LinkSobolev A r × LinkSobolev A s → LinkSobolev A 2 × LinkSobolev A 0 :=
    fun uv => (lowerLinkSobolevCLM A hr uv.1, lowerLinkSobolevCLM A (Nat.zero_le s) uv.2)
  have hF : Continuous F :=
    ((lowerLinkSobolevCLM A hr).continuous.comp continuous_fst).prodMk
      ((lowerLinkSobolevCLM A (Nat.zero_le s)).continuous.comp continuous_snd)
  convert (isClosed_linkJacobiGraph_two_zero A shift).preimage hF using 1
  ext uv
  exact has_jacobi_value_iff_lower_orders A shift hr uv.1 uv.2

private theorem jacobi_pair_image_unique (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r s : ℕ} (hr : 2 ≤ r)
    {u : LinkSobolev A r} {v w : LinkSobolev A s}
    (hv : has_jacobi_value A 0 hr u v) (hw : has_jacobi_value A 0 hr u w) : v = w := by
  apply lowerLinkSobolevCLM_injective A hsphere (Nat.zero_le s)
  apply Subtype.ext
  simpa only [lowerLinkSobolevCLM_val] using lowerLinkJet_eq_of_has_jacobi_value A hr hv hw

private theorem norm_smoothJacobi_sub_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (C : ℝ)
    (hC : ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        (0 : ℝ) • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A s v) ≤ C * Real.sqrt (linkSobolevNormSq A (s + 2) u))
    (u v w z : SmoothNormalSection A)
    (hu : ∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
      (0 : ℝ) • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
    (hw : ∀ (i : Fin A.count) (p : (A.param i).source), (z.val ((A.param i) p.val)).val =
      (0 : ℝ) • (w.val ((A.param i) p.val)).val - linkJacobiAt A w i p) :
    ‖smoothLinkSobolev A hsphere s v - smoothLinkSobolev A hsphere s z‖ ≤
      C * ‖smoothLinkSobolev A hsphere (s + 2) u - smoothLinkSobolev A hsphere (s + 2) w‖ := by
  let U : SmoothNormalSection A :=
    ⟨fun θ => u.val θ - w.val θ, fun i m => (u.property i m).sub (w.property i m)⟩
  let V : SmoothNormalSection A :=
    ⟨fun θ => v.val θ - z.val θ, fun i m => (v.property i m).sub (z.property i m)⟩
  have hUV (i : Fin A.count) (p : (A.param i).source) :
      (V.val ((A.param i) p.val)).val =
        (0 : ℝ) • (U.val ((A.param i) p.val)).val - linkJacobiAt A U i p := by
    have hlin := A.linkJacobiAt_linear_combination hsphere u w U 1 (-1)
      (by simp [U, sub_eq_add_neg]) i p
    change (v.val ((A.param i) p.val)).val - (z.val ((A.param i) p.val)).val =
      (0 : ℝ) • ((u.val ((A.param i) p.val)).val - (w.val ((A.param i) p.val)).val) -
        linkJacobiAt A U i p
    rw [hu, hw, hlin]
    simp only [zero_smul, one_smul, neg_smul]
    abel
  have hU : smoothLinkSobolev A hsphere (s + 2) U =
      smoothLinkSobolev A hsphere (s + 2) u - smoothLinkSobolev A hsphere (s + 2) w := by
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
      smoothLinkSobolev_linear_combination A hsphere (s + 2) u w U 1 (-1)
        (by simp [U, sub_eq_add_neg])
  have hV : smoothLinkSobolev A hsphere s V =
      smoothLinkSobolev A hsphere s v - smoothLinkSobolev A hsphere s z := by
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
      smoothLinkSobolev_linear_combination A hsphere s v z V 1 (-1)
        (by simp [V, sub_eq_add_neg])
  rw [← hV, ← hU, norm_smoothLinkSobolev, norm_smoothLinkSobolev]
  exact hC U V hUV

private theorem cauchySeq_of_dist_le_mul {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : ℕ → X} {y : ℕ → Y}
    {C : ℝ} (hC : 0 ≤ C) (hx : CauchySeq x)
    (hdist : ∀ i j, dist (y i) (y j) ≤ C * dist (x i) (x j)) : CauchySeq y := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hCp : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / (C + 1)) (div_pos hε hCp)
  refine ⟨N, fun i hi j hj => (hdist i j).trans_lt ?_⟩
  calc
    _ ≤ (C + 1) * dist (x i) (x j) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε := (lt_div_iff₀' hCp).mp (hN i hi j hj)

set_option maxHeartbeats 800000 in
private theorem exists_smoothJacobi_approximants (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (hupper : ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        (0 : ℝ) • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A s v) ≤ B * Real.sqrt (linkSobolevNormSq A (s + 2) u))
    (u : LinkSobolev A (s + 2)) :
    ∃ (U V : ℕ → SmoothNormalSection A) (v : LinkSobolev A s),
      (∀ j (i : Fin A.count) (p : (A.param i).source), ((V j).val ((A.param i) p.val)).val =
        (0 : ℝ) • ((U j).val ((A.param i) p.val)).val - linkJacobiAt A (U j) i p) ∧
      Tendsto (fun j => smoothLinkSobolev A hsphere (s + 2) (U j)) atTop (𝓝 u) ∧
      Tendsto (fun j => smoothLinkSobolev A hsphere s (V j)) atTop (𝓝 v) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp
    (denseRange_smoothLinkSobolev A hsphere (s + 2) u)
  choose U hU using hx
  let US (j : ℕ) := smoothLinkSobolev A hsphere (s + 2) (U j)
  have hu : Tendsto US atTop (𝓝 u) := by
    simpa only [US, hU] using hlim
  choose V hV using fun j => A.exists_shiftedJacobi_smoothSection hsphere 0 (U j)
  let VS (j : ℕ) := smoothLinkSobolev A hsphere s (V j)
  have hdist (i j : ℕ) : dist (VS i) (VS j) ≤ B * dist (US i) (US j) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_smoothJacobi_sub_le A hsphere s B hupper (U i) (V i) (U j) (V j) (hV i) (hV j)
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_dist_le_mul hB hu.cauchySeq hdist)
  exact ⟨U, V, v, hV, hu, hv⟩

set_option maxHeartbeats 800000 in
private theorem has_jacobi_value_of_smooth_limits (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r s : ℕ} (hr : 2 ≤ r)
    (U V : ℕ → SmoothNormalSection A)
    (hV : ∀ j (i : Fin A.count) (p : (A.param i).source), ((V j).val ((A.param i) p.val)).val =
      (0 : ℝ) • ((U j).val ((A.param i) p.val)).val - linkJacobiAt A (U j) i p)
    {u : LinkSobolev A r} {v : LinkSobolev A s}
    (hu : Tendsto (fun j => smoothLinkSobolev A hsphere r (U j)) atTop (𝓝 u))
    (hv : Tendsto (fun j => smoothLinkSobolev A hsphere s (V j)) atTop (𝓝 v)) :
    has_jacobi_value A 0 hr u v := by
  let G := {uv : LinkSobolev A r × LinkSobolev A s | has_jacobi_value A 0 hr uv.1 uv.2}
  have hClosed : IsClosed G := isClosed_jacobi_pair A 0 hr
  let x (j : ℕ) : LinkSobolev A r × LinkSobolev A s :=
    (smoothLinkSobolev A hsphere r (U j), smoothLinkSobolev A hsphere s (V j))
  have hlim : Tendsto x atTop (𝓝 (u, v)) := hu.prodMk_nhds hv
  have hJ (j : ℕ) : x j ∈ G := by
    change has_jacobi_value A 0 hr (smoothLinkSobolev A hsphere r (U j))
      (smoothLinkSobolev A hsphere s (V j))
    exact has_jacobi_value_smoothLinkSobolev (s := s) A hsphere 0 hr (U j) (V j)
      (by simpa only [neg_zero] using hV j)
  have hlimGraph : (u, v) ∈ G := hClosed.mem_of_tendsto hlim (Eventually.of_forall hJ)
  exact hlimGraph

set_option maxHeartbeats 800000 in
private theorem exists_completed_jacobi_value_with_bounds (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧ ∀ u : LinkSobolev A (s + 2),
      ∃ v : LinkSobolev A s, has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u v ∧
        ‖v‖ ≤ B * ‖u‖ ∧
        ‖u‖ ≤ C * (‖v‖ + ‖lowerLinkSobolevCLM A (Nat.zero_le (s + 2)) u‖) := by
  obtain ⟨B, hB, hupper⟩ := A.exists_global_shiftedJacobi_norm_le hsphere 0 s
  obtain ⟨C, hC, hlower⟩ := A.exists_global_shiftedJacobi_elliptic_estimate hsphere 0 s
  refine ⟨B, C, hB, hC, ?_⟩
  intro u
  obtain ⟨U, V, v, hV, hu, hv⟩ := exists_smoothJacobi_approximants A hsphere s hB hupper u
  have hgraph := has_jacobi_value_of_smooth_limits A hsphere (by omega : 2 ≤ s + 2) U V hV hu hv
  refine ⟨v, hgraph, ?_, ?_⟩
  · refine le_of_tendsto_of_tendsto' hv.norm (tendsto_const_nhds.mul hu.norm) fun j => ?_
    change ‖smoothLinkSobolev A hsphere s (V j)‖ ≤ B * ‖smoothLinkSobolev A hsphere (s + 2) (U j)‖
    rw [norm_smoothLinkSobolev, norm_smoothLinkSobolev]
    exact hupper (U j) (V j) (hV j)
  · let L := lowerLinkSobolevCLM A (Nat.zero_le (s + 2))
    have hL : Tendsto (fun j => L (smoothLinkSobolev A hsphere (s + 2) (U j))) atTop (𝓝 (L u)) :=
      (L.continuous.tendsto u).comp hu
    refine le_of_tendsto_of_tendsto' hu.norm
      (tendsto_const_nhds.mul (hv.norm.add hL.norm)) fun j => ?_
    change ‖smoothLinkSobolev A hsphere (s + 2) (U j)‖ ≤
      C * (‖smoothLinkSobolev A hsphere s (V j)‖ +
        ‖lowerLinkSobolevCLM A (Nat.zero_le (s + 2)) (smoothLinkSobolev A hsphere (s + 2) (U j))‖)
    simp only [lowerLinkSobolevCLM_smoothLinkSobolev, norm_smoothLinkSobolev]
    exact hlower (U j) (V j) (hV j)

/-- The unshifted angular Jacobi image is continuous on the completed
Sobolev scale. The elliptic estimate also bounds the input by the image and
the order-zero jet. -/
theorem exists_unshifted_linkJacobiCLM (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) :
    ∃ (J : LinkSobolev A (s + 2) →L[ℝ] LinkSobolev A s) (C : ℝ), 0 ≤ C ∧
      (∀ u, has_jacobi_value A 0 (show 2 ≤ s + 2 by omega) u (J u)) ∧
      (∀ u, ‖u‖ ≤ C * (‖J u‖ + ‖lowerLinkSobolevCLM A (Nat.zero_le (s + 2)) u‖)) := by
  obtain ⟨B, C, _, hC, hcompletion⟩ := exists_completed_jacobi_value_with_bounds A hsphere s
  choose J hJ hUpper hLower using hcompletion
  have hr : 2 ≤ s + 2 := by omega
  let Jlin : LinkSobolev A (s + 2) →ₗ[ℝ] LinkSobolev A s :=
    { toFun := J
      map_add' := by
        intro x y
        have hneg := has_jacobi_value_zero_smul A hr (-1) (hJ y)
        simp only [neg_smul, one_smul] at hneg
        have hadd := has_jacobi_value_sub A 0 hr (hJ x) hneg
        rw [sub_neg_eq_add, sub_neg_eq_add] at hadd
        exact jacobi_pair_image_unique A hsphere hr (hJ (x + y)) hadd
      map_smul' := fun c x =>
        jacobi_pair_image_unique A hsphere hr (hJ (c • x))
          (has_jacobi_value_zero_smul A hr c (hJ x)) }
  exact ⟨Jlin.mkContinuous B hUpper, C, hC, hJ, hLower⟩

end Schauder.Analyticity
