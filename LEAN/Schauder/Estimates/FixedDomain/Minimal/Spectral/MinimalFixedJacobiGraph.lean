import Schauder.Geometry.Link.Jacobi.LinkJacobiGraphLowerOrders
import Schauder.Geometry.Link.Jacobi.LinkJacobiH2GraphClosed
import Schauder.Geometry.Link.Jacobi.LinkJacobiImageUniqueness
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear
import Schauder.Geometry.Link.Jacobi.LinkRepresentedJacobiGraphSymmetry
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiGraph
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiUpperBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevLowerOrderTrans
import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich
import Schauder.ExceptionalEstimate

/-! Jacobi pairings on the completed Sobolev graph. -/

namespace Schauder

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Restricting to the same angular order retains the entire jet. -/
private theorem lowerLinkJet_refl' (A : LinkAtlas l Γ) {s : ℕ} (u : LinkSobolev A s) :
    lowerLinkJet A (le_refl s) u = u.val := by
  ext1 t
  rcases t with ⟨⟨j, hj⟩, i, a⟩
  rfl

private theorem norm_smoothJacobi_diff_le {A : LinkAtlas l Γ}
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (a C : ℝ)
    (hC : ∀ u v : SmoothNormalSection A,
      (∀ (i : Fin A.count) (p : (A.param i).source),
        (v.val ((A.param i) p.val)).val =
          a • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      Real.sqrt (linkSobolevNormSq A 0 v) ≤ C * Real.sqrt (linkSobolevNormSq A 2 u))
    (u v w z : SmoothNormalSection A)
    (hu : ∀ (i : Fin A.count) (p : (A.param i).source),
      (v.val ((A.param i) p.val)).val =
        a • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
    (hw : ∀ (i : Fin A.count) (p : (A.param i).source),
      (z.val ((A.param i) p.val)).val =
        a • (w.val ((A.param i) p.val)).val - linkJacobiAt A w i p) :
    ‖smoothLinkSobolev A hsphere 0 v - smoothLinkSobolev A hsphere 0 z‖ ≤
      C * ‖smoothLinkSobolev A hsphere 2 u - smoothLinkSobolev A hsphere 2 w‖ := by
  let U : SmoothNormalSection A :=
    ⟨fun θ => u.val θ - w.val θ, fun i m => (u.property i m).sub (w.property i m)⟩
  let V : SmoothNormalSection A :=
    ⟨fun θ => v.val θ - z.val θ, fun i m => (v.property i m).sub (z.property i m)⟩
  have hUV (i : Fin A.count) (p : (A.param i).source) :
      (V.val ((A.param i) p.val)).val =
        a • (U.val ((A.param i) p.val)).val - linkJacobiAt A U i p := by
    have hlin := A.linkJacobiAt_linear_combination hsphere u w U 1 (-1)
      (by simp [U, sub_eq_add_neg]) i p
    change (v.val ((A.param i) p.val)).val - (z.val ((A.param i) p.val)).val =
      a • ((u.val ((A.param i) p.val)).val - (w.val ((A.param i) p.val)).val) -
        linkJacobiAt A U i p
    rw [hu, hw, hlin, smul_sub]
    simp only [one_smul, neg_smul]
    abel
  have hU : smoothLinkSobolev A hsphere 2 U =
      smoothLinkSobolev A hsphere 2 u - smoothLinkSobolev A hsphere 2 w := by
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
      smoothLinkSobolev_linear_combination A hsphere 2 u w U 1 (-1)
        (by simp [U, sub_eq_add_neg])
  have hV : smoothLinkSobolev A hsphere 0 V =
      smoothLinkSobolev A hsphere 0 v - smoothLinkSobolev A hsphere 0 z := by
    simpa only [one_smul, neg_smul, ← sub_eq_add_neg] using
      smoothLinkSobolev_linear_combination A hsphere 0 v z V 1 (-1)
        (by simp [V, sub_eq_add_neg])
  rw [← hV, ← hU, norm_smoothLinkSobolev, norm_smoothLinkSobolev]
  exact hC U V hUV

private theorem cauchySeq_of_dist_le_mul {X Y : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] {x : ℕ → X} {y : ℕ → Y}
    {C : ℝ} (hC : 0 ≤ C) (hx : CauchySeq x)
    (hdist : ∀ i j, dist (y i) (y j) ≤ C * dist (x i) (x j)) :
    CauchySeq y := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have hCp : 0 < C + 1 := by linarith only [hC]
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hx (ε / (C + 1)) (div_pos hε hCp)
  refine ⟨N, fun i hi j hj => (hdist i j).trans_lt ?_⟩
  calc
    _ ≤ (C + 1) * dist (x i) (x j) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ < ε := (lt_div_iff₀' hCp).mp (hN i hi j hj)

/-- Every pair in the completed graph is the limit of smooth graph pairs. -/
private theorem exists_smoothJacobiGraph_sequence (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    (u : LinkSobolev A 2) (v : LinkSobolev A 0)
    (h : has_jacobi_value A shift (le_refl 2) u v) :
    ∃ U V : ℕ → SmoothNormalSection A,
      (∀ j, has_jacobi_value A shift (le_refl 2)
        (smoothLinkSobolev A hsphere 2 (U j)) (smoothLinkSobolev A hsphere 0 (V j))) ∧
      Tendsto (fun j => smoothLinkSobolev A hsphere 2 (U j)) atTop (𝓝 u) ∧
      Tendsto (fun j => smoothLinkSobolev A hsphere 0 (V j)) atTop (𝓝 v) := by
  let : CompleteSpace (LinkSobolev A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.mp (denseRange_smoothLinkSobolev A hsphere 2 u)
  choose U hU using hx
  have hu : Tendsto (fun j => smoothLinkSobolev A hsphere 2 (U j)) atTop (𝓝 u) := by
    simpa only [hU] using hlim
  choose V hV using fun j => A.exists_shiftedJacobi_smoothSection hsphere (-shift) (U j)
  let y (j : ℕ) := smoothLinkSobolev A hsphere 0 (V j)
  obtain ⟨C, hCp, hC⟩ := A.exists_global_shiftedJacobi_norm_le hsphere (-shift) 0
  have hdist (m n : ℕ) : dist (y m) (y n) ≤ C *
      dist (smoothLinkSobolev A hsphere 2 (U m)) (smoothLinkSobolev A hsphere 2 (U n)) := by
    rw [dist_eq_norm, dist_eq_norm]
    exact norm_smoothJacobi_diff_le hsphere (-shift) C hC (U m) (V m) (U n) (V n) (hV m) (hV n)
  have hCauchy : CauchySeq y := cauchySeq_of_dist_le_mul hCp hu.cauchySeq hdist
  obtain ⟨w, hw⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hUV (j : ℕ) : has_jacobi_value A shift (le_refl 2)
      (smoothLinkSobolev A hsphere 2 (U j)) (y j) :=
    has_jacobi_value_smoothLinkSobolev A hsphere shift (le_refl 2) _ _ (hV j)
  let G := {uv : LinkSobolev A 2 × LinkSobolev A 0 |
    has_jacobi_value A shift (le_refl 2) uv.1 uv.2}
  have hClosed : IsClosed G := isClosed_linkJacobiGraph_two_zero A shift
  have hIn (j : ℕ) : (smoothLinkSobolev A hsphere 2 (U j), y j) ∈ G := hUV j
  have hInLim : (u, w) ∈ G := hClosed.mem_of_tendsto (hu.prodMk_nhds hw) (Eventually.of_forall hIn)
  have hlimGraph : has_jacobi_value A shift (le_refl 2) u w := hInLim
  have heq : v = w := Subtype.ext (by
    simpa only [lowerLinkJet_refl'] using lowerLinkJet_eq_of_has_jacobi_value A (le_refl 2) h hlimGraph)
  rw [← heq] at hw
  exact ⟨U, V, hUV, hu, hw⟩

private theorem inner_eq_of_linkJacobi_graph_smooth_test (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    {u w : LinkSobolev A 2} {v z : LinkSobolev A 0}
    (hw : w.val ∈ smoothLinkJets A 2)
    (huv : has_jacobi_value A shift (le_refl 2) u v)
    (hwz : has_jacobi_value A shift (le_refl 2) w z) :
    ⟪v.val, lowerLinkJet A (Nat.zero_le 2) w⟫_ℝ =
      ⟪lowerLinkJet A (Nat.zero_le 2) u, z.val⟫_ℝ := by
  obtain ⟨U, V, hUV, hu, hv⟩ := exists_smoothJacobiGraph_sequence A hsphere shift u v huv
  let L := (linkSobolevSubspace A 0).subtypeL.comp (lowerLinkSobolevCLM A (Nat.zero_le 2))
  have hu' : Tendsto (fun j => lowerLinkJet A (Nat.zero_le 2) (smoothLinkSobolev A hsphere 2 (U j)))
      atTop (𝓝 (lowerLinkJet A (Nat.zero_le 2) u)) := by
    simpa only [Function.comp_def, L, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, lowerLinkSobolevCLM_val] using
      (L.continuous.tendsto u).comp hu
  have hv' : Tendsto (fun j => (smoothLinkSobolev A hsphere 0 (V j)).val) atTop (𝓝 v.val) :=
    (continuous_subtype_val.tendsto v).comp hv
  apply tendsto_nhds_unique_of_eventuallyEq
    (hv'.inner tendsto_const_nhds) (hu'.inner tendsto_const_nhds)
  apply Eventually.of_forall
  intro j
  exact inner_eq_of_represented_link_jacobi_graph_pairs A hsphere shift
    ⟨U j, ae_smoothLinkSobolev A hsphere (U j)⟩ hw (hUV j) hwz

/-- Pairing a completed shifted Jacobi image with a smooth eigenfield
multiplies its coefficient by the corresponding shifted eigenvalue. -/
theorem linkModeCoeff_has_shiftedJacobi_value (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) {r s : ℕ} (hr : 2 ≤ r)
    {u : LinkSobolev A r} {v : LinkSobolev A s}
    (h : has_shifted_jacobi_value A k hr u v)
    (W : SmoothNormalSection A) {μ : ℝ} (hW : satisfies_link_eigen_equation A μ W) :
    let b := (smoothLinkSobolev A hsphere 0 W).val
    linkModeCoeff A v b = (μ - ((k : ℝ) - 1)) * linkModeCoeff A u b := by
  let σ := (k : ℝ) - 1
  let w₂ := smoothLinkSobolev A hsphere 2 W
  let w₀ := smoothLinkSobolev A hsphere 0 W
  have hw : has_shifted_jacobi_value A k (le_refl 2) w₂ ((μ - σ) • w₀) :=
    has_shifted_jacobi_value_smooth_eigenjet (le_refl 2) W hW w₂ w₀
      (ae_smoothLinkSobolev A hsphere W) (ae_smoothLinkSobolev A hsphere W)
  have hu := (has_jacobi_value_iff_lower_orders A σ hr u v).1 h
  have hinner := inner_eq_of_linkJacobi_graph_smooth_test A hsphere σ
    ⟨W, ae_smoothLinkSobolev A hsphere W⟩ hu hw
  rw [lowerLinkJet_smoothLinkSobolev, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM,
    Submodule.coe_smul, real_inner_smul_right] at hinner
  exact hinner

end

end Schauder
