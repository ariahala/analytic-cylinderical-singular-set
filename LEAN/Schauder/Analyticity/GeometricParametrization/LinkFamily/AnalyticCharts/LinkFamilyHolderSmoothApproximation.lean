import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyEuclideanHolderApproximation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderApproximationAssemble
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderApproximationCover
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureChartCutoff
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedApproximationChartBound
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight

/-! # Smooth normal approximations with a uniform Hölder bound -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped BigOperators ContDiff Manifold NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 1300000 in
/-- Every compatible Hölder curvature field has smooth normal approximations
that converge uniformly on the link. Their canonical chart tuples satisfy a
uniform Hölder norm bound, with constant fixed before the original field. -/
theorem AnnularChartCover.exists_smooth_holderCurvatureApproximation
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα : 0 < α) (hα₁ : α ≤ 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : linkNormalHolderCurvatureSpace C α,
      ∃ V : ℕ → SmoothNormalSection A,
        (∀ n, ‖holderHeightToCurvatureL C hα₁ (smoothLinkHolderHeight C hα₁ (V n))‖ ≤ B * ‖f‖) ∧
        TendstoUniformly (fun n θ => ((V n).val θ).val)
          (fun θ => holderCurvatureEvalL C α θ f) atTop := by
  letI := A.chartedSpace
  letI := A.isManifold
  let e (j : Fin C.count) := A.param (C.index j)
  let K (j : Fin C.count) : Set (Vec l) := closedBall (C.center j) (C.radius j)
  have hK (j : Fin C.count) : IsCompact (K j) := isCompact_closedBall _ _
  have hKsource (j : Fin C.count) : K j ⊆ (e j).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good j).1])).trans (C.good j).2
  obtain ⟨ρ, χ, hρ, _, hχ⟩ := C.exists_holderApproximationCover
  have hχSmooth (j : Fin C.count) : ContDiff ℝ ∞ (χ j) := (hχ j).1
  have hχOne (j : Fin C.count) : EqOn (χ j) (fun _ => 1) (K j) := (hχ j).2.2.1
  have hχCompact (j : Fin C.count) : HasCompactSupport (χ j) := (hχ j).2.2.2.2.1
  have hχSupport (j : Fin C.count) : tsupport (χ j) ⊆ closedBall (C.center j) (2 * C.radius j) :=
    (hχ j).2.2.2.2.2.trans ball_subset_closedBall
  have hρSource (j : Fin C.count) : tsupport (fun θ => ρ j θ) ⊆ (e j).target := by
    intro θ hθ
    obtain ⟨x, hx, rfl⟩ := hρ j hθ
    exact (e j).map_source (hKsource j (ball_subset_closedBall hx))
  have hρChart (j k : Fin C.count) : ContDiffOn ℝ 1 (fun x => ρ j (e k x)) (e k).source := by
    intro x hx
    have h := (ρ j).contMDiff.contMDiffAt.comp x (A.contMDiffAt_param (i := C.index k) hx)
    have hc : ContDiffAt ℝ ∞ (fun x => ρ j (e k x)) x := h.contDiffAt
    exact ((contDiffAt_infty.mp hc) 1).contDiffWithinAt
  choose P Q hPQ using fun j =>
    exists_holderWith_and_norm_cutoff_holderCurvatureEvalL C (C.index j) hα₁ (χ j)
      ((contDiff_infty.mp (hχSmooth j)) 1) (hχCompact j) ((hχSupport j).trans (C.good j).2)
  choose B₁ L₁ hBounds using fun j k =>
    exists_holderOnWith_and_norm_le_weighted_projected_chartApproximation A hsphere
      (C.index j) (C.index k) hα₁ (hK k) (hKsource k) (fun θ => ρ j θ)
      (hρChart j k) (hρSource j)
  let Bk (k : Fin C.count) : ℝ≥0 := ∑ j, (B₁ j k + L₁ j k) * (P j + Q j)
  let B : ℝ≥0 := 1 + ∑ k, Bk k
  have hB : 0 < (B : ℝ) := by
    exact_mod_cast (show 0 < B from add_pos_of_pos_of_nonneg zero_lt_one bot_le)
  refine ⟨B, hB, fun f => ?_⟩
  obtain ⟨u, hu, _⟩ := linkNormalHolderCurvatureSpace_existsUnique_section C f
  have hEval (θ : Γ) : holderCurvatureEvalL C α θ f = (u θ).val := by
    obtain ⟨j, p, hp, rfl⟩ := C.covers θ
    let x : C.curvatureChartCore j := ⟨p, ball_subset_closedBall hp⟩
    exact (holderCurvatureEvalL_chart C f j x).trans (hu j x).symm
  let q (j : Fin C.count) (x : Vec l) := χ j x • holderCurvatureEvalL C α (e j x) f
  let D (j : Fin C.count) : ℝ≥0 := (P j + Q j) * ‖f‖₊
  have hApprox (j : Fin C.count) :
      ∃ g : ℕ → Vec l → Vec d, (∀ n, ContDiff ℝ ∞ (g n)) ∧
        (∀ n, HolderWith (D j) α (g n)) ∧ (∀ n x, ‖g n x‖ ≤ D j) ∧
        TendstoUniformly g (q j) atTop := by
    obtain ⟨hSupport, hNorm, hHolder⟩ := hPQ j f
    have hPS : P j ≤ P j + Q j := by
      simpa only [add_zero] using add_le_add (le_refl (P j)) (show 0 ≤ Q j from bot_le)
    have hQS : Q j ≤ P j + Q j := by
      simpa only [zero_add] using add_le_add (show 0 ≤ P j from bot_le) (le_refl (Q j))
    have hN (x : Vec l) : ‖q j x‖ ≤ D j :=
      (hNorm x).trans (by exact_mod_cast mul_le_mul_of_nonneg_right hPS (show 0 ≤ ‖f‖₊ from bot_le))
    have hH : HolderWith (D j) α (q j) :=
      hHolder.mono (mul_le_mul_of_nonneg_right hQS bot_le)
    obtain ⟨g, hg, _, hHg, hNg, hLg⟩ :=
      exists_smooth_support_subset_holderWith_tendstoUniformly hα hH hN
        (margin := 1) zero_lt_one (hSupport.trans (hχSupport j))
    exact ⟨g, hg, hHg, hNg, hLg⟩
  choose g hG hGH hGN hGL using hApprox
  have hLocal (j : Fin C.count) (n : ℕ) : ∃ W : SmoothNormalSection A,
      ∀ x ∈ K j, (W.val (e j x)).val = (sphericalNormalFiber Γ (e j x)).starProjection (g j n x) := by
    let φ (x : Vec l) := χ j x • g j n x
    have hφ : ContDiff ℝ ∞ φ := (hχSmooth j).smul (hG j n)
    have hφs : tsupport φ ⊆ tsupport (χ j) := tsupport_smul_subset_left _ _
    have hφc : HasCompactSupport φ := (hχCompact j).of_isClosed_subset (isClosed_tsupport _) hφs
    obtain ⟨W, hW, _⟩ := A.exists_smoothNormalSection_chart_test hsphere (C.index j) φ hφ hφc
      (hφs.trans ((hχSupport j).trans (C.good j).2))
    exact ⟨W, fun x hx => by simpa only [φ, hχOne j hx, one_smul] using hW x (hKsource j hx)⟩
  choose W hW using hLocal
  have hCoreConvergence (j : Fin C.count) : TendstoUniformlyOn
      (fun n (x : Vec l) => ((W j n).val (e j x)).val) (fun x => (u (e j x)).val) atTop (K j) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformly_iff.mp (hGL j) ε hε] with n hn x hx
    have hq : q j x = (u (e j x)).val := by simp only [q, hχOne j hx, one_smul, hEval]
    let P₀ := (sphericalNormalFiber Γ (e j x)).starProjection
    have hP₀ : P₀ ((u (e j x)).val) = (u (e j x)).val :=
      Submodule.starProjection_eq_self_iff.mpr (u (e j x)).property
    rw [hW j n x hx]
    change dist (u (e j x)).val (P₀ (g j n x)) < ε
    rw [← hP₀, dist_eq_norm, ← map_sub]
    exact ((sphericalNormalFiber Γ (e j x)).norm_starProjection_apply_le _).trans_lt (by
      rw [← dist_eq_norm, ← hq]
      exact hn x)
  obtain ⟨V, hV, hVL⟩ := C.exists_smoothNormalApproximation_of_partition u W ρ hρ hCoreConvergence
  refine ⟨V, ?_, by simpa only [hEval] using hVL⟩
  intro n
  let Vh := smoothLinkHolderHeight C hα₁ (V n)
  let Vf := holderHeightToCurvatureL C hα₁ Vh
  change ‖Vf.val‖ ≤ (B : ℝ) * ‖f‖
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hB.le (norm_nonneg _))).2
  intro k
  let v (j : Fin C.count) (x : Vec l) := ρ j (e k x) •
    (sphericalNormalFiber Γ (e k x)).starProjection (g j n ((e j).symm (e k x)))
  have hweighted (j : Fin C.count) :
      (∀ x ∈ K k, ‖v j x‖ ≤ (↑(B₁ j k * D j) : ℝ)) ∧
      HolderOnWith (L₁ j k * D j) α (v j) (K k) :=
    hBounds j k (g j n) (D j) (hGN j n) (hGH j n)
  have hterm (j : Fin C.count) (x : Vec l) :
      ρ j (e k x) • ((W j n).val (e k x)).val = v j x := by
    by_cases hzero : ρ j (e k x) = 0
    · simp [v, hzero]
    · obtain ⟨p, hp, hθ⟩ := hρ j (subset_tsupport _ hzero)
      have hpK := ball_subset_closedBall hp
      change ρ j (e k x) • ((W j n).val (e k x)).val = ρ j (e k x) •
        (sphericalNormalFiber Γ (e k x)).starProjection (g j n ((e j).symm (e k x)))
      rw [← hθ, (e j).left_inv (hKsource j hpK), hW j n p hpK]
  have hp (x : C.curvatureChartCore k) : Vf.val k x = ∑ j, v j x := by
    calc
      _ = ((V n).val (e k x)).val :=
        (holderHeightToCurvatureL_apply C hα₁ Vh k x).trans
          (smoothLinkHolderHeight_apply C hα₁ (V n) k (C.coreToHeight k x))
      _ = ∑ j, ρ j (e k x) • ((W j n).val (e k x)).val := hV n (e k x)
      _ = _ := Finset.sum_congr rfl fun j _ => hterm j x
  let BN : ℝ≥0 := ∑ j, B₁ j k * D j
  let HN : ℝ≥0 := ∑ j, L₁ j k * D j
  have hVN (x : C.curvatureChartCore k) : ‖Vf.val k x‖ ≤ BN := by
    rw [hp x]
    refine (norm_sum_le _ _).trans ?_
    rw [show BN = ∑ j, B₁ j k * D j from rfl, NNReal.coe_sum]
    exact Finset.sum_le_sum fun j _ => (hweighted j).1 x x.property
  have hVH : HolderWith HN α (Vf.val k) := by
    have hSum : HolderWith HN α (fun x : C.curvatureChartCore k => ∑ j, v j x) :=
      HolderWith.sum (fun j _ => (hweighted j).2.holderWith)
    exact fun x y => by simpa only [← hp x, ← hp y] using hSum.edist_le x y
  have hVNHolder : ‖Vf.val k‖ ≤ (BN : ℝ) + (HN : ℝ) :=
    HolderSpace.norm_le_of_norm_le_of_holderWith BN.coe_nonneg hVN hVH
  have hCoeff : BN + HN = Bk k * ‖f‖₊ := by
    dsimp only [BN, HN, Bk, D]
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hCoeffR : (BN : ℝ) + (HN : ℝ) = (Bk k : ℝ) * ‖f‖ := by
    simpa only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm] using
      congrArg (fun z : ℝ≥0 => (z : ℝ)) hCoeff
  have hBk : Bk k ≤ B := by
    refine (Finset.single_le_sum (f := Bk) (fun _ _ => bot_le) (Finset.mem_univ k)).trans ?_
    simpa only [B, zero_add] using add_le_add (show (0 : ℝ≥0) ≤ 1 from bot_le) (le_refl (∑ j, Bk j))
  rw [hCoeffR] at hVNHolder
  exact hVNHolder.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hBk) (norm_nonneg _))

end

end Schauder.Analyticity
