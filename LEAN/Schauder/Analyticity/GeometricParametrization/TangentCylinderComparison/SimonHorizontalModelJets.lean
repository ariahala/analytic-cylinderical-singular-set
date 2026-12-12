import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyProjectedMeanCurvature
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnulusCore
import Schauder.Estimates.FixedDomain.Minimal.LinkDegreeOneFinite

/-! # Uniform chart derivatives of the deformed cylindrical model -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

private theorem contDiffAt_spatialJet {B X Y : Type*}
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : B × X → Y) (p : B × X)
    (hf : ContDiffAt ℝ ∞ f p) (j : ℕ) :
    ContDiffAt ℝ ∞ (fun z : B × X => iteratedFDeriv ℝ j (fun x => f (z.1, x)) z.2) p := by
  induction j with
  | zero =>
    exact (continuousMultilinearCurryFin0 ℝ X Y).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hf
  | succ j ih =>
    let g (s : B × X) (x : X) := iteratedFDeriv ℝ j (fun y => f (s.1, y)) x
    have h : ContDiffAt ℝ ∞ (Function.uncurry g) (p, p.2) :=
      ih.comp (p, p.2) ((contDiffAt_fst.comp _ contDiffAt_fst).prodMk contDiffAt_snd)
    have hd := h.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => X) Y).symm.toContinuousLinearEquiv.contDiff.contDiffAt.comp p hd

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The unrotated cylindrical model in a fixed link chart. -/
def simonModelChart (A : LinkAtlas l Γ) (i : Fin A.count) (θ : Γ → Vec d)
    (p : ℝ × Vec l × Vec n) : Vec d × Vec n :=
  (p.1 • θ (A.param i p.2.1), p.2.2)

/-- A compact parameter ball controls every finite order of the deformed cylindrical
parametrization, the reference parametrization, and the chart coordinates themselves. -/
theorem AnnularChartCover.exists_simonModelChart_jet_bound
    (C : AnnularChartCover A) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ U ∧ ∀ m : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ b ∈ closedBall 0 r, ∀ i : Fin C.count, ∀ p ∈ unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3,
        ContDiffAt ℝ ∞ (simonModelChart A (C.index i) (linkDirection (v b))) p ∧
        ContDiffAt ℝ ∞ (simonModelChart A (C.index i) Subtype.val) p ∧
        ∀ j ≤ m,
          ‖iteratedFDeriv ℝ j (simonModelChart A (C.index i) (linkDirection (v b))) p‖ ≤ M ∧
          ‖iteratedFDeriv ℝ j (simonModelChart A (C.index i) Subtype.val) p‖ ≤ M ∧
          ‖iteratedFDeriv ℝ j id p‖ ≤ M := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let X := ℝ × Vec l × Vec n
  let _ : FiniteDimensional ℝ B := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds h0)
  refine ⟨r, hr, hrU, ?_⟩
  intro m
  let K (i : Fin C.count) := closedBall (0 : B) r ×ˢ unitAnnulusClosedChartCore (n := n) C i (1/3) 3 3
  have hK (i : Fin C.count) : IsCompact (K i) :=
    (isCompact_closedBall _ _).prod (isCompact_unitAnnulusClosedChartCore ..)
  let f (i : Fin C.count) (z : B × X) := simonModelChart A (C.index i) (linkDirection (v z.1)) z.2
  let g (i : Fin C.count) := simonModelChart (n := n) A (C.index i) Subtype.val
  have hs (i : Fin C.count) (z : B × X) (hz : z ∈ K i) :
      ContDiffAt ℝ ∞ (f i) z ∧ ContDiffAt ℝ ∞ (g i) z.2 := by
    have hp := (unitAnnulusClosedChartCore_pos_source C i (by norm_num : (0:ℝ) < 1/3) hz.2).2
    have ht := (hΘ (C.index i)).contDiffAt ((hU.prod (A.param (C.index i)).open_source).mem_nhds
      (show (z.1, z.2.2.1) ∈ U ×ˢ (A.param (C.index i)).source from ⟨hrU hz.1, hp⟩))
    have hbase := (contDiffOn_infty.mpr (A.smooth_param (C.index i))).contDiffAt
      ((A.param (C.index i)).open_source.mem_nhds hp)
    have hq : ContDiff ℝ ∞ (fun x : X => x.2.1) := contDiff_fst.comp contDiff_snd
    have ha : ContDiff ℝ ∞ (fun x : X => x.2.2) := contDiff_snd.comp contDiff_snd
    constructor
    · exact ((contDiff_fst.comp contDiff_snd).contDiffAt.smul
        (ht.comp z (contDiff_fst.prodMk (hq.comp contDiff_snd)).contDiffAt)).prodMk
          (ha.comp contDiff_snd).contDiffAt
    · exact (contDiffAt_fst.smul (hbase.comp z.2 hq.contDiffAt)).prodMk ha.contDiffAt
  have hJ (i : Fin C.count) (j : Fin (m+1)) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ K i,
        ‖iteratedFDeriv ℝ j.val (fun x => f i (z.1, x)) z.2‖ ≤ M ∧
        ‖iteratedFDeriv ℝ j.val (g i) z.2‖ ≤ M ∧ ‖iteratedFDeriv ℝ j.val id z.2‖ ≤ M := by
    obtain ⟨M₁, h₁⟩ := (hK i).exists_bound_of_continuousOn
      (fun z hz => (contDiffAt_spatialJet (f i) z (hs i z hz).1 j).continuousAt.continuousWithinAt)
    obtain ⟨M₂, h₂⟩ := (hK i).exists_bound_of_continuousOn
      (f := fun z : B × X => iteratedFDeriv ℝ j.val (g i) z.2)
      (fun z hz => (((hs i z hz).2.continuousAt_iteratedFDeriv (by simp)).comp
        continuousAt_snd).continuousWithinAt)
    obtain ⟨M₃, h₃⟩ := (hK i).exists_bound_of_continuousOn
      (f := fun z : B × X => iteratedFDeriv ℝ j.val id z.2)
      (fun _ _ => ((contDiffAt_id (𝕜 := ℝ) (n := ∞)).continuousAt_iteratedFDeriv
        (by simp) |>.comp continuousAt_snd).continuousWithinAt)
    refine ⟨max 0 (max M₁ (max M₂ M₃)), le_max_left _ _, fun z hz => ?_⟩
    exact ⟨(h₁ z hz).trans (by simp), (h₂ z hz).trans (by simp), (h₃ z hz).trans (by simp)⟩
  choose M hM hB using hJ
  refine ⟨∑ i, ∑ j, M i j, Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hM i j)), ?_⟩
  intro b hb i p hp
  obtain ⟨hf, hg⟩ := hs i (b, p) ⟨hb, hp⟩
  refine ⟨hf.comp p (contDiffAt_const.prodMk contDiffAt_id), hg, ?_⟩
  intro j hj
  let t : Fin (m+1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hle : M i t ≤ ∑ i, ∑ j, M i j :=
    (Finset.single_le_sum (fun j _ => hM i j) (Finset.mem_univ t)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hM i j)) (Finset.mem_univ i))
  obtain ⟨h₁, h₂, h₃⟩ := hB i t (b,p) ⟨hb,hp⟩
  exact ⟨h₁.trans hle, h₂.trans hle, h₃.trans hle⟩

end
end Schauder.Analyticity
