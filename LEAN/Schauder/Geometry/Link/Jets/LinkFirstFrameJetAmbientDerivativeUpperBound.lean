import Schauder.Geometry.Link.Jets.LinkFrameJetUpperBound
import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound

namespace Schauder

open scoped BigOperators InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.exists_norm_linkFrameJet_one_le_fderiv_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKsrc : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ∀ a : Fin 1 → Fin d,
        ‖linkFrameJet (A.param i) u.val 1 a p‖ ≤
          C * ‖fderiv ℝ (fun q : Vec l =>
            linkChartJet (A.param i) u.val 0 q Fin.elim0) p‖ := by
  classical
  let x := A.param i
  let g (p : Vec l) := linkChartMetric x p
  have hcoeff (b : Fin l) (a : Fin d) :
      ContinuousOn (fun p => projectedChartCoeff x p b a) K := by
    intro p hp
    have hD : ContDiffAt ℝ 0 (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
      ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds (hKsrc hp))).fderiv_right
        (by norm_num)
    have hvec (c : Fin l) : ContinuousAt (linkChartVector x c) p :=
      (hD.clm_apply contDiffAt_const).continuousAt
    have hg : ContinuousAt g p :=
      continuousAt_pi.mpr fun c => continuousAt_pi.mpr fun e => (hvec c).inner (hvec e)
    have hdet : (g p).det ≠ 0 := ne_of_gt (A.posDef_chartMetric (hKsrc hp)).det_pos
    have hrecip : ContinuousAt Ring.inverse (g p).det := by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ hdet
    have hinv : ContinuousAt (fun q => (g q)⁻¹) p :=
      (continuousAt_matrix_inv (g p) hrecip).comp hg
    have hinvEntry (c : Fin l) : ContinuousAt (fun q => (g q)⁻¹ b c) p :=
      continuousAt_pi.mp (continuousAt_pi.mp hinv b) c
    apply ContinuousAt.continuousWithinAt
    unfold projectedChartCoeff
    exact tendsto_finsetSum Finset.univ (fun c _ =>
      (hinvEntry c).mul ((hvec c).inner continuousAt_const))
  let B (p : Vec l) := ∑ a : Fin d, ∑ I : Fin 1 → Fin l,
    |projectedChartCoeff x p (I 0) a|
  have hB : ContinuousOn B K := by
    unfold B
    apply continuousOn_finsetSum Finset.univ
    intro a _
    apply continuousOn_finsetSum Finset.univ
    intro I _
    exact (hcoeff (I 0) a).abs
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn hB).bddAbove
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro u p hp a
  let D := fderiv ℝ (fun q : Vec l => linkChartJet x u.val 0 q Fin.elim0) p
  have hjet (I : Fin 1 → Fin l) : ‖linkChartJet x u.val 1 p I‖ ≤ ‖D‖ := by
    have heq : linkChartJet x u.val 1 p I =
        (sphericalNormalFiber Γ (x p)).starProjection (D (EuclideanSpace.single (I 0) 1)) := by
      simp only [D, linkChartJet, chartPartial, Finset.univ_eq_empty, Finset.sum_empty,
        sub_zero, Submodule.coe_orthogonalProjectionOnto_apply]
    rw [heq]
    calc
      _ ≤ ‖D (EuclideanSpace.single (I 0) 1)‖ :=
        (sphericalNormalFiber Γ (x p)).norm_starProjection_apply_le _
      _ ≤ ‖D‖ * ‖EuclideanSpace.single (I 0) (1 : ℝ)‖ := D.le_opNorm _
      _ = ‖D‖ := by simp only [EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]
  change ‖linkFrameJet x u.val 1 a p‖ ≤ max 0 C * ‖D‖
  simp only [linkFrameJet, Fin.prod_univ_one]
  calc
    _ ≤ ∑ I : Fin 1 → Fin l, ‖projectedChartCoeff x p (I 0) (a 0) •
          linkChartJet x u.val 1 p I‖ := norm_sum_le _ _
    _ ≤ ∑ I : Fin 1 → Fin l, |projectedChartCoeff x p (I 0) (a 0)| * ‖D‖ := by
      apply Finset.sum_le_sum
      intro I _
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hjet I) (abs_nonneg _)
    _ ≤ max 0 C * ‖D‖ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact (Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun I _ => abs_nonneg _)
        (Finset.mem_univ (a 0))).trans
          ((hC (Set.mem_image_of_mem B hp)).trans (le_max_right _ _))

end

end Schauder
