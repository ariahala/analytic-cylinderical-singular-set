import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkProjectedSectionDerivRecovery
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open Filter
open scoped BigOperators Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem norm_le_dimension_mul_of_coordinate_bound (D : Vec l →L[ℝ] Vec d) {M : ℝ}
    (hM : 0 ≤ M) (hD : ∀ a : Fin l, ‖D (EuclideanSpace.single a 1)‖ ≤ M) :
    ‖D‖ ≤ (l : ℝ) * M := by
  let e := EuclideanSpace.basisFun (Fin l) ℝ
  refine D.opNorm_le_bound (mul_nonneg (Nat.cast_nonneg _) hM) fun v => ?_
  have hrepr : D v = ∑ a : Fin l, (e.repr v a) • D (e a) := by
    calc
      D v = D (∑ a : Fin l, (e.repr v a) • e a) := by rw [e.sum_repr]
      _ = _ := by simp only [map_sum, map_smul]
  calc
    _ ≤ ∑ a : Fin l, ‖(e.repr v a) • D (e a)‖ := by rw [hrepr]; exact norm_sum_le _ _
    _ ≤ ∑ _a : Fin l, ‖v‖ * M := by
      refine Finset.sum_le_sum fun a _ => ?_
      rw [norm_smul]
      have ha : ‖D (e a)‖ ≤ M := by simpa only [e, EuclideanSpace.basisFun_apply] using hD a
      exact mul_le_mul ((PiLp.norm_apply_le (e.repr v) a).trans_eq (e.repr.norm_map v))
        ha (norm_nonneg _) (norm_nonneg _)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private theorem sum_linkFrameJet_one_eq (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : SmoothNormalSection A) (p : Vec l) :
    (∑ a : Fin 1 → Fin d, ‖linkFrameJet (A.param i) u.val 1 a p‖ ^ 2) =
      ∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2 := by
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ ?_
  intro a
  have ha : a = (fun _ => a 0) := funext fun j => congrArg a (Subsingleton.elim j 0)
  exact congrArg (fun b : Fin 1 → Fin d => ‖linkFrameJet (A.param i) u.val 1 b p‖ ^ 2) ha

theorem LinkAtlas.exists_norm_fderiv_le_value_add_first_frameJet_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l), p ∈ K →
      ‖fderiv ℝ (fun x : Vec l => (u.val (A.param i x)).val) p‖ ≤
        C * (‖u.val (A.param i p)‖ +
          Real.sqrt (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)) := by
  let P (q : Vec l) := (sphericalNormalFiber Γ (A.param i q)).starProjection
  have hPcont (q : Vec l) (hq : q ∈ (A.param i).source) : ContDiffAt ℝ 1 P q :=
    A.contDiffAt_sphericalNormalProjection hsphere hq 1
  have hDP : ContinuousOn (fderiv ℝ P) K := fun q hq =>
    ((hPcont q (hKs hq)).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hNorm : Continuous (fun L : Vec l →L[ℝ] (Vec d →L[ℝ] Vec d) => ‖L‖) :=
    continuous_norm (E := Vec l →L[ℝ] (Vec d →L[ℝ] Vec d))
  have hDPnorm : ContinuousOn (fun q => ‖fderiv ℝ P q‖) K :=
    hNorm.comp_continuousOn hDP
  obtain ⟨M, hM⟩ := (hK.image_of_continuousOn hDPnorm).bddAbove
  obtain ⟨B, hB, hframe⟩ := A.exists_norm_linkChartJet_le_frameNorm_on_compact i 1 K hK hKs
  let C : ℝ := max 0 M + (l : ℝ) * B
  have hC : 0 ≤ C := add_nonneg (le_max_left _ _) (mul_nonneg (Nat.cast_nonneg _) hB)
  refine ⟨C, hC, ?_⟩
  intro u p hp
  let U (q : Vec l) : Vec d := (u.val (A.param i q)).val
  let D := fderiv ℝ U p
  let S : ℝ := Real.sqrt (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
  have hS : 0 ≤ S := Real.sqrt_nonneg _
  have hproj (a : Fin l) : ‖(P p).comp D (EuclideanSpace.single a 1)‖ ≤ B * S := by
    have h := hframe u p hp (fun _ => a)
    rw [linkChartJet_one_eq, sum_linkFrameJet_one_eq] at h
    exact h
  have hnorm (v : Vec l) : ‖P p (D v)‖ ≤ (l : ℝ) * B * S * ‖v‖ := by
    have hnorm := norm_le_dimension_mul_of_coordinate_bound ((P p).comp D) (mul_nonneg hB hS) hproj
    rw [← mul_assoc] at hnorm
    exact (((P p).comp D).le_opNorm v).trans (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  have hU : DifferentiableAt ℝ U p :=
    ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds (hKs hp))).differentiableAt
      (by norm_num)
  have hfixed : (fun q => P q (U q)) =ᶠ[𝓝 p] U :=
    Filter.Eventually.of_forall fun q => (sphericalNormalFiber Γ (A.param i q)).starProjection_eq_self_iff.mpr
      (u.val (A.param i q)).property
  change ‖D‖ ≤ C * (‖U p‖ + S)
  refine D.opNorm_le_bound (mul_nonneg hC (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))) ?_
  intro v
  calc
    ‖D v‖ ≤ ‖P p (D v)‖ + ‖fderiv ℝ P p‖ * ‖U p‖ * ‖v‖ :=
      norm_fderiv_le_projected_add_of_eventually_fixed
        ((hPcont p (hKs hp)).differentiableAt (by norm_num)) hU hfixed v
    _ ≤ (l : ℝ) * B * S * ‖v‖ + max 0 M * ‖U p‖ * ‖v‖ :=
      add_le_add (hnorm v) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hM (Set.mem_image_of_mem _ hp)).trans
          (le_max_right _ _)) (norm_nonneg _)) (norm_nonneg _))
    _ ≤ C * (‖U p‖ + S) * ‖v‖ := by
      rw [← add_mul, mul_add, add_comm (C * ‖U p‖)]
      exact mul_le_mul_of_nonneg_right
        (add_le_add
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (le_max_left 0 M)) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hB))
            (norm_nonneg _))) (norm_nonneg _)

end

end Schauder
