import Schauder.Estimates.Exceptional.ExceptionalAnnularEstimate
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Multilinear

/-! Operator-norm Hölder estimates for the annular first and second jets. -/

namespace Schauder

open Metric Set
open scoped ContDiff NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem holderBoundOn_clm_of_apply_basis {ι F : Type*} [Fintype ι]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (e : OrthonormalBasis ι ℝ V)
    {s : Set V} {α K : ℝ≥0} {f : V → V →L[ℝ] F}
    (h : ∀ i, HolderBoundOn α s (fun x => f x (e i)) K) :
    HolderBoundOn α s f ((Fintype.card ι : ℝ≥0) * K) := by
  have hnorm (T : V →L[ℝ] F) (B : ℝ) (hT : ∀ i, ‖T (e i)‖ ≤ B) :
      ‖T‖ ≤ (Fintype.card ι : ℝ) * B := by
    refine (T.opNorm_le_sum_norm_apply_orthonormalBasis e).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum (s := Finset.univ) (fun i _ => hT i)
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · push_cast
    exact hnorm (f x) K (fun i => (h i).norm_le x hx)
  · rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
    refine hnorm (f x - f y) _ fun i => ?_
    simpa only [ContinuousLinearMap.sub_apply, ← dist_eq_norm] using (h i).holder.dist_le hx hy

/-- The coordinate estimates control both Fréchet derivatives in operator norm.
This form gives the locally uniform jet bounds used by the blow-up argument. -/
theorem exists_exceptional_annular_fderiv_estimate {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) (k : ℕ) (c : ℝ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) :
    ∃ C : ℝ≥0, ∀ (p : V) {q f : V → ℝ} {M G : ℝ≥0},
      let ρ := superlinearRadius (e i₀) p
      let T := fun x : V => p + ρ • x
      0 < ρ →
      ContDiffOn ℝ 2 q (ball p (ρ / 8)) →
      (∀ x ∈ ball p (ρ / 8), ‖q x‖ ≤ M) →
      HolderBoundOn α (ball (0 : V) (1 / 8)) (f ∘ T) G →
      (∀ x ∈ ball p (ρ / 8), superlinearRadialOperator (k : ℝ) (e i₀) q x + c * q x = f x) →
      let u := q ∘ T
      let S := ball (0 : V) (1 / 16)
      HolderBoundOn α S u (C * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ u) (C * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ (fderiv ℝ u)) (C * (M + G)) := by
  obtain ⟨C, hC⟩ := exists_exceptional_annular_estimate φ k c hα₀ hα₁ e i₀
  let d : ℝ≥0 := Fintype.card ι
  refine ⟨(1 + d + d ^ 2) * C, ?_⟩
  intro p q f M G ρ T hρ hq hM hG heq u S
  have hT : MapsTo T S (ball p (ρ / 8)) :=
    (mapsTo_exceptional_rescale_ball p hρ (1 / 16)).mono_right
      (ball_subset_ball (by linarith only [hρ]))
  have hU : ContDiffOn ℝ 2 u S :=
    hq.comp (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffOn hT
  obtain ⟨h₀, h₁, h₂⟩ := hC p hρ hq hM hG heq
  have hDD (i j : ι) : HolderBoundOn α S (fun x => fderiv ℝ (fderiv ℝ u) x (e i) (e j))
      (C * (M + G)) := by
    refine (h₂ i j).congr fun x hx => ?_
    have h₁ := (hU.contDiffAt (isOpen_ball.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
    have h := (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp x
      (h₁.differentiableAt (by norm_num)).hasFDerivAt
    exact congrArg (fun L : V →L[ℝ] ℝ => L (e i)) h.fderiv
  have hD := holderBoundOn_clm_of_apply_basis e h₁
  have hH := holderBoundOn_clm_of_apply_basis e (fun i =>
    holderBoundOn_clm_of_apply_basis e (hDD i))
  have hCeq : (1 + d + d ^ 2) * C * (M + G) = (1 + d + d ^ 2) * (C * (M + G)) :=
    mul_assoc _ _ _
  rw [hCeq]
  have hd₀ : 1 ≤ 1 + d + d ^ 2 := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hd₁ : d ≤ 1 + d + d ^ 2 := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hd₂ : d ^ 2 ≤ 1 + d + d ^ 2 := le_add_left le_rfl
  refine ⟨h₀.mono ?_, hD.mono ?_, hH.mono ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hd₀ (zero_le : 0 ≤ C * (M + G))
  · exact mul_le_mul_of_nonneg_right hd₁ zero_le
  · rw [← mul_assoc, ← pow_two]
    exact mul_le_mul_of_nonneg_right hd₂ zero_le

end

end Schauder
