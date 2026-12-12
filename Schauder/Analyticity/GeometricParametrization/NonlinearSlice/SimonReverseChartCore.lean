import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessChartCores

/-! # Compact chart cores for the inverse of the normalized Simon slice -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- Omit the angular chart coordinate from the base of the gauged equation. -/
noncomputable def unitAnnulusChartBaseProjL (l n : ℕ) : (ℝ × Vec l × Vec n) →L[ℝ] Point n :=
  (fst ℝ ℝ (Vec l × Vec n)).prod ((snd ℝ (Vec l) (Vec n)).comp (snd ℝ ℝ (Vec l × Vec n)))

@[simp]
theorem unitAnnulusChartBaseProjL_apply (p : ℝ × Vec l × Vec n) :
    unitAnnulusChartBaseProjL l n p = (p.1, p.2.2) := rfl

theorem norm_unitAnnulusChartBaseProjL_le_one : ‖unitAnnulusChartBaseProjL l n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [unitAnnulusChartBaseProjL_apply, one_mul, Prod.norm_def, max_le_iff]
  exact ⟨norm_fst_le p, (norm_snd_le p.2).trans (norm_snd_le p)⟩

/-- The unit target ball of radius `1/16` is covered by compact chart cores.
Each core stays inside the larger horizontal witness domain and projects
into the unit gauge ball of radius `1/8`. -/
theorem AnnularChartCover.exists_reverse_horizontal_cover {A : LinkAtlas l Γ}
    (C : AnnularChartCover A) (n : ℕ) :
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count),
      (∀ j, D.index j = C.index (parent j)) ∧
      (∀ j, IsCompact (unitAnnulusClosedChartCore (n := n) D j (15/16) (17/16) (1/16)) ∧
        unitAnnulusClosedChartCore (n := n) D j (15/16) (17/16) (1/16) ⊆
          witnessHorizontalDomain C (parent j)) ∧
      (∀ j, MapsTo (unitAnnulusChartBaseProjL l n)
        (unitAnnulusClosedChartCore D j (15/16) (17/16) (1/16)) (ball (1,0) (1/8))) ∧
      ∀ z : ℝ × Γ × Vec n, (z.1,z.2.2) ∈ ball ((1,0) : Point n) (1/16) →
        ∃ (j : Fin D.count) (p : Vec l),
          (z.1,p,z.2.2) ∈ unitAnnulusClosedChartCore D j (15/16) (17/16) (1/16) ∧
          A.param (D.index j) p = z.2.1 := by
  obtain ⟨D, parent, hidx, hwide⟩ := C.exists_inner_horizontal_cover n
  refine ⟨D, parent, hidx, ?_, ?_, ?_⟩
  · intro j
    refine ⟨isCompact_unitAnnulusClosedChartCore D j _ _ _, fun p hp => hwide j ?_⟩
    exact ⟨⟨(by norm_num : (1/2 : ℝ) ≤ 15/16).trans hp.1.1,
      hp.1.2.trans (by norm_num)⟩, hp.2.1, closedBall_subset_closedBall (by norm_num) hp.2.2⟩
  · intro j p hp
    have hr := hp.1
    have hy := mem_closedBall_zero_iff.mp hp.2.2
    rw [unitAnnulusChartBaseProjL_apply, mem_ball, Prod.dist_eq, max_lt_iff,
      Real.dist_eq, dist_zero_right, abs_sub_lt_iff]
    exact ⟨⟨by linarith only [hr.2], by linarith only [hr.1]⟩, hy.trans_lt (by norm_num)⟩
  · intro z hz
    rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_zero_right, abs_sub_lt_iff] at hz
    obtain ⟨j, p, hp, hθ⟩ := D.covers z.2.1
    exact ⟨j, p, ⟨⟨by linarith only [hz.1.2], by linarith only [hz.1.1]⟩,
      ball_subset_closedBall hp, mem_closedBall_zero_iff.mpr hz.2.le⟩, hθ⟩

set_option synthInstance.maxHeartbeats 75000 in
/-- Lifting a normalized gauge to a chart adds an unused angular coordinate,
with no increase in the norm of its differential. -/
theorem norm_fderiv_unitAnnulusGaugeLift_le
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] {g : Point n → B}
    {x : ℝ × Vec l × Vec n} (hg : DifferentiableAt ℝ g (x.1,x.2.2)) :
    ‖fderiv ℝ (fun p : ℝ × Vec l × Vec n => g (p.1,p.2.2)) x‖ ≤
      ‖fderiv ℝ g (x.1,x.2.2)‖ := by
  let J := unitAnnulusChartBaseProjL l n
  have hd : HasFDerivAt (fun p : ℝ × Vec l × Vec n => g (p.1,p.2.2))
      ((fderiv ℝ g (x.1,x.2.2)).comp J) x := hg.hasFDerivAt.comp x J.hasFDerivAt
  let _ : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  have hdf : fderiv ℝ (fun p : ℝ × Vec l × Vec n => g (p.1,p.2.2)) x =
      (fderiv ℝ g (x.1,x.2.2)).comp J := hd.fderiv
  rw [hdf]
  exact (opNorm_comp_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) norm_unitAnnulusChartBaseProjL_le_one)

end Schauder.Analyticity
