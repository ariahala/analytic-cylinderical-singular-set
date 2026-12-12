import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnulusCore

/-! # Fixed open chart domains for a horizontal annulus

Simon's estimates control closed angular balls. An inner finite cover keeps
the open domains for the horizontal intersection solve independent of the witness.
-/

namespace Schauder.Analyticity

open Set Metric
noncomputable section
variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Fixed horizontal domain in a chart of the comparison cover. -/
def witnessHorizontalDomain (C : AnnularChartCover A) (j : Fin C.count) :
    Set (ℝ × Vec l × Vec n) :=
  Ioo (1/3) 3 ×ˢ (ball (C.center j) (C.radius j) ×ˢ ball 0 2)

theorem isOpen_witnessHorizontalDomain (C : AnnularChartCover A) (j : Fin C.count) :
    IsOpen (witnessHorizontalDomain (n := n) C j) :=
  isOpen_Ioo.prod (isOpen_ball.prod isOpen_ball)

/-- Shrink angular balls while retaining a finite cover. Each resulting closed
core lies in an original open chart domain with room in all three variables. -/
theorem AnnularChartCover.exists_inner_horizontal_cover (C : AnnularChartCover A) (n : ℕ) :
    ∃ (D : AnnularChartCover A) (parent : Fin D.count → Fin C.count),
      (∀ j, D.index j = C.index (parent j)) ∧
      ∀ j, unitAnnulusClosedChartCore (n := n) D j (1/2) 2 1 ⊆
        witnessHorizontalDomain C (parent j) := by
  classical
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  choose i p hp he using C.covers
  let r (θ : Γ) := (dist (p θ) (C.center (i θ)) + C.radius (i θ)) / 2
  have ha (θ : Γ) : dist (p θ) (C.center (i θ)) < r θ := by
    have h := mem_ball.mp (hp θ)
    dsimp [r]
    linarith
  have hb (θ : Γ) : r θ < C.radius (i θ) := by
    have h := mem_ball.mp (hp θ)
    dsimp [r]
    linarith
  have hr (θ : Γ) : 0 < r θ := lt_of_le_of_lt dist_nonneg (ha θ)
  let V (θ : Γ) := A.param (C.index (i θ)) '' ball (C.center (i θ)) (r θ)
  have hg (θ : Γ) : closedBall (C.center (i θ)) (2 * r θ) ⊆ (A.param (C.index (i θ))).source :=
    (closedBall_subset_closedBall (by linarith only [hb θ])).trans (C.good (i θ)).2
  have ho (θ : Γ) : IsOpen (V θ) :=
    (A.param _).isOpen_image_of_subset_source isOpen_ball
      (ball_subset_closedBall.trans ((closedBall_subset_closedBall (by linarith only [hr θ])).trans (hg θ)))
  have hc : (univ : Set Γ) ⊆ ⋃ θ, V θ :=
    fun θ _ => mem_iUnion.mpr ⟨θ, p θ, mem_ball.mpr (ha θ), he θ⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover V ho hc
  let e := Fintype.equivFin {θ : Γ // θ ∈ s}
  let D : AnnularChartCover A := {
    count := Fintype.card {θ : Γ // θ ∈ s}
    index := fun j => C.index (i (e.symm j))
    center := fun j => C.center (i (e.symm j))
    radius := fun j => r (e.symm j)
    good := fun j => ⟨hr _, hg _⟩
    covers := by
      intro θ
      obtain ⟨z, hz⟩ := mem_iUnion.mp (hs (mem_univ θ))
      obtain ⟨hzs, hθ⟩ := mem_iUnion.mp hz
      exact ⟨e ⟨z, hzs⟩, by simpa only [e.symm_apply_apply] using hθ⟩ }
  refine ⟨D, fun j => i (e.symm j), fun _ => rfl, ?_⟩
  intro j x hx
  change x.1 ∈ Icc _ _ ∧ x.2.1 ∈ closedBall _ (r (e.symm j)) ∧ x.2.2 ∈ closedBall _ _ at hx
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hx.1.1, lt_of_le_of_lt hx.1.2 (by norm_num)⟩,
    closedBall_subset_ball (hb (e.symm j)) hx.2.1, closedBall_subset_ball (by norm_num) hx.2.2⟩

end
end Schauder.Analyticity
