import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalModelJets
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessGraphBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalParametrization
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Uniform derivatives of the rotated annular error and the axial coordinate change -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section
variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The aligned height bounds propagate through rotation and the forward axial coordinate
change. The label radius is fixed before both the differentiation order and the height bound. -/
theorem AnnularChartCover.exists_simonForwardChart_jet_bound
    (C : AnnularChartCover A) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source)) :
    ∃ r : ℝ, 0 < r ∧ closedBall 0 r ⊆ U ∧ ∀ (m : ℕ) (H : ℝ), 0 ≤ H → ∃ B : ℝ, 0 ≤ B ∧
      ∀ b ∈ closedBall 0 r, ∀ (R : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n)), ‖R - 1‖ ≤ 1 →
      ∀ (w : ℝ × Γ × Vec n → Vec d) (i : Fin C.count) (p : ℝ × Vec l × Vec n),
        p ∈ unitAnnulusClosedChartCore C i (1/3) 3 3 →
        let u := unitAnnulusHorizontalChartField A (C.index i) w
        ContDiffAt ℝ ∞ u p → (∀ j ≤ m, ‖iteratedFDeriv ℝ j u p‖ ≤ H) →
        let e := witnessErrorChart A (C.index i) (witnessRotatedGraphError R (linkDirection (v b)) w)
        let F := fun x : ℝ × Vec l × Vec n => (x.1, x.2.1, x.2.2 + (e x).2)
        ContDiffAt ℝ ∞ e p ∧ ContDiffAt ℝ ∞ F p ∧
          ∀ j ≤ m, ‖iteratedFDeriv ℝ j e p‖ ≤ B ∧ ‖iteratedFDeriv ℝ j F p‖ ≤ B := by
  obtain ⟨r, hr, hU', hK⟩ := C.exists_simonModelChart_jet_bound n hsphere hU h0 v hΘ
  refine ⟨r, hr, hU', ?_⟩
  intro m H hH
  obtain ⟨M, hM, hModel⟩ := hK m
  let X := ℝ × Vec l × Vec n
  let P := Vec d × Vec n
  let V : Vec d →L[ℝ] P := ContinuousLinearMap.inl ℝ _ _
  let T : P →L[ℝ] X := (ContinuousLinearMap.inr ℝ ℝ (Vec l × Vec n)).comp
    ((ContinuousLinearMap.inr ℝ (Vec l) (Vec n)).comp (ContinuousLinearMap.snd ℝ (Vec d) (Vec n)))
  let B := 2 * (M + ‖V‖ * H) + M
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  refine ⟨max B (M + ‖T‖ * B), hB.trans (le_max_left _ _), ?_⟩
  intro b hb R hR w i p hp u hu huB e F
  let a := simonModelChart (n := n) A (C.index i) (linkDirection (v b))
  let g := simonModelChart (n := n) A (C.index i) Subtype.val
  obtain ⟨ha, hg, hJ⟩ := hModel b hb i p hp
  have hVu : ContDiffAt ℝ ∞ (V ∘ u) p := V.contDiff.contDiffAt.comp p hu
  have hf : ContDiffAt ℝ ∞ (a + V ∘ u) p := ha.add hVu
  have hRf : ContDiffAt ℝ ∞ (R ∘ (a + V ∘ u)) p := R.contDiff.contDiffAt.comp p hf
  have heq : e = R ∘ (a + V ∘ u) - g := by
    funext x
    have he := model_add_witnessRotatedGraphError R (linkDirection (v b)) w
      (x.1, A.param (C.index i) x.2.1, x.2.2)
    apply eq_sub_iff_add_eq.mpr
    rw [add_comm]
    change g x + e x = R ((a x).1 + u x, x.2.2 + 0)
    rw [add_zero]
    exact he
  have he : ContDiffAt ℝ ∞ e p := heq ▸ hRf.sub hg
  have hTe : ContDiffAt ℝ ∞ (T ∘ e) p := T.contDiff.contDiffAt.comp p he
  have hFeq : F = id + T ∘ e := by
    funext x
    change (x.1, x.2.1, x.2.2 + (e x).2) = (x.1 + 0, x.2.1 + 0, x.2.2 + (e x).2)
    simp only [add_zero]
  have hF : ContDiffAt ℝ ∞ F p := hFeq ▸ contDiffAt_id.add hTe
  have hR₂ : ‖R‖ ≤ 2 := by
    have h₁ : ‖(1 : P →L[ℝ] P)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc
      ‖R‖ = ‖(R - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R - 1‖ + ‖(1 : P →L[ℝ] P)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith only [hR, h₁]
  refine ⟨he, hF, ?_⟩
  intro j hj
  have hjTop : (j : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨haB, hgB, hidB⟩ := hJ j hj
  have hu' := (V.norm_iteratedFDeriv_comp_left hu hjTop).trans
    (mul_le_mul_of_nonneg_left (huB j hj) (norm_nonneg V))
  have hfB : ‖iteratedFDeriv ℝ j (a + V ∘ u) p‖ ≤ M + ‖V‖ * H := by
    rw [iteratedFDeriv_add_apply (ha.of_le hjTop) (hVu.of_le hjTop)]
    exact (norm_add_le _ _).trans (add_le_add haB hu')
  have hRfB := (R.norm_iteratedFDeriv_comp_left hf hjTop).trans
    (mul_le_mul hR₂ hfB (norm_nonneg _) (by norm_num))
  have heB : ‖iteratedFDeriv ℝ j e p‖ ≤ B := by
    rw [heq, iteratedFDeriv_sub_apply (hRf.of_le hjTop) (hg.of_le hjTop)]
    exact (norm_sub_le _ _).trans (add_le_add hRfB hgB)
  refine ⟨heB.trans (le_max_left _ _), ?_⟩
  rw [hFeq, iteratedFDeriv_add_apply contDiffAt_id (hTe.of_le hjTop)]
  exact (norm_add_le _ _).trans ((add_le_add hidB ((T.norm_iteratedFDeriv_comp_left he hjTop).trans
    (mul_le_mul_of_nonneg_left heB (norm_nonneg T)))).trans (le_max_right _ _))

end
end Schauder.Analyticity
