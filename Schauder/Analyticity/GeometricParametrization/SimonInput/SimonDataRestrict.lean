import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonData
import Mathlib.Analysis.Calculus.MeanValue

/-! # Restriction of the Simon data to a smaller spine ball -/

namespace Schauder.Analyticity

open Set Metric

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Restrict the witness without changing its surface, graph, or tangent labels.
The slope bound keeps the restricted stratum graph inside the smaller box. -/
theorem SimonData.restrict_radius {chart : NormalizedLinkChart A k}
    {M : VarifoldMeasure (d + n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ} (h : SimonData chart M Φ b σ τ C ε bounds)
    {τ' : ℝ} (hτ' : 0 < τ') (hτ : τ' ≤ τ) (hSlope : C * ε ≤ 1) :
    SimonData chart M Φ b σ τ' C ε bounds := by
  have hDoubled : 2 * τ' ≤ 2 * τ := by linarith only [hτ]
  have hBall : ball (0 : Vec n) (2 * τ') ⊆ ball 0 (2 * τ) := ball_subset_ball hDoubled
  have hSmallBall : ball (0 : Vec n) τ' ⊆ ball 0 τ := ball_subset_ball hτ
  have hZero : (0 : Vec n) ∈ ball 0 (2 * τ) :=
    hBall (mem_ball_self (by positivity))
  have hGraph (y : Vec n) (hy : y ∈ ball 0 (2 * τ')) : ‖Φ y‖ ≤ ‖y‖ := by
    have hLipschitz := (convex_ball (0 : Vec n) (2 * τ)).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (h.graph_c1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num))
      h.tilt_bound hZero (hBall hy)
    rw [h.graph_zero, sub_zero, sub_zero] at hLipschitz
    exact hLipschitz.trans (mul_le_of_le_one_left (norm_nonneg y) hSlope)
  refine {
    density_graph := ?_
    graph_c1 := h.graph_c1.mono hBall
    graph_zero := h.graph_zero
    tilt_zero := h.tilt_zero
    link_zero := h.link_zero
    graph_bound := fun y hy => h.graph_bound y (hBall hy)
    tilt_bound := fun y hy => h.tilt_bound y (hBall hy)
    parameters_holder := fun y hy z hz => h.parameters_holder y (hBall hy) z (hBall hz)
    tangent_unique := fun y hy => h.tangent_unique y (hBall hy)
    excess_decay := fun y hy ρ hρ hρτ => h.excess_decay y (hSmallBall hy) ρ hρ (hρτ.trans_le hτ)
    annular := ?_ }
  · have hBox : box d n (2 * τ') ⊆ box d n (2 * τ) :=
      prod_mono (ball_subset_ball hDoubled) hBall
    apply Subset.antisymm
    · rintro p ⟨hp, hpBox⟩
      have hLarge : p ∈ stratumGraph Φ (2 * τ) := h.density_graph ▸ ⟨hp, hBox hpBox⟩
      obtain ⟨y, _, rfl⟩ := hLarge
      exact ⟨y, hpBox.2, rfl⟩
    · rintro p ⟨y, hy, rfl⟩
      have hLarge : (Φ y, y) ∈ stratumGraph Φ (2 * τ) := ⟨y, hBall hy, rfl⟩
      have hMembership := h.density_graph.symm ▸ hLarge
      have hTransverse : Φ y ∈ ball 0 (2 * τ') :=
        mem_ball_zero_iff.mpr ((hGraph y hy).trans_lt (mem_ball_zero_iff.mp hy))
      exact ⟨hMembership.1, ⟨hTransverse, hy⟩⟩
  · intro y hy ρ hρ hρτ
    exact h.annular y (hSmallBall hy) ρ hρ (hρτ.trans_le (by linarith only [hτ]))

end Schauder.Analyticity
