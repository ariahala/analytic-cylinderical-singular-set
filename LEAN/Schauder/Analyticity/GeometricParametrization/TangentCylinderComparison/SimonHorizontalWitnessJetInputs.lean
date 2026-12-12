import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalForwardJets
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalInverseJets
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessRescaledGraph
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessRotation

/-! # Uniform chart estimates for a rescaled Simon comparison witness -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- On a single label ball, all rescaled comparisons admit uniform bounds for the
deformed cylindrical model and for the axial inverse. The aligned height retains
the excess factor at every differentiation order. -/
theorem exists_simonHorizontalWitnessJetInputs
    (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (v z.1) i z.2).val) (U ×ˢ (A.param i).source))
    (bound : ℕ → ℝ → ℝ) :
    let C := annularChartCover A
    ∃ r : ℝ, 0 < r ∧ ∀ N : ℕ, ∃ D M : ℝ, 0 ≤ D ∧ 0 ≤ M ∧
      ∀ b ∈ closedBall 0 r, ∀ L : Vec n →L[ℝ] Vec d, ‖spineRotationCLM L - 1‖ ≤ 1 →
      ∀ {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ} {W : Set (ℝ × Γ × Vec n)}
        (w : ℝ × Γ × Vec n → Vec d) {ε σ : ℝ},
      RescaledSimonAnnulus A (linkDirection (v b)) S Reg ρ E W w →
      0 ≤ ε * ρ ^ σ → ε * ρ ^ σ ≤ 1 → RescaledSimonHeightBounds A w bound ε ρ σ →
      let err := witnessRotatedGraphError (spineRotationCLM L) (linkDirection (v b)) w
      let G := fun x ↦ (err x).2
      WitnessAxialSmall C G → ∀ i : Fin C.count,
      let T := Ioo (1/3 : ℝ) 3 ×ˢ (ball (C.center i) (C.radius i) ×ˢ ball (0 : Vec n) 3)
      let P := witnessHorizontalDomain (n := n) C i
      let u := unitAnnulusHorizontalChartField A (C.index i) w
      let model := simonModelChart (n := n) A (C.index i) (linkDirection (v b))
      let Z := witnessAxialChart A (C.index i) (witnessAxialInverse G)
      let V := fun x : ℝ × Vec l × Vec n ↦ (x.1, x.2.1, Z x)
      (∀ p ∈ T, ContDiffAt ℝ ∞ u p) ∧
      (∀ p ∈ T, ∀ j ≤ N + 1, ‖iteratedFDeriv ℝ j u p‖ ≤ |bound (N+2) (1/2)| * (ε * ρ ^ σ)) ∧
      (∀ p ∈ P, ContDiffAt ℝ ∞ model p) ∧
      (∀ p ∈ P, ∀ j ≤ N + 1, ‖iteratedFDeriv ℝ j model p‖ ≤ M) ∧
      (∀ p ∈ P, ∀ j, 1 ≤ j → j ≤ N + 1 → ‖iteratedFDeriv ℝ j V p‖ ≤ D) := by
  let C := annularChartCover A
  obtain ⟨r₁, hr₁, _, hforward⟩ := C.exists_simonForwardChart_jet_bound n hsphere hU h0 v hΘ
  obtain ⟨r₂, hr₂, _, hmodel⟩ := C.exists_simonModelChart_jet_bound n hsphere hU h0 v hΘ
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  intro N
  let H := |bound (N+2) (1/2)|
  obtain ⟨J, _, hJ⟩ := hforward (N + 1) H (abs_nonneg _)
  obtain ⟨M, hM, hMb⟩ := hmodel (N + 1)
  obtain ⟨D, hD, hDb⟩ := exists_witnessAxialInverse_substitution_jetBound
    (A := A) (n := n) (N + 1) (fun _ ↦ J)
  refine ⟨D, M, hD, hM, ?_⟩
  intro b hb L hL S Reg ρ E W w ε σ hw hscale₀ hscale₁ hjets err G hax i T P u model Z V
  have hb₁ := closedBall_subset_closedBall (min_le_left r₁ r₂) hb
  have hb₂ := closedBall_subset_closedBall (min_le_right r₁ r₂) hb
  have hcore (p : ℝ × Vec l × Vec n) (hp : p ∈ T) :
      p ∈ unitAnnulusClosedChartCore C i (1/3) 3 3 :=
    ⟨⟨hp.1.1.le, hp.1.2.le⟩, ball_subset_closedBall hp.2.1, ball_subset_closedBall hp.2.2⟩
  have hPT : P ⊆ T := fun _ hp ↦ ⟨hp.1, hp.2.1, ball_subset_ball (by norm_num : (2:ℝ) ≤ 3) hp.2.2⟩
  have hus (p : ℝ × Vec l × Vec n) (hp : p ∈ T) : ContDiffAt ℝ ∞ u p := by
    have hsrc := (unitAnnulusClosedChartCore_pos_source C i (by norm_num : (0:ℝ) < 1/3) (hcore p hp)).2
    have hz : ‖p.2.2‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hp.2.2
    exact hw.chart_contDiffAt (C.index i) hsrc (hw.mem_of_unit_bounds hp.1.1 hp.1.2 hz.le)
  have hu (p : ℝ × Vec l × Vec n) (hp : p ∈ T) (j : ℕ) (hj : j ≤ N + 1) :
      ‖iteratedFDeriv ℝ j u p‖ ≤ H * (ε * ρ ^ σ) := by
    have hz : ‖p.2.2‖ < 3 := by simpa only [mem_ball, dist_zero_right] using hp.2.2
    have hbnd := (hjets (N + 2) (by omega) (1/2) (by norm_num) (by norm_num) i).1 j
      (by omega) p ⟨by linarith only [hp.1.1], by linarith only [hp.1.2],
        ball_subset_closedBall hp.2.1, by linarith only [hz]⟩
    exact hbnd.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hscale₀)
  have hm (p : ℝ × Vec l × Vec n) (hp : p ∈ P) := hMb b hb₂ i p (hcore p (hPT hp))
  refine ⟨hus, hu, fun p hp ↦ (hm p hp).1, fun p hp j hj ↦ ((hm p hp).2.2 j hj).1, ?_⟩
  intro p hp
  have hy : ‖p.2.2‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hp.2.2
  apply hDb hax i p hp.1 (ball_subset_closedBall hp.2.1) hy
  intro j _ hj
  have hz := (witnessAxialInverse_spec hax hp.1 (A.param (C.index i) p.2.1) hy).1
  have hpre : V p ∈ T := by
    refine ⟨hp.1, hp.2.1, ?_⟩
    change witnessAxialInverse G (p.1, A.param (C.index i) p.2.1, p.2.2) ∈ ball 0 3
    simpa only [mem_ball, dist_zero_right] using hz
  have hsmall : H * (ε * ρ ^ σ) ≤ H := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale₁ (show 0 ≤ H from abs_nonneg _)
  exact ((hJ b hb₁ (spineRotationCLM L) hL w i (V p) (hcore _ hpre) (hus _ hpre)
    (fun s hs ↦ (hu _ hpre s hs).trans hsmall)).2.2 j hj).2

end

end Schauder.Analyticity
