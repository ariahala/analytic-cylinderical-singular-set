import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpHorizontal
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionLocal

/-! # The source-order estimate on a fixed smaller intersection chart -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology NNReal

open private exists_finite_jet_envelope from Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionLocal

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}
  [NormedAddCommGroup B] [NormedSpace ℝ B] [FiniteDimensional ℝ B] [CompleteSpace B]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- Extract a single chart path from two smooth horizontal graphs sufficiently close to the
model in `C¹`. The radii, threshold and comparison constants are fixed before the input
graphs. For target order `m=N-1`, only the `C^{N,γ}` norms of the two inputs and their
difference enter the estimate. The same path works at all finite orders and Hölder exponents. -/
theorem exists_unitAnnulusMovingIntersectionSharpComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (p₀ : Vec l) (hp₀ : p₀ ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) (y₀ : Vec n)
    (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
    {U : Set B} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ContDiffOn ℝ ∞ Θ (U ×ˢ (A.param i).source))
    (hT : ContDiffOn ℝ ∞ T (U ×ˢ (A.param i).source))
    (hΘ₀ : Θ (0, p₀) = (A.param i p₀).val) (hT₀ : T (0, p₀) = 1)
    {V : Set (ℝ × Vec l × Vec n)} (hV : IsOpen V) (hV₀ : (r₀, p₀, y₀) ∈ V)
    (Rmax : ℝ) (hRmax : 0 < Rmax) :
    let E := UnitAnnulusSliceParameters B l d n
    let X := UnitAnnulusSliceUnknowns A i p₀
    let e₀ : E := (0, (0, p₀), r₀, y₀)
    let z₀ : X := (r₀, p₀, 0)
    ∃ (s R ρ ε K : ℝ) (C : ℕ → ℝ≥0 → ℝ), 0 < s ∧ 0 < R ∧ 0 < ρ ∧ 0 < ε ∧ 0 < K ∧
      (∀ m H, 0 ≤ C m H) ∧
      ∀ (u₀ u₁ : ℝ × Vec l × Vec n → Vec d), ContDiffOn ℝ ∞ u₀ V → ContDiffOn ℝ ∞ u₁ V →
      (∀ w ∈ V, ‖u₀ w‖ ≤ ε ∧ ‖fderiv ℝ u₀ w‖ ≤ ε) →
      (∀ w ∈ V, ‖u₁ w‖ ≤ ε ∧ ‖fderiv ℝ u₁ w‖ ≤ ε) →
      ∃ P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K,
        ∀ (m : ℕ) (H : ℝ≥0) (γ η : ℝ), 0 ≤ γ → γ ≤ 1 → 0 ≤ η →
          HorizontalHolderBound V u₀ (m + 1) γ H → HorizontalHolderBound V u₁ (m + 1) γ H →
          HorizontalHolderBound V (u₁ - u₀) (m + 1) γ η →
          HorizontalHolderBound (ball e₀ s) (fun e ↦ P.graph (1, e) - P.graph (0, e)) m γ (C m H * η) := by
  let E := UnitAnnulusSliceParameters B l d n
  let X := UnitAnnulusSliceUnknowns A i p₀
  let e₀ : E := (0, (0, p₀), r₀, y₀)
  let z₀ : X := (r₀, p₀, 0)
  let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : (ℝ × Vec l × Vec n) → Vec d)
  obtain ⟨W,s,R,ρ,ε,K,hW,hF,hs,hR,hρ,hε,hK,hbox,he',hz',hdom,hpath⟩ :=
    exists_unitAnnulusMovingIntersectionPath A hsphere i p₀ hp₀ r₀ hr₀ y₀ Θ T hU h0 hΘ hT
      hΘ₀ hT₀ hV hV₀ Rmax hRmax
  have heBox : ball e₀ s ⊆ closedBall e₀ ρ :=
    he'.trans (closedBall_subset_closedBall (half_le_self hρ.le))
  have hzBox : ball z₀ R ⊆ closedBall z₀ ρ :=
    hz'.trans (closedBall_subset_closedBall (half_le_self hρ.le))
  let S := ball e₀ s ×ˢ ball z₀ R
  have hSW : S ⊆ W := fun w hw ↦ hbox ⟨heBox hw.1, hzBox hw.2⟩
  have hFs (w : E × X) (hw : w ∈ S) : ContDiffAt ℝ ∞ F w := hF.contDiffAt (hW.mem_nhds (hSW hw))
  let _ : ProperSpace B := FiniteDimensional.proper ℝ B
  have hcompact := (isCompact_closedBall e₀ ρ).prod (isCompact_closedBall z₀ ρ)
  choose M hM hMJ using exists_finite_jet_envelope hcompact hbox hW hF
  have hmodel (m : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
      HorizontalHolderBound S F (m + 1) γ (2 * M (m + 2)) :=
    horizontalHolderBound_of_succ (S := S) (f := F) (N := m + 1) (B := M (m + 2))
      ((convex_ball e₀ s).prod (convex_ball z₀ R)) hFs (hM _) hγ hγ₁
      (fun j hj w hw ↦ hMJ (m+2) j hj w ⟨heBox hw.1, hzBox hw.2⟩)
  choose C hC hstep using fun (m : ℕ) (H : ℝ≥0) ↦
    exists_unitAnnulusMovingIntersectionSharpBound (B := B) (n := n) (A := A) i p₀ m
      (2 * M (m + 2)) H K (mul_nonneg (by norm_num) (hM _)) H.2 hK.le
  refine ⟨s, R, ρ, ε, K, C, hs, hR, hρ, hε, hK, hC, ?_⟩
  intro u₀ u₁ hu₀ hu₁ hb₀ hb₁
  obtain ⟨P⟩ := hpath u₀ u₁ hu₀ hu₁ hb₀ hb₁
  refine ⟨P, ?_⟩
  intro m H γ η hγ hγ₁ hη h₀ h₁ hδ
  exact hstep m H Θ T u₀ u₁ e₀ z₀ s R ρ γ η V hγ hγ₁ hη hV P heBox hzBox
    (fun w hw ↦ (hdom w (hSW hw)).2.2.2) (fun w hw ↦ (hFs w hw).of_le (by simp)) (hmodel m γ hγ hγ₁)
    (hu₀.of_le (by simp)) (hu₁.of_le (by simp)) h₀ h₁ hδ

end Schauder.Analyticity
