import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonChartReconstruction
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionSharpReference

/-! # The sharp chartwise reconstruction from the two original horizontal fields -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1200000 in
/-- On a smaller chart, substituting the two solved gauge pairs into the two actual
intersection roots gives an order-`a` change of the physical normal field, including all
mixed angular and base derivatives through order `m` and the Hölder seminorm of the top
derivative. The hypotheses measure the horizontal fields at order `m+1`, the difference
of the solved gauge pairs at order `m`, and their ordinary derivatives through `m+1`. -/
theorem exists_unitAnnulusSharpSolvedTrialReconstruction
    (A : LinkAtlas l Γ) (i : Fin A.count) (p₀ : Vec l) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hp₀ : p₀ ∈ (A.param i).source) (m : ℕ) (M H K V₀ Hδ D Htrial : ℝ)
    (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) (hV₀ : 0 ≤ V₀) (hHδ : 0 ≤ Hδ) (hD : 1 ≤ D)
    (hTrial : 0 ≤ Htrial) :
    let E := UnitAnnulusSliceParameters B l d n
    let Z := UnitAnnulusSliceUnknowns A i p₀
    let W := ℝ × Vec l × Vec n
    let π := unitAnnulusGaugeChartPermutation (B := B) (d := d) (l := l) (n := n)
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ∀ (Θ : B × Vec l → Vec d) (T : B × Vec l → Vec d →L[ℝ] Vec d)
      (u₀ u₁ : W → Vec d) (e₀ : E) (z₀ : Z) (s R ρ γ a : ℝ) (V : Set W)
      (S : Set ((ℝ × Vec n) × Vec l)) (J : Set (ℝ × Vec n)) (g₀ g₁ : ℝ × Vec n → Vec d × B),
      0 ≤ γ → γ ≤ 1 → 0 ≤ a → IsOpen V → ‖z₀‖ + R ≤ V₀ →
      (P : UnitAnnulusMovingIntersectionPath A i p₀ Θ T u₀ u₁ e₀ z₀ s R ρ K) →
      ball e₀ s ⊆ closedBall e₀ ρ → ball z₀ R ⊆ closedBall z₀ ρ →
      let U := ball e₀ s ×ˢ ball z₀ R
      let F := unitAnnulusIntersectionResidual A i p₀ Θ T (0 : W → Vec d)
      MapsTo (unitAnnulusHorizontalArgsL A i p₀) U V →
      (∀ p ∈ U, ContDiffAt ℝ (m+1 : ℕ) F p) → HorizontalHolderBound U F (m+1) γ M →
      ContDiffOn ℝ (m+1 : ℕ) u₀ V → ContDiffOn ℝ (m+1 : ℕ) u₁ V →
      HorizontalHolderBound V u₀ (m+1) γ H → HorizontalHolderBound V u₁ (m+1) γ H →
      HorizontalHolderBound V (u₁ - u₀) (m+1) γ (Hδ * a) →
      e₀.2.1.2 = p₀ → s ≤ r → IsOpen S → Convex ℝ S → MapsTo Prod.fst S J →
      MapsTo (fun w ↦ π (w, g₀ w.1)) S (ball e₀ s) → MapsTo (fun w ↦ π (w, g₁ w.1)) S (ball e₀ s) →
      (∀ x ∈ J, ContDiffAt ℝ (m+1 : ℕ) g₀ x) → (∀ x ∈ J, ContDiffAt ℝ (m+1 : ℕ) g₁ x) →
      (∀ j, 1 ≤ j → j ≤ m+1 → ∀ x ∈ J, ‖iteratedFDeriv ℝ j g₀ x‖ ≤ D) →
      (∀ j, 1 ≤ j → j ≤ m+1 → ∀ x ∈ J, ‖iteratedFDeriv ℝ j g₁ x‖ ≤ D) →
      HorizontalHolderBound J (g₁ - g₀) m γ (Htrial * a) →
      HorizontalHolderBound S (fun w ↦
        let e₁ := π (w, g₁ w.1)
        let e₀' := π (w, g₀ w.1)
        unitAnnulusTrialDisplacement A i p₀ e₁ (P.graph (1, e₁)) -
          unitAnnulusTrialDisplacement A i p₀ e₀' (P.graph (0, e₀'))) m γ (C * a) := by
  obtain ⟨C₀, Cδ, hC₀, hCδ, hcomp⟩ := exists_unitAnnulusMovingIntersectionSharpReferenceBounds
    (A := A) (n := n) (B := B) i p₀ m M H K V₀ hM hH hK hV₀
  obtain ⟨r, hr, C, hC, hrec⟩ := exists_unitAnnulusSolvedRootComparison_holderBound (B := B) (n := n)
    A i p₀ hsphere hp₀ m C₀ D (Cδ * Hδ) Htrial hC₀ hD (mul_nonneg hCδ hHδ) hTrial
  refine ⟨r, hr, C, hC, ?_⟩
  intro Θ T u₀ u₁ e₀ z₀ s R ρ γ a V S J g₀ g₁ hγ hγ₁ ha hV hRg P heBox hzBox U F hmap hF hFJ
    hu₀ hu₁ h₀ h₁ hδ hcenter hs hS hSc hJ hmap₀ hmap₁ hg₀ hg₁ hg₀J hg₁J hδgJ
  obtain ⟨hz₀J, hδzJ⟩ := hcomp Θ T u₀ u₁ e₀ z₀ s R ρ γ (Hδ*a) V hγ hγ₁ (mul_nonneg hHδ ha)
    hV hRg P heBox hzBox hmap hF hFJ hu₀ hu₁ h₀ h₁ hδ
  rw [← mul_assoc] at hδzJ
  have hsm (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 2) (e : UnitAnnulusSliceParameters B l d n)
      (he : e ∈ ball e₀ s) : ContDiffAt ℝ (m+1 : ℕ) (fun p ↦ P.graph (t,p)) e := by
    have h : ContDiffAt ℝ ∞ P.graph (t,e) :=
      P.smooth.contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds ⟨ht,he⟩)
    exact (h.comp e (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)
  have ht₀ : (0 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := by constructor <;> norm_num
  have hangle (e : UnitAnnulusSliceParameters B l d n) (he : e ∈ ball e₀ s) :
      e.2.1.2 ∈ closedBall p₀ r := by
    rw [← hcenter]
    exact unitAnnulusSliceParameters_angle_mem_closedBall he hs
  exact hrec (fun e ↦ P.graph (0,e)) (fun e ↦ P.graph (1,e)) g₀ g₁ hS hSc (convex_ball _ _)
    hangle hJ hmap₀ hmap₁
    hγ hγ₁ ha (hsm 0 ht₀) (fun e he ↦ ((hsm 1 ht₁ e he).sub (hsm 0 ht₀ e he)).of_le
      (Nat.cast_le.mpr (Nat.le_succ m))) hg₀ hg₁ hg₀J hg₁J hz₀J hδzJ hδgJ

end Schauder.Analyticity
