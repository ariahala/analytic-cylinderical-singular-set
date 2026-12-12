import Schauder.Analyticity.GeometricParametrization.SimonInput.AnnularComparison
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas
import Schauder.Geometry.Link.Sobolev.LinkChartSupSobolevBound

/-! Angular chart estimates for physical normal fields give estimates in the completed link Sobolev spaces. -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A physical normal field which is smooth on the covering balls has a smooth representative
with the same ambient value at every link point. -/
theorem AnnularChartCover.exists_realizedSmoothNormalSection (C : AnnularChartCover A)
    (V : Γ → Vec d) (hV : ∀ θ, V θ ∈ sphericalNormalFiber Γ θ)
    (hsmooth : ∀ b p, p ∈ closedBall (C.center b) (C.radius b) →
      ContDiffAt ℝ ∞ (fun q => V (A.param (C.index b) q)) p) :
    ∃ u : SmoothNormalSection A, (fun θ => (u.val θ).val) = V := by
  let u : NormalSection Γ := fun θ => ⟨V θ, hV θ⟩
  refine ⟨⟨u, ?_⟩, rfl⟩
  intro i m p hp
  obtain ⟨b, q, hq, heq⟩ := C.covers (A.param i p)
  have hqK := ball_subset_closedBall hq
  have hqsource := (C.good b).2
    (closedBall_subset_closedBall (by linarith only [(C.good b).1]) hqK)
  have hqdiff : ContDiffAt ℝ m (fun z => (u (A.param (C.index b) z)).val) q :=
    (hsmooth b q hqK).of_le (by simp)
  exact (contDiffAt_height_on_overlap A u hp hqsource heq hqdiff).contDiffWithinAt

/-- A fixed annular chart cover transfers all chart derivative comparisons to Sobolev comparisons
of the exact physical sections, with the constants fixed before the sections and comparison scale. -/
theorem AnnularChartCover.exists_smoothLinkSobolev_sub_le_of_chart_derivative_bounds
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (D : ℕ → ℝ)
    (hD : ∀ m, 0 ≤ D m) :
    ∃ B : ℕ → ℝ, (∀ m, 0 ≤ B m) ∧ ∀ (V₀ V₁ : Γ → Vec d) (a : ℝ), 0 ≤ a →
      (∀ θ, V₀ θ ∈ sphericalNormalFiber Γ θ ∧ V₁ θ ∈ sphericalNormalFiber Γ θ) →
      (∀ b p, p ∈ closedBall (C.center b) (C.radius b) →
        ContDiffAt ℝ ∞ (fun q => V₀ (A.param (C.index b) q)) p ∧
        ContDiffAt ℝ ∞ (fun q => V₁ (A.param (C.index b) q)) p) →
      (∀ b p, p ∈ closedBall (C.center b) (C.radius b) → ∀ m,
        ‖iteratedFDeriv ℝ m (fun q => V₁ (A.param (C.index b) q) - V₀ (A.param (C.index b) q)) p‖ ≤
          D m * a) →
      ∃ u₀ u₁ : SmoothNormalSection A,
        (fun θ => (u₀.val θ).val) = V₀ ∧ (fun θ => (u₁.val θ).val) = V₁ ∧
        ∀ m, ‖smoothLinkSobolev A hsphere m u₁ - smoothLinkSobolev A hsphere m u₀‖ ≤ B m * a := by
  let K (b : Fin C.count) := closedBall (C.center b) (C.radius b)
  have hsource (b : Fin C.count) : K b ⊆ (A.param (C.index b)).source :=
    (closedBall_subset_closedBall (by linarith only [(C.good b).1])).trans (C.good b).2
  have hcover (θ : Γ) : ∃ b, θ ∈ A.param (C.index b) '' K b := by
    obtain ⟨b, hb⟩ := C.covers θ
    exact ⟨b, image_mono ball_subset_closedBall hb⟩
  choose E hE hbound using fun m =>
    A.exists_norm_sub_smoothLinkSobolev_le_of_chart_derivative_bounds hsphere m C.index K
      (fun _ => isCompact_closedBall _ _) hsource hcover
  let Dsum (m : ℕ) := ∑ j ∈ Finset.range (m + 1), D j
  have hDsum (m : ℕ) : 0 ≤ Dsum m := Finset.sum_nonneg fun j _ => hD j
  refine ⟨fun m => E m * Dsum m, fun m => mul_nonneg (hE m) (hDsum m), ?_⟩
  intro V₀ V₁ a ha hnormal hsmooth hjets
  obtain ⟨u₀, hu₀⟩ := C.exists_realizedSmoothNormalSection V₀
    (fun θ => (hnormal θ).1) (fun b p hp => (hsmooth b p hp).1)
  obtain ⟨u₁, hu₁⟩ := C.exists_realizedSmoothNormalSection V₁
    (fun θ => (hnormal θ).2) (fun b p hp => (hsmooth b p hp).2)
  refine ⟨u₀, u₁, hu₀, hu₁, fun m => ?_⟩
  rw [mul_assoc]
  apply hbound m u₁ u₀ (Dsum m * a) (mul_nonneg (hDsum m) ha)
  intro b j hj p hp
  have heq : (fun q => (u₁.val (A.param (C.index b) q)).val - (u₀.val (A.param (C.index b) q)).val) =
      (fun q => V₁ (A.param (C.index b) q) - V₀ (A.param (C.index b) q)) :=
    funext fun q => congrArg₂ (· - ·) (congrFun hu₁ _) (congrFun hu₀ _)
  rw [heq]
  exact (hjets b p hp j).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun k _ => hD k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) ha)

end Schauder.Analyticity
