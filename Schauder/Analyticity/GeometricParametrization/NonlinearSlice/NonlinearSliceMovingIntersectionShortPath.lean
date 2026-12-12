import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionResidualJets

/-! # Higher comparison of implicit roots along a short horizontal perturbation -/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {E X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Along a short affine path of residuals, the Hölder distance of the implicit graphs
gains the interval length. Only the fixed model, the two horizontal inputs and the
inverse of the unknown differential enter the constant. -/
theorem exists_shortIntersectionPath_holderBound (L : E × X →L[ℝ] Z) (N : ℕ)
    (M H K : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : E × X → Y) (u v : Z → Y) (g : ℝ × E → X)
      {S : Set E} {a γ : ℝ}, Convex ℝ S → 0 ≤ a → a ≤ 1 → 0 ≤ γ → γ ≤ 1 →
      (∀ t ∈ Icc 0 a, ∀ e ∈ S,
        let p := (t,e)
        let q := (e, g p)
        let R := affineIntersectionResidual F L u v
        ContDiffAt ℝ ∞ g p ∧ ContDiffAt ℝ ∞ F q ∧
          ContDiffAt ℝ ∞ u (L q) ∧ ContDiffAt ℝ ∞ v (L q) ∧
          (∀ᶠ p' in 𝓝 p, R (p', g p') = 0) ∧
          (∀ w : X, ‖w‖ ≤ K * ‖fderiv ℝ (fun x => R (p,x)) (g p) w‖) ∧
          (∀ j ≤ N+2, ‖iteratedFDeriv ℝ j F q‖ ≤ M) ∧
          (∀ j ≤ N+2, ‖iteratedFDeriv ℝ j u (L q)‖ ≤ H) ∧
          (∀ j ≤ N+2, ‖iteratedFDeriv ℝ j v (L q)‖ ≤ H)) →
      HorizontalHolderBound S (fun e => g (a,e) - g (0,e)) N γ (B*a) := by
  obtain ⟨D, hD, hres⟩ := exists_affineIntersectionResidual_jetBound (Y := Y) L (N+2) M H hM hH
  obtain ⟨J, hJ, hlift⟩ := exists_implicitGraph_jetBound (E := ℝ × E) (X := X) (Y := Y)
    (N+2) D K hD hK
  refine ⟨2*J, by positivity, ?_⟩
  intro F u v g S a γ hS ha ha₁ hγ hγ₁ h
  rw [mul_assoc]
  apply horizontalHolderBound_sub_slices hS ha hJ hγ hγ₁
  · exact fun t ht e he => (h t ht e he).1
  · intro j hj hj' t ht e he
    let p := (t,e)
    let R := affineIntersectionResidual F L u v
    obtain ⟨hg, hF, hu, hv, hzero, hlow, hFj, huj, hvj⟩ := h t ht e he
    obtain ⟨hR, hRJ⟩ := hres F u v (p,g p)
      (by change ‖t‖ ≤ 1; simpa only [Real.norm_of_nonneg ht.1] using ht.2.trans ha₁) hF hu hv hFj huj hvj
    have hDF : ‖fderiv ℝ R (p,g p)‖ ≤ D := by
      simpa only [norm_iteratedFDeriv_one] using hRJ 1 (by omega)
    have hp : fderiv ℝ (fun z => R (p,z)) (g p) =
        (fderiv ℝ R (p,g p)).comp (inr ℝ (ℝ × E) X) :=
      ((hR.differentiableAt (by simp)).hasFDerivAt.comp (g p) (hasFDerivAt_prodMk_right p (g p))).fderiv
    exact hlift R g p hR hg hzero hDF (fun w => by
      have hw : ‖w‖ ≤ K * ‖fderiv ℝ (fun x => R (p,x)) (g p) w‖ := hlow w
      simpa only [hp, comp_apply, inr_apply] using hw)
      (fun k _ hk => hRJ k hk) j hj hj'

end

end Schauder.Analyticity
