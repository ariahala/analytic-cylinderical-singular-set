import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonOrdinary
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds

/-! # Comparing normalized trial parameters from their physical normal sections -/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped ContDiff Topology

noncomputable section

variable {E X F Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

private theorem norm_jet_linearImage_le (J : F →L[ℝ] Y) (f : E → F) (e : E) (n : ℕ)
    (hf : ContDiffAt ℝ ∞ f e) {H : ℝ} (h : ‖iteratedFDeriv ℝ n f e‖ ≤ H) :
    ‖iteratedFDeriv ℝ n (J ∘ f) e‖ ≤ ‖J‖*H := by
  rw [J.iteratedFDeriv_comp_left hf (by simp)]
  exact (J.norm_compContinuousMultilinearMap_le _).trans (mul_le_mul_of_nonneg_left h (norm_nonneg J))

/-- The two moment projections act on the very same normal fields as the fixed-trial
comparison. Uniform ordinary bounds and the small signed field difference give
both the comparison of the normalized parameters and ordinary jets of each. -/
theorem exists_projectedGaugePair_parameterBound [CompleteSpace E] [CompleteSpace X] [CompleteSpace Y]
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Y]
    (J : F →L[ℝ] Y) (N : ℕ) (H K : ℝ) (hH : 0 ≤ H) (hK : 0 ≤ K) :
    ∃ C D : ℝ, 0 ≤ C ∧ 1 ≤ D ∧
    ∀ (f₀ f₁ : E × X → F) (g₀ g₁ : E → X) (L : E → X ≃L[ℝ] Y)
      {S : Set E} {R a γ : ℝ}, IsOpen S → Convex ℝ S → 0 < R → 0 ≤ a → a ≤ 1 →
      0 ≤ γ → γ ≤ 1 →
      (∀ e ∈ S, ‖(L e).symm.toContinuousLinearMap‖ ≤ K) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R, ContDiffAt ℝ ∞ f₀ (e,z) ∧ ContDiffAt ℝ ∞ f₁ (e,z)) →
      (∀ e ∈ S, ‖(L e).symm (J (f₀ (e,0)))‖ ≤ R/16 ∧ ‖(L e).symm (J (f₁ (e,0)))‖ ≤ R/16) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        let err (f : E × X → F) := (L e).symm.toContinuousLinearMap.comp (fderiv ℝ (fun x => J (f (e,x))) z)
          - ContinuousLinearMap.id ℝ X
        ‖err f₀‖ ≤ 1/16 ∧ ‖err f₁‖ ≤ 1/16) →
      (∀ e ∈ S, ∀ z ∈ ball (0:X) R, ∀ j ≤ N+2, ‖iteratedFDeriv ℝ j f₀ (e,z)‖ ≤ H ∧
        ‖iteratedFDeriv ℝ j f₁ (e,z)‖ ≤ H ∧ ‖iteratedFDeriv ℝ j (f₁-f₀) (e,z)‖ ≤ H*a) →
      ContDiffOn ℝ ∞ g₀ S → ContDiffOn ℝ ∞ g₁ S →
      (∀ e ∈ S, g₀ e ∈ ball (0:X) R ∧ J (f₀ (e,g₀ e))=0 ∧
        g₁ e ∈ ball (0:X) R ∧ J (f₁ (e,g₁ e))=0) →
      HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (C*a) ∧
        ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ N+1 →
          ‖iteratedFDeriv ℝ j g₀ e‖ ≤ D ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ D := by
  let M := ‖J‖*H
  have hM : 0 ≤ M := mul_nonneg (norm_nonneg J) hH
  obtain ⟨C,hC,hpair⟩ := exists_gaugeZeroPair_holderBound (E := E) (X := X) (Y := Y) N M K hM hK
  obtain ⟨D,hD,hroot⟩ := exists_gaugeRoot_ordinaryJetBound (E := E) (X := X) (Y := Y) N M K hM hK
  refine ⟨C,D,hC,hD,?_⟩
  intro f₀ f₁ g₀ g₁ L S R a γ hS hconv hR ha ha₁ hγ hγ₁ hL hsm hc hJac hJ hg₀ hg₁ hr
  let M₀ := J ∘ f₀
  let M₁ := J ∘ f₁
  have hdiff : M₁-M₀ = J ∘ (f₁-f₀) := by
    funext q
    exact (map_sub J _ _).symm
  have hs (e : E) (he : e ∈ S) (z : X) (hz : z ∈ closedBall 0 R) :
      ContDiffAt ℝ ∞ M₀ (e,z) ∧ ContDiffAt ℝ ∞ M₁ (e,z) :=
    ⟨J.contDiff.contDiffAt.comp (e,z) (hsm e he z hz).1,
      J.contDiff.contDiffAt.comp (e,z) (hsm e he z hz).2⟩
  have hpos (e : E) (he : e ∈ S) (z : X) (hz : z ∈ ball 0 R) (j : ℕ) (hj : j ≤ N+2) :
      ‖iteratedFDeriv ℝ j M₀ (e,z)‖ ≤ M ∧ ‖iteratedFDeriv ℝ j M₁ (e,z)‖ ≤ M ∧
      ‖iteratedFDeriv ℝ j (M₁-M₀) (e,z)‖ ≤ M*a := by
    obtain ⟨h₀,h₁,hd⟩ := hJ e he z hz j hj
    obtain ⟨hs₀,hs₁⟩ := hsm e he z (ball_subset_closedBall hz)
    refine ⟨norm_jet_linearImage_le J f₀ _ j hs₀ h₀,norm_jet_linearImage_le J f₁ _ j hs₁ h₁,?_⟩
    rw [hdiff]
    change _ ≤ (‖J‖*H)*a
    rw [mul_assoc]
    exact norm_jet_linearImage_le J (f₁-f₀) _ j (hs₁.sub hs₀) hd
  refine ⟨hpair M₀ M₁ g₀ g₁ L hS hconv hR ha ha₁ hγ hγ₁ hL hs hc hJac
    (fun e he z hz j hj => ⟨(hpos e he z hz j hj).1,(hpos e he z hz j hj).2.2⟩)
    (fun e he => ⟨ball_subset_closedBall (hr e he).1,(hr e he).2.1,
      ball_subset_closedBall (hr e he).2.2.1,(hr e he).2.2.2⟩),?_⟩
  have hd₀ := hroot M₀ g₀ L hS hg₀ (fun e he => by
    have hz := (hr e he).1
    have hz' := ball_subset_closedBall hz
    refine ⟨(hr e he).2.1,(hs e he _ hz').1,hL e he,((hJac e he _ hz').1).trans (by norm_num),
      fun j hj => (hpos e he _ hz j (by omega)).1⟩)
  have hd₁ := hroot M₁ g₁ L hS hg₁ (fun e he => by
    have hz := (hr e he).2.2.1
    have hz' := ball_subset_closedBall hz
    refine ⟨(hr e he).2.2.2,(hs e he _ hz').2,hL e he,((hJac e he _ hz').2).trans (by norm_num),
      fun j hj => (hpos e he _ hz j (by omega)).2.1⟩)
  exact fun e he j hj hj' => ⟨hd₀ e he j hj hj',hd₁ e he j hj hj'⟩

end

end Schauder.Analyticity
