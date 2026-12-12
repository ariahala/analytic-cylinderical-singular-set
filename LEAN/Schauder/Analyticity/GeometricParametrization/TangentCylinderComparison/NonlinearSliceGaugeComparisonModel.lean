import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonProjected
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonReconstruction
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeModelInverse

/-! # The normalized parameter estimate for the two geometric moment projections -/

namespace Schauder.Analyticity

open Set Metric ContinuousLinearMap
open scoped Topology ContDiff

noncomputable section

variable {E X Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {l d : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 110000 in
set_option maxHeartbeats 2200000 in
/-- On an annular base bounded away from zero, the actual translation and
degree-one moments give a uniform higher Hölder comparison of their joint
zeros. The trial derivative error is measured against the manuscript's model
blocks at the varying radius. The input smallness is on the normal sections
at the same trial point. -/
theorem exists_unitAnnulusGaugeZeroPair_holderBound
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (htranslation : Function.Injective (linkTranslationJetLinear A hsphere))
    {rMin : ℝ} (hMin : 0 < rMin) (N : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    let X := Vec d × ↥(linkDegreeOneSubspace A k)
    let P := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
    let model (r : ℝ) := unitAnnulusGaugeModelEquiv A hsphere k (max rMin r) htranslation
      (hMin.trans_le (le_max_left _ _))
    ∃ C Bₕ D : ℝ, 0 ≤ C ∧ 0 ≤ Bₕ ∧ 1 ≤ D ∧
    ∀ (f₀ f₁ : E × X → C(Γ,Vec d)) (rad : E → ℝ)
      {S : Set E} {R a γ : ℝ}, IsOpen S → Convex ℝ S → 0 < R → 0 ≤ a → a ≤ 1 →
      0 ≤ γ → γ ≤ 1 → (∀ e ∈ S, rMin ≤ rad e) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R, ContDiffAt ℝ ∞ f₀ (e,z) ∧ ContDiffAt ℝ ∞ f₁ (e,z)) →
      (∀ e ∈ S, ‖(model (rad e)).symm (P (f₀ (e,0)))‖ ≤ R/16 ∧
        ‖(model (rad e)).symm (P (f₁ (e,0)))‖ ≤ R/16) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        let err (f : E × X → C(Γ,Vec d)) := (model (rad e)).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => P (f (e,x))) z) - ContinuousLinearMap.id ℝ X
        ‖err f₀‖ ≤ 1/16 ∧ ‖err f₁‖ ≤ 1/16) →
      (∀ e ∈ S, ∀ z ∈ ball (0:X) R, ∀ j ≤ N+2, ‖iteratedFDeriv ℝ j f₀ (e,z)‖ ≤ H ∧
        ‖iteratedFDeriv ℝ j f₁ (e,z)‖ ≤ H ∧ ‖iteratedFDeriv ℝ j (f₁-f₀) (e,z)‖ ≤ H*a) →
      ∃ g₀ g₁ : E → X, ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
      (∀ e ∈ S, g₀ e ∈ ball (0:X) R ∧ P (f₀ (e,g₀ e))=0 ∧
        g₁ e ∈ ball (0:X) R ∧ P (f₁ (e,g₁ e))=0) ∧
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        (P (f₀ (e,z))=0 → z=g₀ e) ∧ (P (f₁ (e,z))=0 → z=g₁ e)) ∧
      HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (C*a) ∧
        HorizontalHolderBound S (fun e => f₁ (e,g₁ e) - f₀ (e,g₀ e)) N γ (Bₕ*a) ∧
        ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ N+1 →
          ‖iteratedFDeriv ℝ j g₀ e‖ ≤ D ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ D := by
  classical
  intro X P model
  let K := max ‖(unitAnnulusGaugeModelEquiv A hsphere k 1 htranslation zero_lt_one).symm.toContinuousLinearMap‖ rMin⁻¹
  let _ : CompleteSpace ↥(unitAnnulusTranslationMomentSubspace A hsphere) := FiniteDimensional.completeSpace ℝ _
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
  let _ : FiniteDimensional ℝ X := inferInstanceAs (FiniteDimensional ℝ (Vec d × ↥(linkDegreeOneSubspace A k)))
  let _ : CompleteSpace ↥(linkDegreeOneSubspace A k) := FiniteDimensional.completeSpace ℝ _
  let _ : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have hK : 0 ≤ K := (inv_nonneg.mpr hMin.le).trans (le_max_right _ _)
  obtain ⟨C,D,hC,hD,h⟩ := exists_projectedGaugePair_parameterBound (E := E) (X := X) P N H K hH hK
  obtain ⟨Bₕ,hBₕ,hrec⟩ := exists_gaugeReconstruction_holderBound
    (E := E) (X := X) (Y := C(Γ,Vec d)) N (2*H) D (2*H) C (by positivity) hD (by positivity) hC
  refine ⟨C,Bₕ,D,hC,hBₕ,hD,?_⟩
  intro f₀ f₁ rad S R a γ hS hconv hR ha ha₁ hγ hγ₁ _hrad hsm hc hj hJ
  let L (e : E) := model (rad e)
  have hL (e : E) : ‖(L e).symm.toContinuousLinearMap‖ ≤ K :=
    unitAnnulusGaugeModelEquiv_inverse_norm_le A hsphere k htranslation hMin (le_max_left _ _)
  let M₀ := P ∘ f₀
  let M₁ := P ∘ f₁
  obtain ⟨q,hq,hpath⟩ := exists_gaugeZeroComparisonPath M₀ M₁ hS hR L (fun e _ => hL e)
    (fun e he z hz => ⟨P.contDiff.contDiffAt.comp _ (hsm e he z hz).1,
      P.contDiff.contDiffAt.comp _ (hsm e he z hz).2⟩) hc hj
  have hslice (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) : ContDiffOn ℝ ∞ (fun e => q (t,e)) S :=
    hq.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ he => ⟨ht,he⟩)
  have ht₀ : (0:ℝ) ∈ Ioo (-1:ℝ) 2 := by constructor <;> norm_num
  have ht₁ : (1:ℝ) ∈ Ioo (-1:ℝ) 2 := by constructor <;> norm_num
  let g₀ (e : E) := q (0,e)
  let g₁ (e : E) := q (1,e)
  have hg₀ := hslice 0 ht₀
  have hg₁ := hslice 1 ht₁
  have hr (e : E) (he : e ∈ S) :
      g₀ e ∈ ball (0:X) R ∧ P (f₀ (e,g₀ e))=0 ∧ g₁ e ∈ ball (0:X) R ∧ P (f₁ (e,g₁ e))=0 := by
    have h₀ := hpath 0 ht₀ e he
    have h₁ := hpath 1 ht₁ e he
    exact ⟨h₀.1,by simpa [gaugeResidualMix,M₀,g₀] using h₀.2.1,
      h₁.1,by simpa [gaugeResidualMix,M₁,g₁] using h₁.2.1⟩
  refine ⟨g₀,g₁,hg₀,hg₁,hr,?_,?_⟩
  · intro e he z hz
    exact ⟨fun h => (hpath 0 ht₀ e he).2.2.1 z hz (by simpa [gaugeResidualMix,M₀] using h),
      fun h => (hpath 1 ht₁ e he).2.2.1 z hz (by simpa [gaugeResidualMix,M₁] using h)⟩
  have hparams := h f₀ f₁ g₀ g₁ L hS hconv hR ha ha₁ hγ hγ₁ (fun e _ => hL e) hsm hc hj hJ hg₀ hg₁ hr
  let U := S ×ˢ ball (0:X) R
  have hU : Convex ℝ U := hconv.prod (convex_ball _ _)
  have h₀ (w : E × X) (hw : w ∈ U) := (hsm _ hw.1 _ (ball_subset_closedBall hw.2)).1
  have hΔ (w : E × X) (hw : w ∈ U) : ContDiffAt ℝ ∞ (f₁-f₀) w :=
    (hsm _ hw.1 _ (ball_subset_closedBall hw.2)).2.sub (h₀ _ hw)
  have hAbs : HorizontalHolderBound U f₀ (N+1) γ (2*H) :=
    horizontalHolderBound_of_succ hU h₀ hH hγ hγ₁
      (fun j hj w hw => (hJ _ hw.1 _ hw.2 j hj).1)
  have hSmall : HorizontalHolderBound U (f₁-f₀) N γ ((2*H)*a) := by
    rw [mul_assoc]
    exact horizontalHolderBound_of_succ hU hΔ (mul_nonneg hH ha) hγ hγ₁
      (fun j hj w hw => (hJ _ hw.1 _ hw.2 j (by omega)).2.2)
  refine ⟨hparams.1,?_,hparams.2⟩
  exact hrec hS hconv hU (fun e he => ⟨he,(hr _ he).1⟩) (fun e he => ⟨he,(hr _ he).2.2.1⟩)
    hγ hγ₁ ha (fun w hw => (h₀ w hw).of_le (by simp)) (fun w hw => (hΔ w hw).of_le (by simp))
    (fun e he => (hg₀.contDiffAt (hS.mem_nhds he)).of_le (by simp))
    (fun e he => (hg₁.contDiffAt (hS.mem_nhds he)).of_le (by simp))
    (fun j hj hj' e he => (hparams.2 e he j hj hj').1) (fun j hj hj' e he => (hparams.2 e he j hj hj').2)
    hAbs hSmall hparams.1

end

end Schauder.Analyticity
