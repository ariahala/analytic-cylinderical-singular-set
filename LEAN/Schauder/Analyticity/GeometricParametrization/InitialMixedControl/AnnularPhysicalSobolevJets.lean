import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedAnnularNorm
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularSobolevCoordinateArray
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest
import Schauder.Geometry.Link.Sobolev.LinkSmoothSobolevRealization

/-! # Angular Sobolev tensors on the physical base ball -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff ENNReal Topology
open private spineUnscale spineUnscale_spineRescale contDiff_spineUnscale from
  Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The divided height in physical coordinates, obtained from one rescaled solved height. -/
noncomputable def annularPhysicalHeightQuotient (y : Vec n) (ρ : ℝ) (v : Point n → C(Γ, Vec d))
    (p : Point n) : C(Γ, Vec d) :=
  let e := spineUnscale y ρ p
  e.1⁻¹ • v e

/-- Pulling back the physical divided height returns exactly the solved divided height. -/
theorem annularPhysicalHeightQuotient_spineRescale (y : Vec n) {ρ : ℝ} (hρ : ρ ≠ 0)
    (v : Point n → C(Γ, Vec d)) (e : Point n) :
    annularPhysicalHeightQuotient y ρ v (spineRescale y ρ e) = e.1⁻¹ • v e := by
  simp only [annularPhysicalHeightQuotient, spineUnscale_spineRescale y hρ]

/-- The radius-weighted directional tensor of the residual relative to one fixed profile. -/
noncomputable def weightedAngularHeightJet (q : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d))
    (j : ℕ) (e : Point n) (θ : Γ) : (Point n [×j]→L[ℝ] Vec d) :=
  e.1 ^ j • iteratedFDeriv ℝ j (fun b => q b θ - χ θ) e

@[simp] theorem weightedAngularHeightJet_zero (q : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d))
    (e : Point n) (θ : Γ) (w : Fin 0 → Point n) :
    weightedAngularHeightJet q χ 0 e θ w = q e θ - χ θ := by
  simp [weightedAngularHeightJet]

set_option maxHeartbeats 900000 in
/-- Positive-order tensors are the derivatives of the divided height itself. -/
theorem weightedAngularHeightJet_succ (q : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d)) (j : ℕ)
    (e : Point n) (θ : Γ) (hq : ContDiffAt ℝ (j+1 : ℕ) (fun b => q b θ) e) :
    weightedAngularHeightJet q χ (j+1) e θ =
      e.1 ^ (j+1) • iteratedFDeriv ℝ (j+1) (fun b => q b θ) e := by
  unfold weightedAngularHeightJet
  rw [fun_iteratedFDeriv_sub_apply hq (contDiffAt_const (c := χ θ)),
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j) (χ θ),
    Pi.zero_apply, sub_zero]

/-- Base derivatives stay in a fixed angular fiber when all nearby field values do. -/
theorem weightedAngularHeightJet_mem (q : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d))
    (j : ℕ) (e : Point n) (θ : Γ) (w : Fin j → Point n)
    (hs : ContDiffAt ℝ ∞ (fun b => q b θ - χ θ) e)
    (hn : ∀ᶠ b in 𝓝 e, q b θ - χ θ ∈ sphericalNormalFiber Γ θ) :
    weightedAngularHeightJet q χ j e θ w ∈ sphericalNormalFiber Γ θ := by
  let N := sphericalNormalFiber Γ θ
  let f := fun b => q b θ - χ θ
  have heq : N.starProjection ∘ f =ᶠ[𝓝 e] f :=
    hn.mono fun b hb => Submodule.starProjection_eq_self_iff.mpr hb
  have hD := (heq.iteratedFDeriv ℝ j).eq_of_nhds
  rw [N.starProjection.iteratedFDeriv_comp_left hs (by simp)] at hD
  exact N.smul_mem _ (Submodule.starProjection_eq_self_iff.mp
    (congrArg (fun t : (Point n [×j]→L[ℝ] Vec d) => t w) hD))

/-- Supremum plus the joint Hölder seminorm with its physical radius weight. -/
noncomputable def physicalAnnularHolderNorm {E : Type*} [NormedAddCommGroup E]
    (y : Vec n) (ρ α : ℝ) (T : Point n → E) : ℝ≥0∞ :=
  let S := ball ((ρ,y) : Point n) (ρ/8)
  (⨆ p ∈ S, ENNReal.ofReal ‖T p‖) + ENNReal.ofReal (ρ ^ α) *
    (⨆ p ∈ S, ⨆ p' ∈ S, ENNReal.ofReal (‖T p - T p'‖ / jointDist p p' ^ α))

/-- On the physical ball one Sobolev multilinear tensor represents each weighted
directional derivative. Both its operator norm and the sum-of-squares norm of its
radial and spine coordinate array obey the weighted Hölder estimate. -/
def PhysicalAnnularAngularSobolevBound (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (s : ℕ) (q : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d)) (y : Vec n) (ρ K : ℝ) : Prop :=
  ∀ j ≤ 2, ∃ T : Point n → (Point n [×j]→L[ℝ] LinkSobolev A (s+2-j)),
    (∀ p ∈ ball ((ρ,y) : Point n) (ρ/8), ∀ w, ∃ u : SmoothNormalSection A,
      (∀ θ, (u.val θ).val = weightedAngularHeightJet q χ j p θ w) ∧
      T p w = smoothLinkSobolev A hsphere (s+2-j) u) ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      physicalAnnularHolderNorm y ρ α T ≤ ENNReal.ofReal K ∧
      physicalAnnularHolderNorm y ρ α (fun p => angularSobolevCoordinateArray n j _ (T p)) ≤ ENNReal.ofReal K

set_option cleanup.letToHave false in
/-- Transfer all three angular Sobolev operator-norm estimates, including the
Hölder increments, to the physical ball centered at the original spine point. -/
theorem physicalAnnularAngularSobolevBound_of_rescaled
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    (v : Point n → C(Γ, Vec d)) (χ : C(Γ, Vec d)) (y : Vec n) {ρ : ℝ} (hρ : 0 < ρ)
    {M : ℕ → ℝ} {K : ℝ} (hK : ∀ j ≤ 2, 2 * M j ≤ K ∧ 2 * ((n+1 : ℕ) : ℝ)^j * M j ≤ K)
    (T : (j : ℕ) → Point n → (Point n [×j]→L[ℝ] LinkSobolev A (s+2-j)))
    (u : (j : ℕ) → Point n → (Fin j → Point n) → SmoothNormalSection A)
    (hs : ∀ e ∈ ball ((1,0) : Point n) (1/8), ∀ θ : Γ,
      ContDiffAt ℝ ∞ (fun b : Point n => b.1⁻¹ • v b θ - χ θ) e)
    (hu : ∀ j ≤ 2, ∀ e ∈ ball ((1,0) : Point n) (1/8), ∀ w θ,
      ((u j e w).val θ).val = weightedAngularHeightJet (fun b => b.1⁻¹ • v b) χ j e θ w)
    (hT : ∀ j ≤ 2, ∀ e ∈ ball ((1,0) : Point n) (1/8), ∀ w,
      T j e w = smoothLinkSobolev A hsphere (s+2-j) (u j e w))
    (hbound : ∀ j ≤ 2, ∀ {α : ℝ}, 0 ≤ α → α ≤ 1 → AnnularBaseHolderBound (T j) α (M j)) :
    PhysicalAnnularAngularSobolevBound A hsphere s (annularPhysicalHeightQuotient y ρ v) χ y ρ K := by
  let B := ball ((1,0) : Point n) (1/8)
  let S := ball ((ρ,y) : Point n) (ρ/8)
  have him : spineRescale y ρ '' B = S := by
    simpa only [B,S,spineRescale,mul_one,smul_zero,add_zero,mul_one_div] using
      image_spineRescale_ball y hρ ((1,0) : Point n) (1/8)
  intro j hj
  let Tphys := T j ∘ spineUnscale y ρ
  refine ⟨Tphys,?_,?_⟩
  · intro p hp w
    change p ∈ S at hp
    rw [← him] at hp
    obtain ⟨e,he,rfl⟩ := hp
    refine ⟨u j e w,?_,?_⟩
    · intro θ
      rw [hu j hj e he w θ]
      let f := fun p : Point n => annularPhysicalHeightQuotient y ρ v p θ - χ θ
      let fhat := fun b : Point n => b.1⁻¹ • v b θ - χ θ
      have hcomp : f ∘ spineRescale y ρ = fhat := by
        funext b
        simp only [Function.comp_apply,f,fhat,annularPhysicalHeightQuotient_spineRescale y hρ.ne']
        rfl
      have hphys : ContDiffAt ℝ ∞ f (spineRescale y ρ e) := by
        change ContDiffAt ℝ ∞ (fhat ∘ spineUnscale y ρ) _
        apply ContDiffAt.comp _ _ (contDiff_spineUnscale y ρ).contDiffAt
        rw [spineUnscale_spineRescale y hρ.ne']
        exact hs e he θ
      have hjet := weighted_iteratedFDeriv_spineRescale y ρ (j := j) (p := e)
        (hphys.of_le (by simp))
      rw [hcomp] at hjet
      exact congrArg (fun t : (Point n [×j]→L[ℝ] Vec d) => t w) hjet
    · simpa only [Tphys,Function.comp_apply,spineUnscale_spineRescale y hρ.ne'] using hT j hj e he w
  · intro α hα hα₁
    have heq : EqOn (T j) (Tphys ∘ spineRescale y ρ) B := by
      intro e _
      simp only [Tphys,Function.comp_apply,spineUnscale_spineRescale y hρ.ne']
    have hb := hbound j hj hα hα₁
    refine ⟨(hb.physicalBall_norm_le y hρ heq).trans (ENNReal.ofReal_le_ofReal (hK j hj).1),?_⟩
    have hcoord : EqOn (fun e => angularSobolevCoordinateArray n j _ (T j e))
        ((fun p => angularSobolevCoordinateArray n j _ (Tphys p)) ∘ spineRescale y ρ) B :=
      fun _ he => congrArg (angularSobolevCoordinateArray n j _) (heq he)
    exact (hb.coordinateArray.physicalBall_norm_le y hρ hcoord).trans
      (ENNReal.ofReal_le_ofReal (by simpa only [← mul_assoc] using (hK j hj).2))

end Schauder.Analyticity
