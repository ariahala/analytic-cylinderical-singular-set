import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeEndpointFields
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds

/-! # Matching the moment Jacobian with the chosen moving-intersection root -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- Root extractors on concentric physical neighborhoods produce the same
normal value. The two constructions may choose their radii independently. -/
theorem eq_normal_of_concentric_root_matching {Z : Type*} [PseudoMetricSpace Z]
    {Y : Type*} (P : Z → Prop) (normal : Z → Y) (z₀ : Z) (η δ : ℝ)
    {a b : Y} (ha : ∃ z ∈ ball z₀ η, P z) (hb : ∃ z ∈ ball z₀ δ, P z)
    (hA : ∀ z ∈ ball z₀ η, P z → a=normal z)
    (hB : ∀ z ∈ ball z₀ δ, P z → b=normal z) : a=b := by
  rcases le_total η δ with h | h
  · obtain ⟨z,hz,hp⟩ := ha
    exact (hA z hz hp).trans (hB z (ball_subset_ball h hz) hp).symm
  · obtain ⟨z,hz,hp⟩ := hb
    exact (hA z (ball_subset_ball h hz) hp).trans (hB z hz hp).symm

/-- The angular field in the fixed-trial comparison agrees pointwise with
every smooth gauge extractor for the same horizontal perturbation. -/
theorem UnitAnnulusGaugeEndpointFields.eq_normal_of_matching
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold)
    (t : ℝ) (ht : t ∈ Ioo (-1:ℝ) 2) (x : UnitAnnulusPhysicalBase Γ n)
    (hx : x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1)
    (u : Vec d) (b : B) (hu : ‖u‖ < D.threshold) (hb : ‖b‖ < D.threshold)
    (η : ℝ) (f : Vec d)
    (hex : ∃ z ∈ ball (unitAnnulusPhysicalModel x) η,
      UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) u b x z)
    (hf : ∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
      UnitAnnulusPhysicalIsRoot Θ T (fun w => (1-t) • h₀ w + t • h₁ w) u b x z → f=z.2.2) :
    (F.root t u b x).2.2 = f := by
  let z := F.root t u b x
  have hz := F.isRoot t ht x hx u b hu hb
  have huniq := D.root h₀ h₁ hsmall t ht x hx u b hu hb
  exact eq_normal_of_concentric_root_matching _ (fun v : UnitAnnulusPhysicalRoot Γ => v.2.2)
    (unitAnnulusPhysicalModel x) D.tolerance η ⟨z,hz⟩ hex
    (fun v hv hroot => congrArg (fun q : UnitAnnulusPhysicalRoot Γ => q.2.2)
      (huniq.unique hz ⟨hv,hroot⟩)) hf

/-- Identify both independently extracted endpoint fields with the moving
intersection. The tangent and witness extractors may each use their own
physical uniqueness radius. -/
theorem UnitAnnulusGaugeEndpointFields.eq_endpointNormals_of_matching
    {C : AnnularChartCover A} {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {D : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields D h₀ h₁ a)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₀ D.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) h₁ D.threshold)
    (p : UnitAnnulusGaugeParameters B d n) (hp : p ∈ unitAnnulusGaugeInterior D.threshold)
    (θ : Γ) (f₀ f₁ : Vec d) (η₀ η₁ : ℝ)
    (hmatch : let x : UnitAnnulusPhysicalBase Γ n := (p.2.2.1,θ,p.2.2.2)
      let agrees (h : UnitAnnulusPhysicalBase Γ n → Vec d) (f : Vec d) (η : ℝ) :=
        (∃ z ∈ ball (unitAnnulusPhysicalModel x) η, UnitAnnulusPhysicalIsRoot Θ T h p.1 p.2.1 x z) ∧
        (∀ z ∈ ball (unitAnnulusPhysicalModel x) η, UnitAnnulusPhysicalIsRoot Θ T h p.1 p.2.1 x z → f=z.2.2)
      agrees h₀ f₀ η₀ ∧ agrees h₁ f₁ η₁) :
    f₀ = unitAnnulusRootNormalAt F.root 0 p θ ∧ f₁ = unitAnnulusRootNormalAt F.root 1 p θ := by
  let x : UnitAnnulusPhysicalBase Γ n := (p.2.2.1,θ,p.2.2.2)
  have hx : x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    ⟨⟨hp.2.2.1.1.le,hp.2.2.1.2.le⟩,Set.mem_univ _,ball_subset_closedBall hp.2.2.2⟩
  have hu := mem_ball_zero_iff.mp hp.1
  have hb := mem_ball_zero_iff.mp hp.2.1
  have he₀ : (fun w => (1-(0:ℝ)) • h₀ w + (0:ℝ) • h₁ w) = h₀ := by funext w; simp
  have he₁ : (fun w => (1-(1:ℝ)) • h₀ w + (1:ℝ) • h₁ w) = h₁ := by funext w; simp
  exact ⟨(F.eq_normal_of_matching hsmall 0 (by constructor <;> norm_num) x hx _ _ hu hb η₀ f₀
    (by simpa only [he₀] using hmatch.1.1) (by simpa only [he₀] using hmatch.1.2)).symm,
    (F.eq_normal_of_matching hsmall 1 (by constructor <;> norm_num) x hx _ _ hu hb η₁ f₁
    (by simpa only [he₁] using hmatch.2.1) (by simpa only [he₁] using hmatch.2.2)).symm⟩

/-- Transfer a computed gauge Jacobian on an open trial neighborhood to a
second representative with the same angular normal values. The result is the
ordinary Fréchet derivative used in the normalized stability estimate. -/
theorem unitAnnulusGaugeJacobian_eq_of_angular_matching [CompactSpace Γ]
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (f g : X → C(Γ,Vec d)) {U : Set X} (hU : IsOpen U)
    (hmatch : ∀ x ∈ U, ∀ θ : Γ, f x θ=g x θ) {x : X} (hx : x ∈ U)
    (D : X →L[ℝ] (↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)))
    (hg : HasFDerivAt (fun t => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (g t))) D x) :
    fderiv ℝ (fun t => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f t))) x = D := by
  have hfg : f =ᶠ[𝓝 x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ContinuousMap.ext (hmatch y hy)
  apply HasFDerivAt.fderiv
  apply hg.congr_of_eventuallyEq
  filter_upwards [hfg] with t ht
  rw [ht]

end Schauder.Analyticity
