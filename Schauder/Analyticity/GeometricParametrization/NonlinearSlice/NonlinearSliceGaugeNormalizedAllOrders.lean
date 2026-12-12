import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonStability

/-! # A common pair of normalized gauges for every Hölder order -/

namespace Schauder.Analyticity

open Metric Set Filter
open scoped ContDiff Topology

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

set_option cleanup.letToHave false in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 3400000 in
/-- Independently constructed moment representatives may vary with the base
point. Their agreement with the physical endpoint normals near the closed
trial ball transfers the quantitative first-order inputs. Uniqueness then
gives one pair of smooth gauges for all orders and exponents, including the
ordinary derivative bounds on both gauges. -/
theorem exists_commonNormalizedGauges_of_physicalComparison
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖=1) (k : ℕ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H)
    {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P h₀ h₁ a) (Cg Ch : ℕ → ℝ)
    (hComp : ∀ m, HasUnitAnnulusNormalizedComparison A hsphere k hl hcone P F m (Cg m) (Ch m)) :
    let B := ↥(linkDegreeOneSubspace A k)
    let X := Vec d × B
    let I := unitAnnulusGaugeBaseTrialIso B d n
    let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
    let S := unitAnnulusNormalizedBase n
    let htr := linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere
    let model (r : ℝ) := unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) r) htr
      ((by norm_num : 0 < (3/4:ℝ)).trans_le (le_max_left _ _))
    ∀ (f₀ f₁ : Point n × X → C(Γ,Vec d)) {R μ : ℝ}, 0 < R → R < μ → R ≤ P.threshold/2 →
      (∀ e ∈ S, ∀ z ∈ ball (0:X) μ, I (e,z) ∈ unitAnnulusGaugeInterior P.threshold →
        ∀ θ, f₀ (e,z) θ = unitAnnulusRootNormalAt F.root 0 (I (e,z)) θ ∧
          f₁ (e,z) θ = unitAnnulusRootNormalAt F.root 1 (I (e,z)) θ) →
      (∀ e ∈ S, ‖(model e.1).symm (J (f₀ (e,0)))‖ ≤ R/16 ∧
        ‖(model e.1).symm (J (f₁ (e,0)))‖ ≤ R/16) →
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        let err (f : Point n × X → C(Γ,Vec d)) := (model e.1).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => J (f (e,x))) z) - ContinuousLinearMap.id ℝ X
        ‖err f₀‖ ≤ 1/16 ∧ ‖err f₁‖ ≤ 1/16) →
      ∃ g₀ g₁ : Point n → X, ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
      (∀ e ∈ S, g₀ e ∈ ball (0:X) R ∧ J (f₀ (e,g₀ e))=0 ∧
        g₁ e ∈ ball (0:X) R ∧ J (f₁ (e,g₁ e))=0) ∧
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        (J (f₀ (e,z))=0 → z=g₀ e) ∧ (J (f₁ (e,z))=0 → z=g₁ e)) ∧
      ∀ (N : ℕ) (γ : ℝ), 0 ≤ γ → γ ≤ 1 →
        HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (Cg N*a) ∧
        HorizontalHolderBound S (fun e => f₁ (e,g₁ e)-f₀ (e,g₀ e)) N γ (Ch N*a) ∧
        ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ N+1 →
          ‖iteratedFDeriv ℝ j g₀ e‖ ≤ Cg N ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ Cg N := by
  intro B X I J S htr model f₀ f₁ R μ hR hμ hRP hf hc hj
  let V := ball (0:X) (min μ P.threshold)
  have hRV : R < min μ P.threshold := lt_min hμ (lt_of_le_of_lt hRP (half_lt_self P.threshold_pos))
  have hOpen : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hPatch (e : Point n) (he : e ∈ S) (z : X) (hz : z ∈ V) :
      I (e,z) ∈ unitAnnulusGaugeInterior P.threshold := by
    have hz' : max ‖z.1‖ ‖z.2‖ < min μ P.threshold := mem_ball_zero_iff.mp hz
    have hnorm := hz'.trans_le (min_le_right _ _)
    have he' : e.1 ∈ Ioo (3/4:ℝ) (3/2) ∧ e.2 ∈ ball 0 (1/2) := he
    exact ⟨mem_ball_zero_iff.mpr ((le_max_left _ _).trans_lt hnorm),
      mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hnorm),
      ⟨lt_trans (by norm_num) he'.1.1,lt_trans he'.1.2 (by norm_num)⟩,
      ball_subset_ball (by norm_num) he'.2⟩
  have hSolve (N : ℕ) (γ : ℝ) (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
      ∃ g₀ g₁ : Point n → X, ContDiffOn ℝ ∞ g₀ S ∧ ContDiffOn ℝ ∞ g₁ S ∧
      (∀ e ∈ S, g₀ e ∈ ball (0:X) R ∧ J (f₀ (e,g₀ e))=0 ∧
        g₁ e ∈ ball (0:X) R ∧ J (f₁ (e,g₁ e))=0) ∧
      (∀ e ∈ S, ∀ z ∈ closedBall (0:X) R,
        (J (f₀ (e,z))=0 → z=g₀ e) ∧ (J (f₁ (e,z))=0 → z=g₁ e)) ∧
      HorizontalHolderBound S (fun e => g₁ e-g₀ e) N γ (Cg N*a) ∧
      HorizontalHolderBound S (fun e => f₁ (e,g₁ e)-f₀ (e,g₀ e)) N γ (Ch N*a) ∧
      ∀ e ∈ S, ∀ j, 1 ≤ j → j ≤ N+1 →
        ‖iteratedFDeriv ℝ j g₀ e‖ ≤ Cg N ∧ ‖iteratedFDeriv ℝ j g₁ e‖ ≤ Cg N := by
    obtain ⟨u,v,huv,h⟩ := hComp N
    have hm (e : Point n) (he : e ∈ S) (z : X) (hz : z ∈ V) :
        u (e,z) = f₀ (e,z) ∧ v (e,z) = f₁ (e,z) := by
      have hI := hPatch e he z hz
      have hm' := hf e he z (ball_subset_ball (min_le_left _ _) hz) hI
      exact ⟨ContinuousMap.ext (fun θ => ((huv _ hI θ).1).trans (hm' θ).1.symm),
        ContinuousMap.ext (fun θ => ((huv _ hI θ).2).trans (hm' θ).2.symm)⟩
    have hclosed : closedBall (0:X) R ⊆ V := closedBall_subset_ball hRV
    have h₀ : (0:X) ∈ V := mem_ball_self (hR.trans hRV)
    obtain ⟨g₀,g₁,hg₀,hg₁,hr,hu,hg,hh,hOrd⟩ := h hR hRP hγ hγ₁ (by
      intro e he
      simpa only [(hm e he 0 h₀).1,(hm e he 0 h₀).2] using hc e he) (by
      intro e he z hz
      have hN : ∀ᶠ z' in 𝓝 z, z' ∈ V := isOpen_ball.mem_nhds (hclosed hz)
      have h₀' : (fun z' => J (u (e,z'))) =ᶠ[𝓝 z] (fun z' => J (f₀ (e,z'))) :=
        hN.mono fun w hw => congrArg J (hm _ he w hw).1
      have h₁' : (fun z' => J (v (e,z'))) =ᶠ[𝓝 z] (fun z' => J (f₁ (e,z'))) :=
        hN.mono fun w hw => congrArg J (hm _ he w hw).2
      change ‖(model e.1).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => J (u (e,x))) z) - ContinuousLinearMap.id ℝ X‖ ≤ 1/16 ∧
        ‖(model e.1).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fun x => J (v (e,x))) z) - ContinuousLinearMap.id ℝ X‖ ≤ 1/16
      rw [h₀'.fderiv_eq (𝕜 := ℝ), h₁'.fderiv_eq (𝕜 := ℝ)]
      exact hj e he z hz)
    have hgm (e : Point n) (he : e ∈ S) :=
      And.intro (hm e he (g₀ e) (hclosed (ball_subset_closedBall (hr e he).1))).1
        (hm e he (g₁ e) (hclosed (ball_subset_closedBall (hr e he).2.2.1))).2
    refine ⟨g₀,g₁,hg₀,hg₁,?_,?_,hg,hh.congr_of_isOpen hOpen ?_,hOrd⟩
    · intro e he
      simpa only [(hgm e he).1,(hgm e he).2] using hr e he
    · intro e he z hz
      simpa only [(hm e he z (hclosed hz)).1,(hm e he z (hclosed hz)).2] using hu e he z hz
    · intro e he
      exact congrArg₂ (·-·) (hgm e he).2 (hgm e he).1
  obtain ⟨g₀,g₁,hg₀,hg₁,hr,hu,_,_,_⟩ := hSolve 0 0 le_rfl zero_le_one
  refine ⟨g₀,g₁,hg₀,hg₁,hr,hu,?_⟩
  intro N γ hγ hγ₁
  obtain ⟨v₀,v₁,_,_,hv,_,hpar,hheight,hOrd⟩ := hSolve N γ hγ hγ₁
  have heq (e : Point n) (he : e ∈ S) : v₀ e=g₀ e ∧ v₁ e=g₁ e :=
    ⟨(hu e he _ (ball_subset_closedBall (hv e he).1)).1 (hv e he).2.1,
      (hu e he _ (ball_subset_closedBall (hv e he).2.2.1)).2 (hv e he).2.2.2⟩
  refine ⟨hpar.congr_of_isOpen hOpen (fun e he => congrArg₂ (·-·) (heq e he).2 (heq e he).1),
    hheight.congr_of_isOpen hOpen (fun e he => by dsimp only; rw [(heq e he).1,(heq e he).2]),
    ?_⟩
  intro e he j hj hj'
  have h₀ : v₀ =ᶠ[𝓝 e] g₀ := by
    filter_upwards [hOpen.mem_nhds he] with p hp using (heq p hp).1
  have h₁ : v₁ =ᶠ[𝓝 e] g₁ := by
    filter_upwards [hOpen.mem_nhds he] with p hp using (heq p hp).2
  rw [← (h₀.iteratedFDeriv ℝ j).eq_of_nhds, ← (h₁.iteratedFDeriv ℝ j).eq_of_nhds]
  exact hOrd e he j hj hj'

end

end Schauder.Analyticity
