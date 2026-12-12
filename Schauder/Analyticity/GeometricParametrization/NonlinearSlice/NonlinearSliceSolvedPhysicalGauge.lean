import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularOverlap
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentTrialMargin

/-! # Physical uniqueness of the witness endpoint of the moment solve -/

namespace Schauder.Analyticity

open Metric Set

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ]

/-- The preconditioned moment map is injective on the entire closed trial
ball. The derivative estimate also forces differentiability there. -/
private theorem gauge_injOn_of_derivative_margin {X Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (M : X → Z) (L : X ≃L[ℝ] Z) {R : ℝ}
    (hD : ∀ x ∈ closedBall (0 : X) R,
      ‖L.symm.toContinuousLinearMap.comp (fderiv ℝ M x) - ContinuousLinearMap.id ℝ X‖ ≤ 1/16) :
    InjOn M (closedBall 0 R) := by
  intro x hx y hy heq
  rcases subsingleton_or_nontrivial X with _ | _
  · exact Subsingleton.elim _ _
  have hDiff (z : X) (hz : z ∈ closedBall (0 : X) R) : DifferentiableAt ℝ M z := by
    by_contra h
    have h := hD z hz
    rw [fderiv_zero_of_not_differentiableAt ‹¬ DifferentiableAt ℝ M z›,
      ContinuousLinearMap.comp_zero,zero_sub,norm_neg,ContinuousLinearMap.norm_id] at h
    norm_num at h
  have hDeriv (z : X) (hz : z ∈ closedBall (0 : X) R) :
      HasFDerivWithinAt (fun z => L.symm (M z))
        (L.symm.toContinuousLinearMap.comp (fderiv ℝ M z)) (closedBall 0 R) z :=
    (L.symm.toContinuousLinearMap.hasFDerivAt.comp z (hDiff z hz).hasFDerivAt).hasFDerivWithinAt
  have h := (convex_closedBall (0 : X) R).norm_image_sub_le_of_norm_hasFDerivWithin_le'
    hDeriv hD hx hy
  simp only [heq,sub_self,zero_sub,ContinuousLinearMap.id_apply,norm_neg] at h
  exact (sub_eq_zero.mp (norm_eq_zero.mp (by linarith only [h,norm_nonneg (y-x)]))).symm

/-- The witness endpoint normals selected by the moving intersection atlas
carry the physical uniqueness of the lower moment solve. Its trial radius is
unchanged, and the target root may use the larger atlas tolerance. -/
theorem UnitAnnulusGaugeEndpointFields.isSolvedPhysicalGaugeAt
    {A : LinkAtlas l Γ} (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {u₀ u₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    (F : UnitAnnulusGaugeEndpointFields P u₀ u₁ a)
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₀ P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₁ P.threshold)
    (hR : 0 < R) (hRP : R < P.threshold) (hη : η ≤ P.tolerance)
    {e : Point n} (he : e ∈ unitAnnulusNormalizedBase n)
    {g : Vec d × ↥(linkDegreeOneSubspace A k)} {v : C(Γ, Vec d)}
    (hg : g ∈ ball 0 R)
    (hzero : unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A v) = 0)
    (hroot : ∀ θ : Γ, v θ = (F.root 1 g.1 g.2 (e.1,θ,e.2)).2.2)
    {f : Vec d × ↥(linkDegreeOneSubspace A k) → C(Γ, Vec d)}
    (hf : IsPhysicalGaugeComparisonField A hsphere k hl hcone Θ T u₁ R η e f) :
    IsSolvedPhysicalGaugeAt A hsphere k Θ T u₁ R η P.tolerance e g v := by
  let X := Vec d × ↥(linkDegreeOneSubspace A k)
  let J := (unitAnnulusGaugeMoments A hsphere k).comp (linkContinuousJetL A)
  let L := unitAnnulusGaugeModelEquiv A hsphere k (max (3/4) e.1)
    (linkTranslationJetLinear_injective_of_minimalConeLink A hl hcone hsphere)
    ((by norm_num : 0 < (3/4 : ℝ)).trans_le (le_max_left _ _))
  have ht₁ : (1 : ℝ) ∈ Ioo (-1 : ℝ) 2 := ⟨by norm_num,by norm_num⟩
  have hu₁ : (fun p => (1-(1 : ℝ)) • u₀ p + (1 : ℝ) • u₁ p) = u₁ := by
    funext p
    simp
  have hcore (θ : Γ) : (e.1,θ,e.2) ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    ⟨⟨(by norm_num : (1/2 : ℝ) ≤ 3/4).trans he.1.1.le,he.1.2.le.trans (by norm_num)⟩,
      mem_univ _,closedBall_subset_closedBall (by norm_num : (1/2 : ℝ) ≤ 1)
        (ball_subset_closedBall he.2)⟩
  have h2R : closedBall (0 : X) R ⊆ ball 0 (2*R) :=
    closedBall_subset_ball (by linarith only [hR])
  have hUnique (t : X) (ht : t ∈ closedBall (0 : X) R) (θ : Γ) :
      ∃! z : UnitAnnulusPhysicalRoot Γ,
        z ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) P.tolerance ∧
          UnitAnnulusPhysicalIsRoot Θ T u₁ t.1 t.2 (e.1,θ,e.2) z := by
    have hsmall := (mem_closedBall_zero_iff.mp ht).trans_lt hRP
    simpa only [hu₁] using P.root u₀ u₁ hP 1 ht₁ _ (hcore θ) t.1 t.2
      ((norm_fst_le t).trans_lt hsmall) ((norm_snd_le t).trans_lt hsmall)
  have hmatch (t : X) (ht : t ∈ closedBall (0 : X) R) (θ : Γ)
      (z : UnitAnnulusPhysicalRoot Γ) (hz : z ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) P.tolerance)
      (hr : UnitAnnulusPhysicalIsRoot Θ T u₁ t.1 t.2 (e.1,θ,e.2) z) : f t θ = z.2.2 := by
    obtain ⟨⟨w,hw,hrw⟩,hval⟩ := hf.1 t (h2R ht) θ
    have heq := (hUnique t ht θ).unique ⟨ball_subset_ball hη hw,hrw⟩ ⟨hz,hr⟩
    exact (hval w hw hrw).trans (congrArg (fun q : UnitAnnulusPhysicalRoot Γ => q.2.2) heq)
  have hfg : f g = v := by
    apply ContinuousMap.ext
    intro θ
    have hsmall := (mem_ball_zero_iff.mp hg).trans hRP
    obtain ⟨hz,hr⟩ := F.isRoot 1 ht₁ _ (hcore θ) g.1 g.2
      ((norm_fst_le g).trans_lt hsmall) ((norm_snd_le g).trans_lt hsmall)
    rw [hu₁] at hr
    exact (hmatch g (ball_subset_closedBall hg) θ _ hz hr).trans (hroot θ).symm
  have hzero' : J (f g) = 0 := hfg ▸ hzero
  refine ⟨norm_gaugeZero_le_trialMargin (fun z => J (f z)) L hg hzero' hf.2.1
    (fun t ht => hf.2.2 t (ball_subset_closedBall ht)),hzero,?_,?_⟩
  · intro θ
    obtain ⟨⟨z,hz,hr⟩,hval⟩ := hf.1 g (h2R (ball_subset_closedBall hg)) θ
    have hv : v θ = z.2.2 := hfg ▸ hval z hz hr
    exact ⟨z.1,z.2.1,hv ▸ hz,hv ▸ hr⟩
  · intro t ht w hw hwzero
    have hfw : f t = w := by
      apply ContinuousMap.ext
      intro θ
      obtain ⟨s,ω,hnear,hr⟩ := hw θ
      exact hmatch t ht θ (s,ω,w θ) hnear hr
    have htzero : J (f t) = 0 := hfw ▸ hwzero
    have heq := gauge_injOn_of_derivative_margin (fun z => J (f z)) L hf.2.2 ht
      (ball_subset_closedBall hg) (htzero.trans hzero'.symm)
    exact ⟨heq,hfw.symm.trans ((congrArg f heq).trans hfg)⟩

/-- The normalized comparison and its endpoint identities give pointwise
physical uniqueness for the very same witness fields on the whole annulus. -/
theorem UnitAnnulusGaugeEndpointFields.isSolvedPhysicalGaugeOn_witness
    {A : LinkAtlas l Γ} (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) {C : AnnularChartCover A}
    {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
    {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
    {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}
    {P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H}
    {u₀ u₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {a R η : ℝ}
    {Cg Ch : ℕ → ℝ} {g₀ g₁ : Point n → Vec d × ↥(linkDegreeOneSubspace A k)}
    {v₀ v₁ : Point n → C(Γ, Vec d)}
    (F : UnitAnnulusGaugeEndpointFields P u₀ u₁ a)
    (hP : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₀ P.threshold ∧
      UnitAnnulusHorizontalChartSmall A (C.index j) (G j) u₁ P.threshold)
    (hR : 0 < R) (hRP : R < P.threshold) (hη : η ≤ P.tolerance)
    (hdata : HasPhysicalGaugeComparisonData A hsphere k hl hcone Θ T u₁ R η)
    (hpair : IsNormalizedAngularSlicePair A hsphere k Θ T u₀ u₁ a Cg Ch R g₀ g₁ v₀ v₁)
    (hroots : ∀ e ∈ unitAnnulusNormalizedBase n, ∀ θ : Γ,
      v₁ e θ = (F.root 1 (g₁ e).1 (g₁ e).2 (e.1,θ,e.2)).2.2) :
    ∀ e ∈ unitAnnulusNormalizedBase n,
      IsSolvedPhysicalGaugeAt A hsphere k Θ T u₁ R η P.tolerance e (g₁ e) (v₁ e) := by
  intro e he
  obtain ⟨_,hg,_,q,_,_,_,hn,_,hq⟩ := hpair.2.2.2.2.1 e he
  obtain ⟨f,hf⟩ := hdata e he
  exact F.isSolvedPhysicalGaugeAt hsphere k hl hcone hP hR hRP hη he hg (hn ▸ hq.2)
    (hroots e he) hf

end

end Schauder.Analyticity
