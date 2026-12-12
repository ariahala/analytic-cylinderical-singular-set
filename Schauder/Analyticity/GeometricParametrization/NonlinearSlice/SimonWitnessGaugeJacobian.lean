import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeQuantitativeBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeUniformDerivative
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessGaugeMatchedComparison

/-! # The uniform gauge Jacobian on the horizontal Simon witness -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff NNReal Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 4200000 in
/-- The two moments of the actual horizontal witness are differentiable
on one trial ball, and their Jacobian is uniformly close to the model.
The same physical height supplies the higher Hölder comparison and the
normal displacement entering the moments. The error tolerance, trial
radius, and witness threshold are fixed before the center and scale. -/
theorem SimonLinkFamilyAgreement.exists_unitAnnulusGaugeMomentDerivative_close_to_model
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hmin : is_minimal_spherical_link A) (hk : 2 ≤ k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
    {α : ℝ≥0} (C₀ : AnnularChartCover A) (hα : α ≤ 1)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C₀ α)
    (hv₀ : holderHeightSection C₀ (V 0) = 0)
    (hV : HasFDerivAt V (linkDegreeOneHolderInclusion C₀ hsphere k hα) 0)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (holderHeightSection C₀ (V z.1)) i z.2).val)
        (U ×ˢ (A.param i).source))
    (hT : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        linkPolarNormalTransportAt (holderHeightSection C₀ (V z.1)) (A.param i z.2))
        (U ×ˢ (A.param i).source))
    (ζ : ℝ) (hζ : 0 < ζ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
    let C := annularChartCover A
    let v := fun a => holderHeightSection C₀ (V a)
    let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
    let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
    ∃ (D : AnnularChartCover A) (G : Fin D.count → Set (ℝ × Vec l × Vec n))
      (B : ℕ → ℝ) (μ η ε₀ : ℝ),
      (∀ j, IsOpen (G j)) ∧ (∀ j, unitAnnulusClosedChartCore D j (1 / 2) 2 1 ⊆ G j) ∧
      (∀ N, 0 ≤ B N) ∧ 0 < μ ∧ 0 < η ∧ 0 < ε₀ ∧ ball 0 μ ⊆ U ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n))
        (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ →
        ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
          ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h μ) ∧
            IsHorizontalSimonPatch A (linkDirection (v (b y).val)) (fderiv ℝ Φ y)
              (Φ y, y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k + n) (weight M).support)
              ρ (bound 2 (1 / 2) * ε * ρ ^ σ) h ∧
            HorizontalSimonHolderComparison C h (fderiv ℝ Φ y) (linkDirection (v (b y).val))
              B (ε * ρ ^ σ) ∧
            (∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
              ∀ t ∈ ball (0 : Trial) μ, ∃! z : UnitAnnulusPhysicalRoot Γ,
                z ∈ ball (unitAnnulusPhysicalModel x) η ∧
                  UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 x z) ∧
            ∀ r ∈ Icc (1 / 2 : ℝ) 2, ∀ Y ∈ closedBall (0 : Vec n) 1,
              ∃ (f : Trial → C(Γ, Vec d)) (df : Trial → C(Γ, Trial →L[ℝ] Vec d)),
                (∀ t ∈ ball (0 : Trial) μ, ∀ θ : Γ,
                  ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, Y)) η,
                    UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 (r, θ, Y) z → f t θ = z.2.2) ∧
                ∀ t ∈ ball (0 : Trial) μ,
                  let dM := (unitAnnulusGaugeMoments A hsphere k).comp
                    ((linkContinuousJetL A).comp (continuousMapPointwiseLinear (df t)))
                  HasFDerivAt (fun a => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f a)))
                    dM t ∧ ‖dM - unitAnnulusGaugeModelL A hsphere k r‖ ≤ ‖linkContinuousJetL A‖ * ζ ∧
                  ∀ a : Trial, ∃ w : SmoothNormalSection A,
                    satisfies_link_eigen_equation A ((k : ℝ) - 1) w ∧
                    normalizedLinkParameter A k w a.2 ∧
                    ∀ θ : Γ, ‖df t θ a -
                      (-(linkTranslationSection A hsphere a.1).val θ - r • w.val θ).val‖ ≤ ζ * ‖a‖ := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
  let v := fun a => holderHeightSection C₀ (V a)
  let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
  let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
  have hModel (θ : Γ) : Θ (0, θ) = θ.val ∧ T (0, θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [show v 0 = 0 from hv₀]
    exact ⟨by simp [linkDirection, hsphere θ], linkPolarNormalTransportAt_zero hsphere θ⟩
  have hVelocity (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source)
      (a : ↥(linkDegreeOneSubspace A k)) :
      (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) ∈
        sphericalNormalFiber Γ (A.param i p) := by
    obtain ⟨w, _, _, hEq⟩ :=
      exists_smoothModelLinkVelocity_for_unitAnnulusGaugeModelTrialNormalL C₀ hsphere k hα V hv₀ hV
        hU h0 hΘ ((0 : Vec d), a)
    have h := hEq i p hp 1
    rw [unitAnnulusGaugeModelTrialNormalL_apply] at h
    change -(sphericalNormalFiber Γ (A.param i p)).starProjection (0 : Vec d) -
        (1 : ℝ) • (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) =
      (-(linkTranslationSection A hsphere (0 : Vec d)).val (A.param i p) -
        (1 : ℝ) • w.val (A.param i p)).val at h
    have hzero : (linkTranslationSection A hsphere (0 : Vec d)).val (A.param i p) = 0 := by
      apply Subtype.ext
      change (sphericalNormalFiber Γ (A.param i p)).starProjection 0 = 0
      exact map_zero _
    have hValue : (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) =
        (w.val (A.param i p)).val := by
      simpa only [hzero, map_zero, neg_zero, one_smul, zero_sub, Submodule.coe_neg, neg_inj] using h
    rw [hValue]
    exact (w.val (A.param i p)).property
  obtain ⟨D, G, hG, hCore, hComparison⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalHolderComparison_with_gaugeMoments_hasFDerivAt
      chart n hsphere K hK bound
  obtain ⟨δ, η, hδ, hη, hUniform⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersection_normalDerivative_close D hsphere (1 / 2) 2 1
      (by norm_num) Θ T hU h0 hΘ hT hModel hVelocity G hG hCore ζ hζ
  obtain ⟨B, μ, _, ε₀, hB, hμ, hμδ, _, hε₀, hUball, hWitness⟩ :=
    hComparison U hU h0 v hv₀ hΘ hT δ hδ
  have hTrial : ball (0 : Trial) μ ⊆ ball 0 δ := ball_subset_ball hμδ
  refine ⟨D, G, B, μ, η, ε₀, hG, hCore, hB, hμ, hη, hε₀, hUball, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨_, _, h, _, hhD, hPatch, hHolder, _, _⟩ :=
    hWitness σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨hRoots, hMatch⟩ := hUniform h (fun j => (hhD j).mono hμδ)
  refine ⟨h, hhD, hPatch, hHolder, fun x hx t ht => hRoots x hx t (hTrial ht), ?_⟩
  intro r hr Y hY
  obtain ⟨F, hF, hSmooth, hNear⟩ := hMatch r hr Y hY
  let S := ball (0 : Trial) μ
  have hS : IsOpen S := isOpen_ball
  obtain ⟨f, df, hf, hDeriv⟩ :=
    Schauder.Analyticity.exists_unitAnnulusGaugeMoments_hasFDerivAt A hsphere k hS F
      (fun t ht θ => hSmooth t (hTrial ht) θ)
  refine ⟨f, df, fun t ht θ z hz hZ => (hf t ht θ).1.trans (hF t (hTrial ht) θ z hz hZ), ?_⟩
  intro t ht
  have hPointwise (a : Trial) : ∃ w : SmoothNormalSection A,
      satisfies_link_eigen_equation A ((k : ℝ) - 1) w ∧ normalizedLinkParameter A k w a.2 ∧
      ∀ θ : Γ, ‖df t θ a - (-(linkTranslationSection A hsphere a.1).val θ - r • w.val θ).val‖
        ≤ ζ * ‖a‖ := by
    obtain ⟨w, hEig, hw, hEq⟩ :=
      exists_smoothModelLinkVelocity_for_unitAnnulusGaugeModelTrialNormalL C₀ hsphere k hα V hv₀ hV
        hU h0 hΘ a
    refine ⟨w, hEig, hw, ?_⟩
    intro θ
    obtain ⟨i, p, hp, hpθ, hi⟩ := hNear t (hTrial ht) θ
    have hpt : ‖(fderiv ℝ (fun b : Trial => F (b, θ)) t -
        unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p)) a‖ ≤
        ζ * ‖a‖ := (ContinuousLinearMap.le_opNorm _ a).trans
          (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    have hModelAt : unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p) a =
        (-(linkTranslationSection A hsphere a.1).val (A.param i p) - r • w.val (A.param i p)).val :=
      hEq i p hp r
    rw [← (hf t ht θ).2, _root_.sub_apply, hModelAt, hpθ] at hpt
    exact hpt
  exact ⟨hDeriv t ht, norm_unitAnnulusGaugeMomentDerivative_sub_model_le A hmin hsphere hk r
    (df t) hζ.le hPointwise, hPointwise⟩

end Schauder.Analyticity
