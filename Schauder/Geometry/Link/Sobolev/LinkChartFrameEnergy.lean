import Schauder.Geometry.Link.Sobolev.LinkAllOrderFrameJetChartSourceL2

/-! Intrinsic Sobolev jet norms and finite chart covers. -/

namespace Schauder

open MeasureTheory Bundle Set Metric
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

noncomputable section

variable {l d s : ℕ} {Γ : Set (Vec d)}

/-- Nonnegative change of variables for the induced volume on a link chart. -/
theorem LinkAtlas.setLIntegral_riemannianVolume_param_image
    (A : LinkAtlas l Γ) {i : Fin A.count} {S : Set (Vec l)} (hS : MeasurableSet S)
    (hsub : S ⊆ (A.param i).source) (f : Γ → ℝ≥0∞) :
    ∫⁻ θ in (A.param i) '' S, f θ ∂A.riemannianVolume =
      ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det) *
        f ((A.param i) p) ∂(volume : Measure (Vec l)) := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let b := EuclideanSpace.basisFun (Fin l) ℝ
  have hDiff : ∀ p ∈ S, MDifferentiableAt (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l)) (A.param i) p :=
    fun _ hp => (A.contMDiffAt_param (hsub hp)).mdifferentiableAt (by simp)
  have h := b.toBasis.setLIntegral_riemannianVolume_image_of_injOn
    (I := 𝓘(ℝ, Vec l)) rfl hS ((A.param i).injOn.mono hsub) hDiff f
  change ∫⁻ θ in (A.param i) '' S, f θ ∂TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ = _
  rw [h, b.addHaar_eq_volume]
  apply setLIntegral_congr_fun hS
  intro p hp
  have hGram : Matrix.gram ℝ (fun a => mfderiv (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec l))
      (A.param i) p (b.toBasis a)) = linkChartMetric (A.param i) p := by
    ext a c
    simp only [Matrix.gram_apply, OrthonormalBasis.coe_toBasis, b, EuclideanSpace.basisFun_apply]
    exact A.inducedMetric_chart (hsub hp) a c
  change ENNReal.ofReal (TauCeti.riemannianJacobian (I := 𝓘(ℝ, Vec l))
    b.toBasis (A.param i) p) * f ((A.param i) p) = _
  rw [TauCeti.riemannianJacobian_eq_sqrt_det_gram, hGram]

/-- The squared norm of a represented smooth section is the integral of the
squared norms of its covariant frame components against the induced volume. -/
theorem LinkAtlas.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    ∃ F : (j : Fin (s + 1)) → (Fin j.val → Fin d) → Γ → Vec d,
      (∀ j a, Continuous (F j a)) ∧
      (∀ j a (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
        F j a ((A.param i) p) = linkFrameJet (A.param i) u.val j.val a p) ∧
      ENNReal.ofReal (‖v‖ ^ 2) =
        ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d,
          ∫⁻ θ, ENNReal.ofReal (‖F j a θ‖ ^ 2) ∂A.riemannianVolume := by
  obtain ⟨F, hFcont, hFchart, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_pushforward hsphere u v hv
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  refine ⟨F, hFcont, hFchart, hnorm.trans ?_⟩
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
  let f (θ : Γ) : ℝ := ‖F j a θ‖ ^ 2
  have hf : Continuous f := (hFcont j a).norm.pow 2
  have hf₀ (θ : Γ) : 0 ≤ f θ := sq_nonneg _
  have hfi : Integrable f A.riemannianVolume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  exact (lintegral_allOrderFramePushforward_eq A f hf hf₀ hfi).trans
    (ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hf₀))

/-- The norm of a global smooth jet is controlled by the sum of its covariant
frame energies on the parameter balls of any finite chart cover. -/
theorem LinkAtlas.ofReal_norm_sq_smoothLinkJet_le_sum_chart_ball_energies
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    {k : ℕ} (i : Fin k → Fin A.count) (x : Fin k → Vec l) (r : Fin k → ℝ)
    (hsource : ∀ b, ball (x b) (r b) ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : Γ, ∃ b, θ ∈ A.param (i b) '' ball (x b) (r b)) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤
      ∑ b : Fin k, ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d,
        ∫⁻ p in ball (x b) (r b),
          ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
            ‖linkFrameJet (A.param (i b)) u.val j.val a p‖ ^ 2)
            ∂(volume : Measure (Vec l)) := by
  obtain ⟨F, _, hFchart, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere u v hv
  let U (b : Fin k) : Set Γ := A.param (i b) '' ball (x b) (r b)
  have hU : (⋃ b, U b) = univ :=
    Set.eq_univ_of_forall fun θ => mem_iUnion.mpr (hcover θ)
  let E (b : Fin k) (j : Fin (s + 1)) (a : Fin j.val → Fin d) : ℝ≥0∞ :=
    ∫⁻ p in ball (x b) (r b),
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
        ‖linkFrameJet (A.param (i b)) u.val j.val a p‖ ^ 2)
        ∂(volume : Measure (Vec l))
  have hterm (j : Fin (s + 1)) (a : Fin j.val → Fin d) :
      (∫⁻ θ, ENNReal.ofReal (‖F j a θ‖ ^ 2) ∂A.riemannianVolume) ≤ ∑ b, E b j a := by
    let f (θ : Γ) : ℝ≥0∞ := ENNReal.ofReal (‖F j a θ‖ ^ 2)
    change (∫⁻ θ, f θ ∂A.riemannianVolume) ≤ _
    calc
      _ = ∫⁻ θ in ⋃ b, U b, f θ ∂A.riemannianVolume := by
        rw [hU, Measure.restrict_univ]
      _ ≤ ∑' b : Fin k, ∫⁻ θ in U b, f θ ∂A.riemannianVolume := lintegral_iUnion_le U f
      _ = _ := by
        rw [tsum_fintype]
        refine Finset.sum_congr rfl fun b _ => ?_
        change ∫⁻ θ in (A.param (i b)) '' ball (x b) (r b), f θ ∂A.riemannianVolume = _
        rw [A.setLIntegral_riemannianVolume_param_image isOpen_ball.measurableSet (hsource b)]
        apply setLIntegral_congr_fun isOpen_ball.measurableSet
        intro p hp
        dsimp only [f]
        rw [hFchart j a (i b) p (hsource b hp), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  rw [hnorm]
  change _ ≤ ∑ b, ∑ j, ∑ a, E b j a
  calc
    _ ≤ ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d, ∑ b, E b j a :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hterm j a
    _ = ∑ j : Fin (s + 1), ∑ b : Fin k, ∑ a : Fin j.val → Fin d, E b j a :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm


/-- The covariant frame energy on any measurable part of a chart is bounded
by the squared norm of the represented global smooth jet. -/
theorem LinkAtlas.sum_chart_frame_energies_le_ofReal_norm_sq_smoothLinkJet
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (i : Fin A.count) {S : Set (Vec l)} (hS : MeasurableSet S)
    (hsource : S ⊆ (A.param i).source) :
    (∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin d, ∫⁻ p in S,
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
        ‖linkFrameJet (A.param i) u.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec l))) ≤
      ENNReal.ofReal (‖v‖ ^ 2) := by
  obtain ⟨F, _, hFchart, hnorm⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere u v hv
  rw [hnorm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
  let f (θ : Γ) : ℝ≥0∞ := ENNReal.ofReal (‖F j a θ‖ ^ 2)
  calc
    _ = ∫⁻ θ in (A.param i) '' S, f θ ∂A.riemannianVolume := by
      rw [A.setLIntegral_riemannianVolume_param_image hS hsource]
      apply setLIntegral_congr_fun hS
      intro p hp
      dsimp only [f]
      rw [hFchart j a i p (hsource hp), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ∫⁻ θ, f θ ∂A.riemannianVolume :=
      lintegral_mono' (Measure.restrict_le_self) le_rfl

end

end Schauder
