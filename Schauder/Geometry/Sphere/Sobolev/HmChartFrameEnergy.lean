import Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy

/-! Localized frame energies for the represented tangent jet of the sphere. -/

namespace Schauder

open MeasureTheory Bundle Set Metric
open scoped BigOperators ContDiff ENNReal InnerProductSpace Manifold

open private sum_sq_hmTangentFrameJet_eq_integral
  from Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm

noncomputable section

variable {s : ℕ}

/-- The weighted square sum of the sphere jets is the sum of the intrinsic
integrals of the squared frame components. -/
theorem LinkAtlas.exists_norm_sq_hmSmoothTangentJet_eq_lintegral_riemannianVolume
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p) :
    ∃ F : (j : Fin (s + 1)) → (Fin j.val → Fin 3) → hmSphere → Vec 3,
      (∀ j a, Continuous (F j a)) ∧
      (∀ j a (i : Fin A.count) (p : Vec 2), p ∈ (A.param i).source →
        F j a ((A.param i) p) = hmTangentFrameJet (A.param i) u j.val a p) ∧
      ENNReal.ofReal (‖v‖ ^ 2) =
        ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin 3,
          ∫⁻ θ, ENNReal.ofReal (‖F j a θ‖ ^ 2) ∂A.riemannianVolume := by
  choose F hF hchart using fun (j : Fin (s + 1)) (a : Fin j.val → Fin 3) =>
    A.exists_continuous_hmTangentFrameJet u htan hsmooth j.val a
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace hmSphere := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec 2)) (n := ∞) (F := Vec 2)
    (V := fun θ : hmSphere => TangentSpace (𝓘(ℝ, Vec 2)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec 2)) hmSphere)
    infer_instance
  refine ⟨F, hF, hchart, ?_⟩
  rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  have hcond (j : Fin (s + 1)) (i : Fin A.count) :
      (0 : ℝ) ≤ ∑ a : Fin j.val → Fin 3, ‖v ⟨j, i, a⟩‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => Finset.sum_nonneg fun i _ => hcond j i)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_comm, ENNReal.ofReal_sum_of_nonneg
    (fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg ‖v ⟨j, i, a⟩‖)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_sq_hmTangentFrameJet_eq_integral A u v hv j a (F j a) (hF j a) (hchart j a)]
  have hfi : Integrable (fun θ => ‖F j a θ‖ ^ 2) A.riemannianVolume :=
    ((hF j a).norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall fun θ => sq_nonneg _)

/-- The norm of a global smooth jet is controlled by the sum of its covariant
frame energies on the parameter balls of any finite chart cover. -/
theorem LinkAtlas.ofReal_norm_sq_hmSmoothTangentJet_le_sum_chart_ball_energies
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p)
    {k : ℕ} (i : Fin k → Fin A.count) (x : Fin k → Vec 2) (r : Fin k → ℝ)
    (hsource : ∀ b, ball (x b) (r b) ⊆ (A.param (i b)).source)
    (hcover : ∀ θ : hmSphere, ∃ b, θ ∈ A.param (i b) '' ball (x b) (r b)) :
    ENNReal.ofReal (‖v‖ ^ 2) ≤
      ∑ b : Fin k, ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin 3,
        ∫⁻ p in ball (x b) (r b),
          ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
            ‖hmTangentFrameJet (A.param (i b)) u j.val a p‖ ^ 2)
            ∂(volume : Measure (Vec 2)) := by
  obtain ⟨F, _, hFchart, hnorm⟩ :=
    A.exists_norm_sq_hmSmoothTangentJet_eq_lintegral_riemannianVolume u htan hsmooth v hv
  let U (b : Fin k) : Set hmSphere := A.param (i b) '' ball (x b) (r b)
  have hU : (⋃ b, U b) = univ :=
    Set.eq_univ_of_forall fun θ => mem_iUnion.mpr (hcover θ)
  let E (b : Fin k) (j : Fin (s + 1)) (a : Fin j.val → Fin 3) : ℝ≥0∞ :=
    ∫⁻ p in ball (x b) (r b),
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
        ‖hmTangentFrameJet (A.param (i b)) u j.val a p‖ ^ 2)
        ∂(volume : Measure (Vec 2))
  have hterm (j : Fin (s + 1)) (a : Fin j.val → Fin 3) :
      (∫⁻ θ, ENNReal.ofReal (‖F j a θ‖ ^ 2) ∂A.riemannianVolume) ≤ ∑ b, E b j a := by
    let f (θ : hmSphere) : ℝ≥0∞ := ENNReal.ofReal (‖F j a θ‖ ^ 2)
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
    _ ≤ ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin 3, ∑ b, E b j a :=
      Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => hterm j a
    _ = ∑ j : Fin (s + 1), ∑ b : Fin k, ∑ a : Fin j.val → Fin 3, E b j a :=
      Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = _ := Finset.sum_comm


/-- The covariant frame energy on any measurable part of a chart is bounded
by the squared norm of the represented global smooth jet. -/
theorem LinkAtlas.sum_hmChart_frame_energies_le_ofReal_norm_sq_hmSmoothTangentJet
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p)
    (i : Fin A.count) {S : Set (Vec 2)} (hS : MeasurableSet S)
    (hsource : S ⊆ (A.param i).source) :
    (∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin 3, ∫⁻ p in S,
      ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
        ‖hmTangentFrameJet (A.param i) u j.val a p‖ ^ 2) ∂(volume : Measure (Vec 2))) ≤
      ENNReal.ofReal (‖v‖ ^ 2) := by
  obtain ⟨F, _, hFchart, hnorm⟩ :=
    A.exists_norm_sq_hmSmoothTangentJet_eq_lintegral_riemannianVolume u htan hsmooth v hv
  rw [hnorm]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun a _ => ?_
  let f (θ : hmSphere) : ℝ≥0∞ := ENNReal.ofReal (‖F j a θ‖ ^ 2)
  calc
    _ = ∫⁻ θ in (A.param i) '' S, f θ ∂A.riemannianVolume := by
      rw [A.setLIntegral_riemannianVolume_param_image hS hsource]
      apply setLIntegral_congr_fun hS
      intro p hp
      dsimp only [f]
      rw [hFchart j a i p (hsource hp), ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
    _ ≤ ∫⁻ θ, f θ ∂A.riemannianVolume :=
      lintegral_mono' (Measure.restrict_le_self) le_rfl

/-- A finite chart cover counts each local energy at most once per ball. -/
theorem LinkAtlas.sum_hmChart_ball_energies_le_card_mul_ofReal_norm_sq_hmSmoothTangentJet
    (A : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet A u t p)
    {k : ℕ} (i : Fin k → Fin A.count) (x : Fin k → Vec 2) (r : Fin k → ℝ)
    (hsource : ∀ b, ball (x b) (r b) ⊆ (A.param (i b)).source) :
    (∑ b : Fin k, ∑ j : Fin (s + 1), ∑ a : Fin j.val → Fin 3,
      ∫⁻ p in ball (x b) (r b),
        ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param (i b)) p).det *
          ‖hmTangentFrameJet (A.param (i b)) u j.val a p‖ ^ 2)
          ∂(volume : Measure (Vec 2))) ≤
      (k : ℝ≥0∞) * ENNReal.ofReal (‖v‖ ^ 2) := by
  calc
    _ ≤ ∑ _b : Fin k, ENNReal.ofReal (‖v‖ ^ 2) :=
      Finset.sum_le_sum fun b _ =>
        A.sum_hmChart_frame_energies_le_ofReal_norm_sq_hmSmoothTangentJet
          u htan hsmooth v hv (i b) isOpen_ball.measurableSet (hsource b)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

end

end Schauder
