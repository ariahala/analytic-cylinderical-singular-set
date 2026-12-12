import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support

/-! # Uniqueness of a continuous normal field from intrinsic link pairings -/

namespace Schauder.Analyticity

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Smooth normal tests determine a continuous normal field on a compact regular link. -/
theorem eq_normalFields_of_integral_tests (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (V W : C(Γ, Vec d))
    (hVN : ∀ θ, V θ ∈ sphericalNormalFiber Γ θ)
    (hWN : ∀ θ, W θ ∈ sphericalNormalFiber Γ θ)
    (htest : ∀ u : SmoothNormalSection A,
      (∫ θ, ⟪V θ, (u.val θ).val⟫_ℝ ∂A.riemannianVolume) =
        ∫ θ, ⟪W θ, (u.val θ).val⟫_ℝ ∂A.riemannianVolume) :
    V = W := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l) (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let _ : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  let _ : Measure.IsOpenPosMeasure A.riemannianVolume := by
    change Measure.IsOpenPosMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hz (a : Vec d) (θ : Γ) : ⟪V θ - W θ, a⟫_ℝ = 0 := by
    let f (x : Γ) := ⟪V x - W x, a⟫_ℝ
    have hf : Continuous f := (V.continuous.sub W.continuous).inner continuous_const
    have hae : ∀ᵐ x ∂A.riemannianVolume, f x = 0 := by
      apply ae_eq_zero_of_integral_contMDiff_smul_eq_zero (𝓘(ℝ, Vec l)) hf.locallyIntegrable
      intro g hg _
      let T := linkTranslationSection A hsphere a
      let U : SmoothNormalSection A := ⟨fun x => g x • T.val x, by
        intro i m
        have hG : ContDiffOn ℝ m (fun q => g (A.param i q)) (A.param i).source := by
          intro q hq
          have hp := hg.contMDiffAt.comp q (A.contMDiffAt_param hq)
          exact ((contDiffAt_infty.mp hp.contDiffAt) m).contDiffWithinAt
        exact hG.smul (T.property i m)⟩
      have hU := (SmoothNormalSection.contMDiff_ambient A U).continuous
      have hV : Integrable (fun x => ⟪V x, (U.val x).val⟫_ℝ) A.riemannianVolume :=
        (V.continuous.inner hU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hW : Integrable (fun x => ⟪W x, (U.val x).val⟫_ℝ) A.riemannianVolume :=
        (W.continuous.inner hU).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      calc
        (∫ x, g x • f x ∂A.riemannianVolume) =
            ∫ x, (⟪V x, (U.val x).val⟫_ℝ - ⟪W x, (U.val x).val⟫_ℝ) ∂A.riemannianVolume := by
          apply integral_congr_ae
          apply Filter.Eventually.of_forall
          intro x
          let S := sphericalNormalFiber Γ x
          have hx : V x - W x ∈ S := S.sub_mem (hVN x) (hWN x)
          change g x * f x = ⟪V x, g x • S.starProjection a⟫_ℝ -
            ⟪W x, g x • S.starProjection a⟫_ℝ
          rw [← inner_sub_left, real_inner_smul_right, ← S.inner_starProjection_left_eq_right,
            S.starProjection_eq_self_iff.mpr hx]
        _ = 0 := by rw [integral_sub hV hW, htest U, sub_self]
    exact congrFun (Measure.eq_of_ae_eq hae hf continuous_const) θ
  apply ContinuousMap.ext
  intro θ
  have h := hz (V θ - W θ) θ
  rw [real_inner_self_eq_norm_sq] at h
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h))

end Schauder.Analyticity
