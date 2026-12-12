import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartPairing
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventDistribution
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection

/-! Testing smooth Jacobi data in a precompact chart. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem integral_linkJacobi_smooth_chart_test
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (Ω : Opens (Vec l)) (hc : IsCompact (closure (Ω : Set (Vec l))))
    (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
    (shift κ : ℝ) (U V W Z : SmoothNormalSection A)
    (hV : ∀ (k : Fin A.count) (p : (A.param k).source), (V.val (A.param k p.val)).val =
      shift • (U.val (A.param k p.val)).val - linkJacobiAt A U k p)
    (hZ : ∀ (k : Fin A.count) (p : (A.param k).source), (Z.val (A.param k p.val)).val =
      shift • (W.val (A.param k p.val)).val - linkJacobiAt A W k p)
    (j : Fin d) (φ : 𝓓(Ω, ℝ))
    (hpair : ∀ Y : SmoothNormalSection A,
      ⟪smoothLinkSobolev A hsphere 0 Y, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
        ∫ p in Ω, Real.sqrt (linkChartMetric (A.param i) p).det *
          ⟪(Y.val (A.param i p)).val, φ p • EuclideanSpace.single j 1⟫_ℝ) :
    let D (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
    let f (p : Vec l) := (U.val (A.param i p)).val
    let g (p : Vec l) := (V.val (A.param i p)).val
    Distribution.ofFun Ω (fun p => ((D p * (κ * f p j - g p j) : ℝ) : ℂ)) volume ⊤ φ =
      ((κ * ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
        ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 Z⟫_ℝ : ℝ) : ℂ) := by
  intro D f g
  let ψ (p : Vec l) : Vec d := φ p • EuclideanSpace.single j 1
  have hf : ContinuousOn f (closure (Ω : Set (Vec l))) := (U.property i 0).continuousOn.mono hsource
  have hg : ContinuousOn g (closure (Ω : Set (Vec l))) := (V.property i 0).continuousOn.mono hsource
  have hD : ContinuousOn D (closure (Ω : Set (Vec l))) :=
    (A.continuousOn_chartDensity i).mono hsource
  have hψ : Continuous ψ := φ.continuous.smul continuous_const
  have hcF : ContinuousOn (fun p => f p j) (closure (Ω : Set (Vec l))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hf
  have hcG : ContinuousOn (fun p => g p j) (closure (Ω : Set (Vec l))) :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp_continuousOn hg
  have hDG : ContinuousOn (fun p => D p * (κ * f p j - g p j)) Ω :=
    (hD.mul ((hcF.const_mul κ).sub hcG)).mono subset_closure
  have hi : LocallyIntegrableOn (fun p => ((D p * (κ * f p j - g p j) : ℝ) : ℂ)) Ω volume :=
    (Complex.continuous_ofReal.comp_continuousOn hDG).locallyIntegrableOn Ω.isOpen.measurableSet
  rw [Distribution.ofFun_apply hi,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Vec l)))
      (fun p hp => by change φ p • _ = 0; simp [φ.zero_on_compl hp])]
  have hform := A.integral_inner_shiftedJacobi_eq hsphere shift U W V Z hV hZ
  rw [← inner_smoothLinkSobolev_zero A hsphere V W,
    ← inner_smoothLinkSobolev_zero A hsphere U Z] at hform
  have hfi : IntegrableOn (fun p => D p * ⟪f p, ψ p⟫_ℝ) Ω volume :=
    ((hD.mul (hf.inner hψ.continuousOn)).integrableOn_compact hc).mono_set subset_closure
  have hgi : IntegrableOn (fun p => D p * ⟪g p, ψ p⟫_ℝ) Ω volume :=
    ((hD.mul (hg.inner hψ.continuousOn)).integrableOn_compact hc).mono_set subset_closure
  have hcast (p : Vec l) :
      φ p • ((D p * (κ * f p j - g p j) : ℝ) : ℂ) =
        ((φ p * (D p * (κ * f p j - g p j)) : ℝ) : ℂ) := by simp
  simp_rw [hcast]
  rw [integral_complex_ofReal]
  apply congrArg Complex.ofReal
  change _ = κ * ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
    ⟪(smoothLinkSobolev A hsphere 0 U).val, (smoothLinkSobolev A hsphere 0 Z).val⟫_ℝ
  rw [← hform]
  change _ = κ * ⟪smoothLinkSobolev A hsphere 0 U, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
    ⟪smoothLinkSobolev A hsphere 0 V, smoothLinkSobolev A hsphere 0 W⟫_ℝ
  rw [hpair U, hpair V, ← integral_const_mul, ← integral_sub (hfi.const_mul κ) hgi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change φ p * (D p * (κ * f p j - g p j)) =
      κ * (D p * ⟪f p, φ p • EuclideanSpace.single j 1⟫_ℝ) -
        D p * ⟪g p, φ p • EuclideanSpace.single j 1⟫_ℝ
    simp [real_inner_smul_right, EuclideanSpace.inner_single_right] <;> ring

end Schauder
