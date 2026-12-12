import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTest
import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison
import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity

/-! An order-zero angular jet paired with a compactly supported chart test. -/

namespace Schauder

open Set MeasureTheory
open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The value of a link Sobolev jet on a precompact chart patch, characterized
by the pullback of smooth normal sections and tests supported in that patch. -/
theorem LinkAtlas.exists_linkSobolev_zero_chartPairing (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (Ω : Set (Vec l)) (hΩ : IsOpen Ω) (hc : IsCompact (closure Ω))
    (hsource : closure Ω ⊆ (A.param i).source) :
    ∃ P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω),
      (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
        =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
      ∀ (φ : Vec l → Vec d) (hφ : Continuous φ) (hφΩ : tsupport φ ⊆ Ω)
        (W : SmoothNormalSection A)
        (_hW : ∀ p ∈ Ω, (W.val (A.param i p)).val =
          (sphericalNormalFiber Γ (A.param i p)).starProjection (φ p))
        (_hWzero : ∀ θ ∉ (A.param i) '' tsupport φ, (W.val θ).val = 0)
        (u : LinkSobolev A 0),
        ⟪u, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
          ∫ p in Ω, Real.sqrt (linkChartMetric (A.param i) p).det * ⟪P u p, φ p⟫_ℝ := by
  let μ : Measure (Vec l) := volume
  let D (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  have hle : μ.restrict Ω ≤ μ.restrict (closure Ω) := Measure.restrict_mono_set μ subset_closure
  let R : Lp (Vec d) 2 (μ.restrict (closure Ω)) →L[ℝ] Lp (Vec d) 2 (μ.restrict Ω) :=
    Lp.LpToLpOfMeasureLeSMul (c := 1) (by simp) (by simpa only [one_smul] using hle)
  obtain ⟨P₀, hP₀⟩ := A.exists_fullChartCoordinateJetCLM hsphere (Nat.zero_le 0)
    i Fin.elim0 (closure Ω) hc hsource
  let P := R.comp P₀
  have hP (U : SmoothNormalSection A) :
      P (smoothLinkSobolev A hsphere 0 U) =ᵐ[μ.restrict Ω] fun p => (U.val (A.param i p)).val := by
    have h := hP₀ (smoothLinkSobolev A hsphere 0 U) U (ae_smoothLinkSobolev A hsphere U)
    change R (P₀ (smoothLinkSobolev A hsphere 0 U)) =ᵐ[μ.restrict Ω] _
    exact (Lp.coeFn_LpToLpOfMeasureLeSMul _ _ _).trans (ae_mono hle h)
  refine ⟨P, hP, ?_⟩
  intro φ hφ hφΩ W hW hWzero u
  have hD : ContinuousOn D (closure Ω) := (A.continuousOn_chartDensity i).mono hsource
  have hmem : MemLp (fun p => D p • φ p) 2 (μ.restrict Ω) :=
    (hD.smul hφ.continuousOn).memLp_restrict_of_subset_isCompact hc hΩ.measurableSet subset_closure 2
  let φD := hmem.toLp (fun p => D p • φ p)
  have hinner (u : LinkSobolev A 0) : ⟪P u, φD⟫_ℝ =
      ∫ p in Ω, D p * ⟪P u p, φ p⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hmem.coeFn_toLp] with p hp
    change ⟪P u p, φD p⟫_ℝ = _
    rw [hp, real_inner_smul_right]
  rw [← hinner]
  refine (denseRange_smoothLinkSobolev A hsphere 0).induction_on u
    (isClosed_eq (by fun_prop) (by fun_prop)) fun U => ?_
  rw [hinner]
  change ⟪(smoothLinkSobolev A hsphere 0 U).val, (smoothLinkSobolev A hsphere 0 W).val⟫_ℝ = _
  rw [inner_smoothLinkSobolev_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := (A.param i) '' Ω) (fun θ hθ => by
      rw [hWzero θ (fun h => hθ (Set.image_mono hφΩ h)), inner_zero_right]),
    A.setIntegral_riemannianVolume_param_image hΩ.measurableSet (subset_closure.trans hsource)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ := μ) hΩ.measurableSet, hP U] with p hp hUp
  rw [hW p hp, hUp, ← Submodule.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr (U.val (A.param i p)).property]

end Schauder
