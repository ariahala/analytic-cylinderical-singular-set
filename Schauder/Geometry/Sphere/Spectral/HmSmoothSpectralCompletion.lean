import Schauder.Geometry.Sphere.Spectral.HmFiniteSmoothEigenmodes
import Schauder.Geometry.Sphere.Spectral.HmSmoothCoefficientClosure
import Schauder.Geometry.Sphere.Spectral.HmHighSobolevCompletion
import Schauder.Geometry.Sphere.Spectral.HmSmoothEigenfieldEquation
import Schauder.Geometry.Sphere.Sobolev.HmSobolevRestrictionInjective

/-! Realizing a common smooth basis and extending its weighted bounds to
the actual high sphere Sobolev completion. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace ENNReal

/-- The genuine smooth high eigenjets admit representatives with the
pointwise angular eigen-equation in every chart. -/
theorem exists_smoothHmEigenmode_representatives (P : LinkAtlas 2 hmSphere)
    {I : Type*} (b : I → HmSobolev P 0) (μ : I → ℝ)
    (hb : ∀ i, b i ∈ hmSmoothEigenjets P (μ i)) :
    ∃ U : I → SmoothHmTangentSection P,
      (∀ i, (smoothHmTangentSectionJet P 0 (U i)).val = (b i).val) ∧
      (∀ a i p, p ∈ (P.param i).source → μ a • (U a).val (P.param i p) =
        -(∑ J : Fin 2 → Fin 2, (linkChartMetric (P.param i) p)⁻¹ (J 0) (J 1) •
          hmChartJet (P.param i) (U a).val 2 p J) - (U a).val (P.param i p)) := by
  choose W U hLow hGraph htan hsmooth hrep using hb
  let S (a : I) : SmoothHmTangentSection P := ⟨U a, htan a, hsmooth a⟩
  refine ⟨S, fun a => ?_, fun a => ?_⟩
  · let J := smoothHmTangentSectionJet P 2 (S a)
    have hJ : J.val = (W a).val := by
      apply PiLp.ext
      intro t
      apply Lp.ext
      filter_upwards [ae_smoothHmTangentSobolev P (U a) (htan a) (hsmooth a) t, hrep a t]
        with p h₁ h₂
      exact h₁.trans h₂.symm
    calc
      _ = (lowerHmTangentSobolevCLM P (show 0 ≤ 2 by decide) J).val :=
        congrArg Subtype.val (lowerHmTangentSobolevCLM_smoothHmTangentSobolev
          P (U a) (htan a) (hsmooth a) (show 0 ≤ 2 by decide)).symm
      _ = _ := by rw [lowerHmTangentSobolevCLM_val, hJ, hLow a]
  · exact hm_chart_eigenfield_eq_of_represented_eigenjet P (U a) (htan a) (hsmooth a)
      (hrep a) (hLow a) (hGraph a)

set_option maxHeartbeats 900000 in
/-- Two estimates on the smooth core give a completed Hilbert-coordinate
equivalence for the actual high tangent jets. -/
theorem exists_hmSobolev_spectral_equiv_of_smooth_bounds (P : LinkAtlas 2 hmSphere) (s : ℕ)
    {I : Type*} (b : HilbertBasis I ℝ (HmSobolev P 0)) (μ : I → ℝ)
    (hμ : ∀ i, 0 ≤ μ i) (U : I → SmoothHmTangentSection P)
    (hU : ∀ i, (smoothHmTangentSectionJet P 0 (U i)).val = (b i).val)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoef : ∀ (F : Finset I) (u : SmoothHmTangentSection P),
      (∑ i ∈ F, (μ i + 2) ^ s * ⟪(b i).val, (smoothHmTangentSectionJet P 0 u).val⟫_ℝ ^ 2) ≤
        (C * ‖smoothHmTangentSectionJet P s u‖) ^ 2)
    (hfin : ∀ (F : Finset I) (c : I → ℝ),
      ‖smoothHmTangentSectionJet P s (finsetSmoothHmTangentSection P F c U)‖ ≤
        D * Real.sqrt (∑ i ∈ F, (μ i + 2) ^ s * (c i) ^ 2)) :
    ∃ E : HmSobolev P s ≃L[ℝ] lp (fun _ : I => ℝ) 2,
      (∀ u i, E u i = Real.sqrt ((μ i + 2) ^ s) *
        ⟪(b i).val, hmLowerJet P (Nat.zero_le s) u.val⟫_ℝ) ∧
      ‖E.toContinuousLinearMap‖ ≤ C ∧ ‖E.symm.toContinuousLinearMap‖ ≤ D := by
  let w (i : I) := Real.sqrt ((μ i + 2) ^ s)
  have hshift (i : I) : 0 < μ i + 2 := by linarith only [hμ i]
  have hw (i : I) : 0 < w i := Real.sqrt_pos.2 (pow_pos (hshift i) _)
  have hwsq (i : I) : (w i) ^ 2 = (μ i + 2) ^ s := Real.sq_sqrt (pow_nonneg (hshift i).le _)
  refine exists_hmSobolev_coeff_equiv P (lowerHmSobolevCLM_injective P (Nat.zero_le s)) b w hw hC hD ?_ ?_
  · intro u F
    simp only [mul_pow, hwsq]
    rw [← mul_pow C ‖u‖]
    let Uₛ : ↥(hmTangentSobolevSubspace P s) := ⟨u.val, u.property.1⟩
    exact sum_weighted_sq_hmValue_coeff_le_of_smooth P (fun i => (μ i + 2) ^ s)
      (fun i => (b i).val) F C (hcoef F) Uₛ
  · intro F c
    let a (i : I) := c i / w i
    let z := finsetSmoothHmTangentSection P F a U
    let J := smoothHmTangentSectionJet P s z
    have hLower : hmLowerJet P (Nat.zero_le s) J.val = ∑ i ∈ F, a i • (b i).val := by
      calc
        _ = (smoothHmTangentSectionJet P 0 z).val := by
          rw [← lowerHmTangentSobolevCLM_val]
          exact congrArg Subtype.val (lowerHmTangentSobolevCLM_smoothHmTangentSobolev
            P z.val z.property.1 z.property.2 (Nat.zero_le s))
        _ = _ := by rw [show z = finsetSmoothHmTangentSection P F a U from rfl,
                        smoothHmTangentSectionJet_finset_val]; simp_rw [hU]
    have hHigh : J.val ∈ hmHighSobolevSubspace P s := by
      refine ⟨J.property, ?_⟩
      change hmLowerJet P (Nat.zero_le s) J.val ∈ (Submodule.span ℝ (hmLowJets P))ᗮ
      rw [hLower]
      apply Submodule.sum_mem
      intro i _
      apply Submodule.smul_mem
      have hi := (b i).property.2
      change hmLowerJet P (Nat.zero_le 0) (b i).val ∈ (Submodule.span ℝ (hmLowJets P))ᗮ at hi
      have hid : hmLowerJet P (Nat.zero_le 0) (b i).val = (b i).val := by
        apply PiLp.ext
        rintro ⟨j, t, v⟩
        rfl
      rwa [hid] at hi
    refine ⟨⟨J.val, hHigh⟩, hLower, ?_⟩
    have hweight : (∑ i ∈ F, (μ i + 2) ^ s * (a i) ^ 2) = ∑ i ∈ F, (c i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hwsq, ← mul_pow]
      change (w i * (c i / w i)) ^ 2 = (c i) ^ 2
      rw [mul_div_cancel₀ _ (hw i).ne']
    change ‖J‖ ≤ _
    rw [← hweight]
    exact hfin F a

end Schauder
