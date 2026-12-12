import Schauder.Estimates.DegreeOne.Flux.DegreeOneOddTestFactor
import Schauder.Estimates.Translation.Trace.TraceLiftingIdentities

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_weak_odd_on_positive_cylinder :
∀ {n d : ℕ} {z f : Point n → Vec d}, degree_one_weak 1 z f →
    ∀ (φ : TestFunction (doubledUnit n) ℝ ⊤),
    (∀ p : Point n, φ (-p.1, p.2) = -φ p) →
    ∀ L : Vec d →L[ℝ] ℝ,
      (∫ p in cylinder n 1, L (p.1 • z p) * translationOp 1 (fun q => φ q) p) =
        ∫ p in cylinder n 1, L (p.1⁻¹ • f p) * φ p := by
  intro n d z f hw φ hodd L
  have hφ : ContDiff ℝ ∞ (fun p : Point n => φ p) := by
    first
    | exact φ.contDiff
    | cases φ <;> assumption
  obtain ⟨ψ, hψ, heven, hfactor, hsupp⟩ :=
    exists_smooth_even_factor_of_odd_radial_test (fun p => φ p) hφ hodd
  have hφcompact : HasCompactSupport (fun p : Point n => φ p) := by
    first
    | exact φ.hasCompactSupport
    | cases φ <;> assumption
  have hφsubset : tsupport (fun p : Point n => φ p) ⊆ (doubledUnit n : Set (Point n)) := by
    first
    | exact φ.tsupport_subset
    | cases φ <;> assumption
  have hψcompact : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset hφcompact isClosed_closure hsupp
  have hψsubset : tsupport ψ ⊆ (doubledUnit n : Set (Point n)) :=
    hsupp.trans hφsubset
  let Ψ : TestFunction (doubledUnit n) ℝ ⊤ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    all_goals first | exact hψ | exact hψcompact | exact hψsubset
  have hΨeven (p : Point n) : Ψ (-p.1, p.2) = Ψ p := heven p
  have hφprod : (fun p : Point n => φ p) = radialProduct ψ := by
    funext p
    simpa only [radialProduct, smul_eq_mul] using hfactor p
  have hψ₂ : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
  have hop (p : Point n) (hp : 0 < p.1) :
      translationOp 1 (fun q => φ q) p = p.1 * degreeOneOp 1 ψ p := by
    have hψp : ContDiffAt ℝ 2 ψ p := hψ₂.contDiffAt
    have hrr := radialProduct_rr ψ p hψp
    have htt (i : Fin n) := radialProduct_tt ψ p i i hψp
    simp only [smul_eq_mul] at hrr htt
    have hscale : p.1 * (((1 : ℝ) + 1) / p.1) = 2 := by
      field_simp [hp.ne'] <;> ring
    rw [hφprod]
    unfold translationOp degreeOneOp
    simp only [Nat.cast_one, sub_self, zero_div, zero_smul, add_zero, smul_eq_mul,
      mul_add, Finset.mul_sum, ← htt]
    rw [← mul_assoc p.1 (((1 : ℝ) + 1) / p.1), hscale]
    linarith only [hrr]
  have hweakψ :
      (∫ p in cylinder n 1, L (z p) * degreeOneOp 1 ψ p * p.1 ^ (2 : ℕ)) =
        ∫ p in cylinder n 1, L (f p) * ψ p := by
    have h := hw Ψ hΨeven L
    change (∫ p in cylinder n 1, L (z p) * degreeOneOp 1 ψ p * p.1 ^ (2 : ℕ)) =
      ∫ p in cylinder n 1, L (f p) * ψ p * p.1 ^ ((1 : ℤ) - 1) at h
    simpa only [sub_self, zpow_zero, mul_one] using h
  have hcyl : MeasurableSet (cylinder n 1) :=
    (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hpos (p : Point n) (hp : p ∈ cylinder n 1) : 0 < p.1 :=
    hp.1.1
  calc
    (∫ p in cylinder n 1, L (p.1 • z p) * translationOp 1 (fun q => φ q) p) =
        ∫ p in cylinder n 1, L (z p) * degreeOneOp 1 ψ p * p.1 ^ (2 : ℕ) := by
      apply setIntegral_congr_fun hcyl
      intro p hp
      dsimp only
      rw [hop p (hpos p hp), map_smul, smul_eq_mul]
      ring
    _ = ∫ p in cylinder n 1, L (f p) * ψ p := hweakψ
    _ = ∫ p in cylinder n 1, L (p.1⁻¹ • f p) * φ p := by
      apply setIntegral_congr_fun hcyl
      intro p hp
      dsimp only
      rw [map_smul, smul_eq_mul, hfactor p]
      calc
        L (f p) * ψ p = (p.1⁻¹ * p.1) * (L (f p) * ψ p) := by
          rw [inv_mul_cancel₀ (hpos p hp).ne', one_mul]
        _ = _ := by ring

end Schauder
