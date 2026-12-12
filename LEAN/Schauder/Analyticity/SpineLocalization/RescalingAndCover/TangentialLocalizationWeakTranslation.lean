import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakIntegral

/-!
# Spinal rescaling of the translation-mode weak identity
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

noncomputable section

variable {n d : ℕ}

/-- The weak translation identity on a cylinder of radius `R`. The tests
are even and may be nonzero on the spine. -/
def translation_weak_on (k : ℕ) (R : ℝ) (z f : Point n → Vec d) : Prop :=
  ∀ φ : TestFunction (doubledCylinder n R) ℝ ⊤,
    (∀ p : Point n, φ (-p.1, p.2) = φ p) →
    ∀ a : Fin d,
      (∫ p in cylinder n R,
        z p a * translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1)) =
      ∫ p in cylinder n R, f p a * φ p * p.1 ^ ((k : ℤ) - 2)

/-- At unit radius this is the weak premise of the fixed-domain translation estimate. -/
theorem translation_weak_on_one (k : ℕ) (z f : Point n → Vec d) :
    translation_weak_on k 1 z f ↔ translation_weak k z f := Iff.rfl

/-- A positive dilation and an axial translation preserve the translation-mode
weak identity with the solution normalized by `ρ⁻¹`. -/
theorem translation_weak_on_spineRescale (k : ℕ) (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S) {z f : Point n → Vec d}
    (h : translation_weak_on k S z f) :
    translation_weak_on k R (fun p => ρ⁻¹ • z (spineRescale y₀ ρ p))
      (f ∘ spineRescale y₀ ρ) := by
  intro φ hEven a
  let T := spineRescale y₀ ρ
  let ψ := spineRescaleTest y₀ hρ hfit φ
  have hψcomp : (fun p => ψ (T p)) = (fun p => φ p) :=
    funext (spineRescaleTest_apply_spineRescale y₀ hρ hfit φ)
  let gL (q : Point n) := z q a * translationOp k (fun x => ψ x) q * q.1 ^ ((k : ℤ) - 1)
  let gR (q : Point n) := f q a * ψ q * q.1 ^ ((k : ℤ) - 2)
  have hψ (q : Point n) (hq : q ∈ cylinder n S) (hOut : q ∉ T '' cylinder n R) :
      q ∉ tsupport (fun x => ψ x) :=
    notMem_tsupport_spineRescaleTest y₀ hρ hfit φ hq.1.1 hOut
  have hzeroL : ∀ q ∈ cylinder n S, q ∉ T '' cylinder n R → gL q = 0 := by
    intro q hq hOut
    simp only [gL, translationOp_eq_zero_of_notMem_tsupport k (hψ q hq hOut), mul_zero,
      zero_mul]
  have hzeroR : ∀ q ∈ cylinder n S, q ∉ T '' cylinder n R → gR q = 0 := by
    intro q hq hOut
    have hψzero : ψ q = 0 := image_eq_zero_of_notMem_tsupport (hψ q hq hOut)
    simp only [gR, hψzero, mul_zero, zero_mul]
  have hIntegral : (∫ p in cylinder n R, gL (T p)) = ∫ p in cylinder n R, gR (T p) := by
    rw [setIntegral_spineRescale_eq_of_eq_zero y₀ hρ hfit gL hzeroL,
      setIntegral_spineRescale_eq_of_eq_zero y₀ hρ hfit gR hzeroR]
    exact congrArg (fun x => (ρ ^ (n + 1))⁻¹ * x)
      (h ψ (spineRescaleTest_even y₀ hρ hfit φ hEven) a)
  have hOperator (p : Point n) (hp : p ∈ cylinder n R) :
      translationOp k (fun x => φ x) p =
        ρ ^ 2 * translationOp k (fun x => ψ x) (T p) := by
    have hp₀ : p.1 ≠ 0 := (show 0 < p.1 from hp.1.1).ne'
    have hψsmooth : ContDiff ℝ 2 (fun x => ψ x) := ψ.contDiff.of_le (by simp)
    have hop := translationOp_spineRescale_smul k y₀ hρ.ne' 1 hp₀
      (hψsmooth.contDiffAt (x := T p))
    simp only [one_mul, smul_eq_mul] at hop
    rwa [hψcomp] at hop
  let c : ℝ := ρ ^ ((k : ℤ) - 2)
  have hc : c ≠ 0 := zpow_ne_zero _ hρ.ne'
  have hPower : ρ ^ ((k : ℤ) - 1) = c * ρ := by
    change ρ ^ ((k : ℤ) - 1) = ρ ^ ((k : ℤ) - 2) * ρ
    rw [show (k : ℤ) - 1 = ((k : ℤ) - 2) + 1 by omega, zpow_add₀ hρ.ne', zpow_one]
  have hLeft : EqOn (fun p => gL (T p))
      (fun p => c * ((ρ⁻¹ • z (T p)) a * translationOp k (fun x => φ x) p *
        p.1 ^ ((k : ℤ) - 1))) (cylinder n R) := by
    intro p hp
    change z (T p) a * translationOp k (fun x => ψ x) (T p) * (ρ * p.1) ^ ((k : ℤ) - 1) =
      c * ((ρ⁻¹ • z (T p)) a * translationOp k (fun x => φ x) p * p.1 ^ ((k : ℤ) - 1))
    rw [PiLp.smul_apply, smul_eq_mul, hOperator p hp, mul_zpow, hPower]
    field_simp [hρ.ne']
  have hRight : EqOn (fun p => gR (T p))
      (fun p => c * (f (T p) a * φ p * p.1 ^ ((k : ℤ) - 2))) (cylinder n R) := by
    intro p _
    change f (T p) a * ψ (T p) * (ρ * p.1) ^ ((k : ℤ) - 2) =
      c * (f (T p) a * φ p * p.1 ^ ((k : ℤ) - 2))
    rw [congrFun hψcomp p, mul_zpow]
    change _ = ρ ^ ((k : ℤ) - 2) * _
    ring
  have hMeas : MeasurableSet (cylinder n R) :=
    measurableSet_Ioo.prod Metric.isOpen_ball.measurableSet
  rw [setIntegral_congr_fun hMeas hLeft, setIntegral_congr_fun hMeas hRight] at hIntegral
  simp only [integral_const_mul] at hIntegral
  exact mul_left_cancel₀ hc hIntegral

end

end Schauder.Analyticity
