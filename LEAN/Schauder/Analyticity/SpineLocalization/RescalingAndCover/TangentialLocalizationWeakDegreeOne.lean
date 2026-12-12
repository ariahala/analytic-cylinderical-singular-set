import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakTest
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationWeakIntegral

/-!
# Spinal rescaling of the weak degree-one identity
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Weak degree-one equation on the cylinder of radius `R`, using even tests
that may be nonzero at the spine. -/
def degree_one_weak_on (k : ℕ) (R : ℝ) (z f : Point n → E) : Prop :=
  ∀ φ : TestFunction (doubledCylinder n R) ℝ ⊤,
    (∀ p : Point n, φ (-p.1, p.2) = φ p) →
    ∀ L : E →L[ℝ] ℝ,
      (∫ p in cylinder n R,
        L (z p) * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1)) =
      ∫ p in cylinder n R, L (f p) * φ p * p.1 ^ ((k : ℤ) - 1)

/-- On the unit cylinder this is the weak premise of the fixed-domain
degree-one estimate. -/
theorem degree_one_weak_on_one (k : ℕ) (z f : Point n → E) :
    degree_one_weak_on k 1 z f ↔ degree_one_weak k z f :=
  Iff.rfl

/-- Pulling back both the degree-one solution and its forcing by a spinal
dilation preserves their weak equation across the spine. -/
theorem degree_one_weak_on_spineRescale (k : ℕ) (y₀ : Vec n) {ρ R S : ℝ}
    (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * R ≤ S) {z f : Point n → E}
    (h : degree_one_weak_on k S z f) :
    degree_one_weak_on k R (z ∘ spineRescale y₀ ρ) (f ∘ spineRescale y₀ ρ) := by
  intro φ hEven L
  let T := spineRescale y₀ ρ
  let ψ := spineRescaleTest y₀ hρ hfit φ
  let G (q : Point n) := L (z q) * degreeOneOp k (fun x => ψ x) q * q.1 ^ (k + 1)
  let H (q : Point n) := L (f q) * ψ q * q.1 ^ ((k : ℤ) - 1)
  have hWeak : (∫ q in cylinder n S, G q) = ∫ q in cylinder n S, H q :=
    h ψ (spineRescaleTest_even y₀ hρ hfit φ hEven) L
  have hLeft := setIntegral_spineRescale_eq_of_eq_zero y₀ hρ hfit G (by
    intro q hq hOut
    have hSupp : q ∉ tsupport (fun x => ψ x) :=
      notMem_tsupport_spineRescaleTest y₀ hρ hfit φ hq.1.1 hOut
    have hZero : degreeOneOp k (fun x => ψ x) q = 0 :=
      degreeOneOp_eq_zero_of_notMem_tsupport k hSupp
    simp only [G, hZero, mul_zero, zero_mul])
  have hRight := setIntegral_spineRescale_eq_of_eq_zero y₀ hρ hfit H (by
    intro q hq hOut
    have hSupp := notMem_tsupport_spineRescaleTest y₀ hρ hfit φ hq.1.1 hOut
    have hψzero : ψ q = 0 := image_eq_zero_of_notMem_tsupport hSupp
    simp only [H, hψzero, mul_zero, zero_mul])
  have hTransport : (∫ p in cylinder n R, G (T p)) = ∫ p in cylinder n R, H (T p) := by
    rw [hLeft, hRight, hWeak]
  let c := ρ ^ ((k : ℤ) - 1)
  have hpow : ρ ^ (k + 1) = c * ρ ^ 2 := by
    change ρ ^ (k + 1) = ρ ^ ((k : ℤ) - 1) * ρ ^ 2
    rw [zpow_natCast_sub_one₀ hρ.ne', pow_succ ρ k, pow_two, ← mul_assoc,
      div_mul_cancel₀ _ hρ.ne']
  have hTest : (fun p => (1 : ℝ) • ψ (spineRescale y₀ ρ p)) = (fun p => φ p) := by
    funext p
    simpa only [one_smul] using spineRescaleTest_apply_spineRescale y₀ hρ hfit φ p
  have hψC : ContDiff ℝ 2 (fun p => ψ p) := ψ.contDiff.of_le (by simp)
  have hG : EqOn (fun p => G (T p)) (fun p =>
      c * (L (z (T p)) * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1))) (cylinder n R) := by
    intro p hp
    have hp₀ : p.1 ≠ 0 := (show 0 < p.1 from hp.1.1).ne'
    have hop := degreeOneOp_spineRescale_smul k y₀ hρ.ne' 1 hp₀ (hψC.contDiffAt (x := T p))
    rw [hTest, one_mul, smul_eq_mul] at hop
    change L (z (T p)) * degreeOneOp k (fun x => ψ x) (T p) * (ρ * p.1) ^ (k + 1) =
      c * (L (z (T p)) * degreeOneOp k (fun x => φ x) p * p.1 ^ (k + 1))
    rw [mul_pow, hpow, hop]
    ring
  have hH : EqOn (fun p => H (T p)) (fun p => c * (L (f (T p)) * φ p * p.1 ^ ((k : ℤ) - 1)))
      (cylinder n R) := by
    intro p _
    change L (f (T p)) * ψ (spineRescale y₀ ρ p) * (ρ * p.1) ^ ((k : ℤ) - 1) =
      c * (L (f (T p)) * φ p * p.1 ^ ((k : ℤ) - 1))
    rw [spineRescaleTest_apply_spineRescale y₀ hρ hfit φ, mul_zpow]
    change _ = ρ ^ ((k : ℤ) - 1) * _
    ring
  have hMeas : MeasurableSet (cylinder n R) := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  rw [setIntegral_congr_fun hMeas hG, setIntegral_congr_fun hMeas hH] at hTransport
  simp only [integral_const_mul] at hTransport
  exact mul_left_cancel₀ (zpow_ne_zero ((k : ℤ) - 1) hρ.ne') hTransport

end Schauder.Analyticity
