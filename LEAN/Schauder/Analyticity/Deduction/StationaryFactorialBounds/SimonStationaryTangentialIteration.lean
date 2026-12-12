import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialLocalization
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.TangentialDyadicFiniteDifference

/-! # The finite-difference iteration in the eight-term cylinder norm -/

namespace Schauder.Analyticity
open Set
open scoped ENNReal NNReal
noncomputable section
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 800000
variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0} {C : ℝ≥0}

/-- One step of the recurrence, allowing an inhomogeneous term from
lower-order derivatives of the analytic source. -/
theorem ControlsTangentialDifferences.step (hC : ControlsTangentialDifferences A k n s α C)
    {b : ℝ} (T : SimonWeakTranslationTrial A k n s b) (hc : T.HasCanonicalAngular)
    (fH : Point n → LinkSobolev A s) (f₀ : Point n → Vec d) (f₁ : Point n → ↥(linkDegreeOneSubspace A k))
    (sys : MinimalLinearSystemOn A k b T.height fH T.center f₀ T.label f₁)
    (hY : cylMinimalYOn A k α 1 (cylinder n b) fH f₀ f₁ < ⊤) {B μ L : ℝ}
    (hB : T.mixedSeminorm α ≤ ENNReal.ofReal B) (hL : 0 ≤ L) (hB₀ : 0 ≤ B)
    (j : Fin n) (t : ℝ) (ht : 0 < |t|)
    (src : ∀ I : ℝ, ‖t • (EuclideanSpace.single j 1 : Vec n)‖ + I ≤ b →
      let e : Vec n := EuclideanSpace.single j 1
      cylMinimalYOn A k α 1 (cylinder n I)
        (tangentialDiffQuot t e fH) (tangentialDiffQuot t e f₀) (tangentialDiffQuot t e f₁) ≤
        ENNReal.ofReal μ * T.differenceNorm α t e I + ENNReal.ofReal L)
    {r R : ℝ} (hr : 1/2 ≤ r) (hrR : r < R) (hRb : R ≤ b) (hR : R ≤ 1) (hgap : 8*|t| < R-r) :
    let e : Vec n := EuclideanSpace.single j 1
    T.differenceNorm α t e r ≤ ENNReal.ofReal ((C:ℝ)*μ) * T.differenceNorm α t e R +
      ENNReal.ofReal (((C:ℝ)*(B+L))/(R-r)) := by
  intro e
  let I := R-(R-r)/4
  have gap : 0 < R-r := sub_pos.mpr hrR
  have gap₁ : R-r ≤ 1 := by linarith
  have fit : ‖t • e‖ + I ≤ b := by
    rw [norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one j, mul_one, Real.norm_eq_abs]
    dsimp [I]; linarith
  have h := hC T hc fH f₀ f₁ sys hY (hB.trans_lt ENNReal.ofReal_lt_top)
    hr hrR hRb hR j t ht (by linarith only [hgap])
  have hs := src I fit
  have hmon := T.differenceNorm_mono α t e (show I ≤ R by dsimp [I]; linarith)
  have hrest := (T.mixedSeminorm_restrictTrial_le hRb α).trans hB
  refine h.trans ((mul_le_mul_right (add_le_add (hs.trans (add_le_add (mul_le_mul_right hmon _) le_rfl))
    (mul_le_mul_right hrest _)) _).trans ?_)
  rw [mul_add, mul_add, ← mul_assoc, ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  rw [add_assoc]
  apply add_le_add le_rfl
  rw [← ENNReal.ofReal_coe_nnreal (p := C), ← ENNReal.ofReal_mul (inv_nonneg.mpr gap.le),
    ← ENNReal.ofReal_mul C.coe_nonneg, ← ENNReal.ofReal_mul C.coe_nonneg,
    ← ENNReal.ofReal_add (mul_nonneg C.coe_nonneg hL) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = (C:ℝ)*(L*(R-r)+B)/(R-r) := by field_simp [gap.ne']
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ gap.le
      exact mul_le_mul_of_nonneg_left (by linarith only [mul_le_of_le_one_right hL gap₁]) C.coe_nonneg

/-- A punctured, step-size independent bound on the inner cylinder. The
terminal estimate is needed only where the translated cylinder fits. -/
theorem SimonWeakTranslationTrial.differenceNorm_le_of_nested_step
    {b R d₀ t q P B : ℝ} (T : SimonWeakTranslationTrial A k n s b)
    (sphere : ∀ θ : Γ, ‖θ.val‖ = 1) (α : ℝ≥0) (j : Fin n)
    (hfit : R+d₀ ≤ b) (hd : 0 < d₀) (ht₀ : 0 < |t|) (ht : |t| < d₀/32)
    (hq : 0 ≤ q) (hq₁ : q ≤ 1/4) (hB : 0 ≤ B) (hP : 2*B ≤ P)
    (hX : T.mixedSeminorm α ≤ ENNReal.ofReal B)
    (step : ∀ r ∈ Ico R (R+d₀), ∀ r' ∈ Ico R (R+d₀), 8*|t| < r'-r →
      let e : Vec n := EuclideanSpace.single j 1
      T.differenceNorm α t e r ≤ ENNReal.ofReal q * T.differenceNorm α t e r' +
        ENNReal.ofReal (P/(r'-r))) :
    T.differenceNorm α t (EuclideanSpace.single j 1) R ≤ ENNReal.ofReal (32*(P/d₀)) := by
  let e : Vec n := EuclideanSpace.single j 1
  have he : ‖t • e‖ = |t| := by rw [norm_smul,EuclideanSpace.orthonormal_single.norm_eq_one j,mul_one,Real.norm_eq_abs]
  obtain ⟨m,hm,hlo,hhi,hg⟩ := exists_tangentialDyadicStopping R hd ht₀ ht
  let r := tangentialDyadicRadius R d₀
  let X (i : ℕ) := T.differenceNorm α t e (r i)
  have fits (i : ℕ) (hi : i ≤ m) : ‖t • e‖ + r i ≤ b := by
    have hpow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi
    have hdiv := div_le_div_of_nonneg_left hd.le (pow_pos (by norm_num : (0:ℝ)<2) i) hpow
    rw [he]; dsimp [r,tangentialDyadicRadius]
    rw [mul_sub, mul_one, mul_one_div]
    linarith only [ht₀,hlo,hfit,hdiv]
  have bound (i : ℕ) (hi : i ≤ m) : X i ≤ ENNReal.ofReal (2*B/|t|) := by
    have h := T.mixedSeminorm_diffQuotTrial_le sphere t e (fits i hi) α
    apply (h.trans (mul_le_mul_right hX _)).trans_eq
    rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2/|t|)]
    congr 1; ring
  have fin (i : ℕ) (hi : i ≤ m) := (bound i hi).trans_lt ENNReal.ofReal_lt_top
  have hTerminal : (X m).toReal ≤ P/|t| :=
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top (bound m le_rfl)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))).trans (div_le_div_of_nonneg_right hP ht₀.le)
  have hstep (i : ℕ) (hi : i < m) :
      (X i).toReal ≤ q*(X (i+1)).toReal + P/(d₀/2^(i+1)) := by
    have h := step (r i) (tangentialDyadicRadius_mem_Ico R hd i)
      (r (i+1)) (tangentialDyadicRadius_mem_Ico R hd (i+1)) (hg i hi).2
    change X i ≤ ENNReal.ofReal q * X (i+1) + ENNReal.ofReal (P/(tangentialDyadicRadius R d₀ (i+1)-tangentialDyadicRadius R d₀ i)) at h
    rw [tangentialDyadicRadius_succ_sub] at h
    have rightFin : ENNReal.ofReal q * X (i+1) + ENNReal.ofReal (P/(d₀/(2:ℝ)^(i+1))) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ hi).ne, ENNReal.ofReal_ne_top⟩
    have hP₀ : 0 ≤ P := (mul_nonneg (by norm_num) hB).trans hP
    simpa only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (fin _ hi).ne) ENNReal.ofReal_ne_top,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal hq,ENNReal.toReal_ofReal (by positivity : 0 ≤ P/(d₀/2^(i+1)))] using
      ENNReal.toReal_mono rightFin h
  have res := finiteDifference_le_of_dyadic_recurrence (A := P) (by linarith only [hP,hB]) hd ht₀
    hq hq₁ hhi hTerminal hstep
  have hh := ENNReal.ofReal_le_ofReal res
  rw [ENNReal.ofReal_toReal (fin 0 (Nat.zero_le _)).ne] at hh
  simpa only [X,r,tangentialDyadicRadius_zero] using hh

end
end Schauder.Analyticity
