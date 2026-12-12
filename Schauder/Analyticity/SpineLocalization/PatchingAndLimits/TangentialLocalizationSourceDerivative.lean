import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationMixedSummands
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationDiffQuot
import Schauder.Analysis.Holder.CylinderHolderBound

/-!
# Source bounds from the axial derivative
-/

namespace Schauder.Analyticity

open Set
open scoped ENNReal NNReal

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Existence of the derivative along each axial slice in the cylinder. -/
def HasAxialDerivativeOn (v : Vec n) (S : ℝ) (u u' : Point n → E) : Prop :=
  ∀ p ∈ cylinder n S,
    HasDerivAt (fun a : ℝ => u (spineRescale (a • v) 1 p)) (u' p) 0

private theorem hasDerivAt_axialSegment {v : Vec n} {S : ℝ} {u u' : Point n → E}
    (hu : HasAxialDerivativeOn v S u u') (t : ℝ) (p : Point n) (b : ℝ)
    (hb : spineRescale ((b * t) • v) 1 p ∈ cylinder n S) :
    HasDerivAt (fun a : ℝ => u (spineRescale ((a * t) • v) 1 p))
      (t • u' (spineRescale ((b * t) • v) 1 p)) b := by
  have hlin : HasDerivAt (fun a : ℝ => (a - b) * t) t b := by
    simpa only [id_eq, one_mul] using ((hasDerivAt_id b).sub_const b).mul_const t
  have h := hu _ hb
  have hval : (b - b) * t = 0 := by rw [sub_self, zero_mul]
  rw [← hval] at h
  have he : (fun a : ℝ =>
      u (spineRescale (((a - b) * t) • v) 1 (spineRescale ((b * t) • v) 1 p))) =
      fun a : ℝ => u (spineRescale ((a * t) • v) 1 p) := by
    funext a
    apply congrArg u
    apply Prod.ext
    · simp only [spineRescale, one_mul]
    · simp only [spineRescale, one_smul, ← add_assoc, ← add_smul]
      rw [show (a - b) * t + b * t = a * t by ring]
  simpa only [Function.comp_def, he] using (h.scomp b hlin)

private theorem norm_axial_secant_le (g g' : ℝ → E) {B : ℝ} {t : ℝ} (ht : t ≠ 0)
    (hg : ∀ b ∈ Icc (0 : ℝ) 1, HasDerivAt g (t • g' b) b)
    (hB : ∀ b ∈ Icc (0 : ℝ) 1, ‖g' b‖ ≤ B) :
    ‖t⁻¹ • (g 1 - g 0)‖ ≤ B := by
  have hStep : ‖g 1 - g 0‖ ≤ |t| * B := by
    apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun b => t • g' b)
    · exact fun b hb => (hg b hb).hasDerivWithinAt
    · intro b hb
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hB b ⟨hb.1, hb.2.le⟩) (abs_nonneg _)
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  exact (mul_le_mul_of_nonneg_left hStep (inv_nonneg.mpr (abs_nonneg _))).trans_eq (by
    rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr ht), one_mul])

/-- Bounds on the axial derivative control both parts of the signed quotient's
Hölder norm. Only differentiability in the chosen coordinate is required. -/
theorem cylHolder_tangentialDiffQuot_le_of_hasAxialDerivativeOn
    (α : ℝ≥0) {R S : ℝ} {t : ℝ} (ht : t ≠ 0) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {u u' : Point n → E} (hu : HasAxialDerivativeOn v S u u') (hU : cylHolder α S u' < ⊤) :
    cylHolder α R (tangentialDiffQuot t v u) ≤ 2 * cylHolder α S u' := by
  let B : ℝ≥0 := (cylHolder α S u').toNNReal
  let T (b : ℝ) := spineRescale ((b * t) • v) 1
  have hB : cylHolder α S u' = (B : ℝ≥0∞) := (ENNReal.coe_toNNReal hU.ne).symm
  have hmem {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {p : Point n} (hp : p ∈ cylinder n R) :
      T b p ∈ cylinder n S := by
    have hn : ‖(b * t) • v‖ ≤ ‖t • v‖ := by
      rw [mul_smul, norm_smul b, Real.norm_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    exact mapsTo_spineRescale_cylinder ((b * t) • v) zero_lt_one (by linarith only [hn, hfit]) hp
  have hsup (p : Point n) (hp : p ∈ cylinder n S) : ‖u' p‖ ≤ (B : ℝ) :=
    (norm_le_toReal_cylSup (cylSup_lt_top_of_cylHolder_lt_top hU) hp).trans
      (ENNReal.toReal_mono (b := (B : ℝ≥0∞)) ENNReal.coe_ne_top
        ((show cylSup S u' ≤ cylHolder α S u' from le_self_add).trans_eq hB))
  have hd {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) {p : Point n} (hp : p ∈ cylinder n R) :
      HasDerivAt (fun a : ℝ => u (T a p)) (t • u' (T b p)) b :=
    hasDerivAt_axialSegment hu t p b (hmem hb hp)
  have hnorm := cylHolder_le_of_pointwise α R (tangentialDiffQuot t v u) B B ?_ ?_
  · simpa only [ENNReal.coe_add, ← hB, two_mul] using hnorm
  · intro p hp
    have h := norm_axial_secant_le (fun b => u (T b p)) (fun b => u' (T b p)) ht
      (fun _ hb => hd hb hp) (fun _ hb => hsup _ (hmem hb hp))
    simpa only [tangentialDiffQuot, T, one_mul, zero_mul, zero_smul, spineRescale,
      one_smul, zero_add] using h
  · intro p hp q hq
    let g (b : ℝ) := u (T b p) - u (T b q)
    have h := norm_axial_secant_le g (fun b => u' (T b p) - u' (T b q)) ht
      (fun b hb => by rw [smul_sub]; exact (hd hb hp).sub (hd hb hq))
      (B := (B : ℝ) * jointDist p q ^ (α : ℝ)) (fun b hb => by
        have hi := norm_sub_of_cylHolder_le hB.le (hmem hb hp) (hmem hb hq)
        simpa only [T, jointDist_spineRescale _ zero_le_one, one_mul] using hi)
    have he : tangentialDiffQuot t v u p - tangentialDiffQuot t v u q = t⁻¹ • (g 1 - g 0) := by
      simp only [tangentialDiffQuot, ← smul_sub, g, T, one_mul, zero_mul, zero_smul,
        spineRescale, one_smul, zero_add]
      congr 1
      abel
    rwa [he]

theorem cylMinimalYOn_tangentialDiffQuot_le_of_hasAxialDerivativeOn
    {l d k s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (α : ℝ≥0)
    {R S : ℝ} {t : ℝ} (ht : t ≠ 0) (v : Vec n) (hfit : ‖t • v‖ + R ≤ S)
    {fH fH' : Point n → LinkSobolev A s} {f₀ f₀' : Point n → Vec d}
    {f₁ f₁' : Point n → ↥(linkDegreeOneSubspace A k)}
    (hH : HasAxialDerivativeOn v S fH fH') (h₀ : HasAxialDerivativeOn v S f₀ f₀')
    (h₁ : HasAxialDerivativeOn v S f₁ f₁')
    (hY : cylMinimalYOn A k α 1 (cylinder n S) fH' f₀' f₁' < ⊤) :
    cylMinimalYOn A k α 1 (cylinder n R)
      (tangentialDiffQuot t v fH) (tangentialDiffQuot t v f₀) (tangentialDiffQuot t v f₁) ≤
        2 * cylMinimalYOn A k α 1 (cylinder n S) fH' f₀' f₁' := by
  simp only [cylMinimalYOn, cylScaledHolderOn_one_cylinder] at hY ⊢
  obtain ⟨hH₀, hS₁⟩ := ENNReal.add_lt_top.mp hY
  obtain ⟨hSH, hS₀⟩ := ENNReal.add_lt_top.mp hH₀
  rw [mul_add, mul_add]
  exact add_le_add (add_le_add
    (cylHolder_tangentialDiffQuot_le_of_hasAxialDerivativeOn α ht v hfit hH hSH)
    (cylHolder_tangentialDiffQuot_le_of_hasAxialDerivativeOn α ht v hfit h₀ hS₀))
    (cylHolder_tangentialDiffQuot_le_of_hasAxialDerivativeOn α ht v hfit h₁ hS₁)

end Schauder.Analyticity
