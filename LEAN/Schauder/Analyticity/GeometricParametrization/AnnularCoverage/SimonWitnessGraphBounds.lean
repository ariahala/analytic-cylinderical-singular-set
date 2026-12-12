import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalIntersection

/-! # The rescaled rotated graph as a small perturbation of the model -/

namespace Schauder.Analyticity

open ContinuousLinearMap Metric Set
open scoped ContDiff Topology

noncomputable section
variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- Error relative to the model point in the original (horizontal) coordinates,
with the aligned axial coordinate still free. -/
def witnessRotatedGraphError (R : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n))
    (Θ : Γ → Vec d) (w : ℝ × Γ × Vec n → Vec d) (p : ℝ × Γ × Vec n) : Vec d × Vec n :=
  (R - 1) (p.1 • p.2.1.val, p.2.2) + R (p.1 • (Θ p.2.1 - p.2.1.val) + w p, 0)

/-- Adding the physical error recovers the rotated graph at the same aligned point. -/
theorem model_add_witnessRotatedGraphError (R : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n))
    (Θ : Γ → Vec d) (w : ℝ × Γ × Vec n → Vec d) (p : ℝ × Γ × Vec n) :
    (p.1 • p.2.1.val, p.2.2) + witnessRotatedGraphError R Θ w p =
      R (p.1 • Θ p.2.1 + w p, p.2.2) := by
  have hid (x : Vec d × Vec n) : (1 : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n)) x = x := rfl
  rw [witnessRotatedGraphError, sub_apply, hid, ← add_assoc, add_sub_cancel,
    ← map_add]
  congr 1
  ext1
  · simp only [Prod.fst_add, smul_sub]
    abel
  · simp

private abbrev X (l n : ℕ) := ℝ × Vec l × Vec n

private theorem radial_chart_bound (f : Vec l → Vec d) (p : X l n)
    (hf : ContDiffAt ℝ ∞ f p.2.1) {B H : ℝ}
    (hb : ‖fderiv ℝ f p.2.1‖ ≤ B) (hh : ‖f p.2.1‖ ≤ H) (ht : ‖p.1‖ ≤ 3) :
    let a := fun x : X l n => x.1 • f x.2.1
    ContDiffAt ℝ ∞ a p ∧ ‖a p‖ ≤ 3 * H ∧ ‖fderiv ℝ a p‖ ≤ 3 * B + H := by
  let _ : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (X l n) := Prod.continuousSMul
  let T := ContinuousLinearMap.fst ℝ ℝ (Vec l × Vec n)
  let Q := (ContinuousLinearMap.fst ℝ (Vec l) (Vec n)).comp (ContinuousLinearMap.snd ℝ ℝ (Vec l × Vec n))
  have hQ : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound zero_le_one
    intro x
    change ‖x.2.1‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using (_root_.norm_fst_le x.2).trans (_root_.norm_snd_le x)
  have hdf := (hf.differentiableAt (by simp)).hasFDerivAt.comp p Q.hasFDerivAt
  have hd := T.hasFDerivAt.smul hdf
  refine ⟨contDiffAt_fst.smul (hf.comp p (contDiffAt_fst.comp p contDiffAt_snd)), ?_, ?_⟩
  · rw [norm_smul]
    exact mul_le_mul ht hh (norm_nonneg _) (by norm_num)
  · rw [show fderiv ℝ (fun x : X l n => x.1 • f x.2.1) p =
      p.1 • (fderiv ℝ f p.2.1).comp Q + T.smulRight (f p.2.1) from hd.fderiv]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      apply mul_le_mul ht _ (norm_nonneg _) (by norm_num)
      exact ((opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))).trans (by simpa using hb)
    · rw [norm_smulRight_apply]
      exact (mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ ℝ (Vec l × Vec n)) (norm_nonneg _)).trans
        (by simpa using hh)

set_option maxHeartbeats 700000 in
/-- Simultaneous value and full first-derivative bounds for the physical
error before axial inversion. The only large constant bounds the original
angular chart differential. All three perturbations are measured by s. -/
theorem witnessRotatedGraphError_chart_bound (A : LinkAtlas l Γ) (i : Fin A.count)
    (R : (Vec d × Vec n) →L[ℝ] (Vec d × Vec n)) (Θ : Γ → Vec d)
    (w : ℝ × Γ × Vec n → Vec d) (p : ℝ × Vec l × Vec n) {s B : ℝ}
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (hB : 0 ≤ B) (hR : ‖R - 1‖ ≤ s)
    (ht : ‖p.1‖ ≤ 3) (hz : ‖p.2.2‖ ≤ 3)
    (hunit : ‖(A.param i p.2.1).val‖ = 1)
    (hbase : ContDiffAt ℝ ∞ (fun q => (A.param i q).val) p.2.1)
    (hbaseD : ‖fderiv ℝ (fun q => (A.param i q).val) p.2.1‖ ≤ B)
    (hlink : ContDiffAt ℝ ∞ (fun q => Θ (A.param i q) - (A.param i q).val) p.2.1)
    (hlink₀ : ‖Θ (A.param i p.2.1) - (A.param i p.2.1).val‖ ≤ s)
    (hlink₁ : ‖fderiv ℝ (fun q => Θ (A.param i q) - (A.param i q).val) p.2.1‖ ≤ s)
    (hw : ContDiffAt ℝ ∞ (unitAnnulusHorizontalChartField A i w) p)
    (hw₀ : ‖unitAnnulusHorizontalChartField A i w p‖ ≤ s)
    (hw₁ : ‖fderiv ℝ (unitAnnulusHorizontalChartField A i w) p‖ ≤ s) :
    let e := fun q : ℝ × Vec l × Vec n => witnessRotatedGraphError R Θ w (q.1, A.param i q.2.1, q.2.2)
    ContDiffAt ℝ ∞ e p ∧ ‖e p‖ ≤ (3 * B + 13) * s ∧
      ‖fderiv ℝ e p‖ ≤ (3 * B + 13) * s := by
  let _ : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (X l n) := Prod.continuousSMul
  let _ : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  let P := Vec d × Vec n
  let H := X l n
  let b (q : H) := q.1 • (A.param i q.2.1).val
  let v (q : H) := q.1 • (Θ (A.param i q.2.1) - (A.param i q.2.1).val)
  let u := unitAnnulusHorizontalChartField A i w
  let Z := (ContinuousLinearMap.snd ℝ (Vec l) (Vec n)).comp (ContinuousLinearMap.snd ℝ ℝ (Vec l × Vec n))
  let m (q : H) : P := (b q, Z q)
  let c (q : H) : P := (v q + u q, 0)
  obtain ⟨hb, hb₀, hb₁⟩ := radial_chart_bound _ p hbase hbaseD hunit.le ht
  obtain ⟨hv, hv₀, hv₁⟩ := radial_chart_bound _ p hlink hlink₁ hlink₀ ht
  have hm : ContDiffAt ℝ ∞ m p := hb.prodMk Z.contDiff.contDiffAt
  have hc : ContDiffAt ℝ ∞ c p := (hv.add hw).prodMk contDiffAt_const
  have hZ : ‖Z‖ ≤ 1 := by
    apply Z.opNorm_le_bound zero_le_one
    intro x
    change ‖x.2.2‖ ≤ 1 * ‖x‖
    simpa only [one_mul] using (_root_.norm_snd_le x.2).trans (_root_.norm_snd_le x)
  have hR₂ : ‖R‖ ≤ 2 := by
    have h₁ : ‖(1 : P →L[ℝ] P)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    calc
      ‖R‖ = ‖(R - 1) + 1‖ := by rw [sub_add_cancel]
      _ ≤ ‖R - 1‖ + ‖(1 : P →L[ℝ] P)‖ := norm_add_le _ _
      _ ≤ 2 := by linarith
  have hm₀ : ‖m p‖ ≤ 3 := max_le (by linarith only [hb₀]) hz
  have hc₀ : ‖c p‖ ≤ 4 * s := by
    apply max_le
    · exact (norm_add_le _ _).trans (by linarith only [hv₀, hw₀])
    · change ‖(0 : Vec n)‖ ≤ 4 * s
      rw [norm_zero]
      positivity
  have hm₁ : ‖fderiv ℝ m p‖ ≤ 3 * B + 1 := by
    rw [show fderiv ℝ m p = (fderiv ℝ b p).prod Z from
      ((hb.differentiableAt (by simp)).hasFDerivAt.prodMk Z.hasFDerivAt).fderiv, opNorm_prod]
    exact max_le hb₁ (by linarith only [hZ,hB])
  have hc₁ : ‖fderiv ℝ c p‖ ≤ 5 * s := by
    rw [show fderiv ℝ c p = (fderiv ℝ v p + fderiv ℝ u p).prod 0 from
      (((hv.differentiableAt (by simp)).hasFDerivAt.add (hw.differentiableAt (by simp)).hasFDerivAt).prodMk
        (hasFDerivAt_const (0 : Vec n) p)).fderiv, opNorm_prod]
    exact max_le ((norm_add_le _ _).trans (by linarith only [hv₁, hw₁])) (by simp [hs])
  have hd := (((R - 1).hasFDerivAt.comp p (hm.differentiableAt (by simp)).hasFDerivAt).add
    (R.hasFDerivAt.comp p (hc.differentiableAt (by simp)).hasFDerivAt))
  refine ⟨((R - 1).contDiff.contDiffAt.comp p hm).add (R.contDiff.contDiffAt.comp p hc), ?_, ?_⟩
  · exact (norm_add_le _ _).trans (((add_le_add ((R - 1).le_opNorm _)
      (R.le_opNorm _)).trans (add_le_add (mul_le_mul hR hm₀ (norm_nonneg _) hs)
      (mul_le_mul hR₂ hc₀ (norm_nonneg _) (by norm_num)))).trans (by nlinarith only [mul_nonneg hB hs, hs]))
  · change ‖fderiv ℝ (((R - 1) : P →L[ℝ] P) ∘ m + R ∘ c) p‖ ≤ _
    rw [hd.fderiv]
    exact (norm_add_le _ _).trans (((add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)).trans
      (add_le_add (mul_le_mul hR hm₁ (norm_nonneg _) hs)
        (mul_le_mul hR₂ hc₁ (norm_nonneg _) (by norm_num)))).trans (by nlinarith only [hs]))

end
end Schauder.Analyticity
