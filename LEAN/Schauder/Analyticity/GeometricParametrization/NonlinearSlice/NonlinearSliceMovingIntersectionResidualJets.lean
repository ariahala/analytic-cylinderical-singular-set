import Schauder.Analyticity.Foundations.SharedAnalysis.ImplicitGraphJetBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionEndpoints

/-! # Derivative bounds for the affine path of intersection residuals -/

namespace Schauder.Analyticity

open Set Metric Filter ContinuousLinearMap
open scoped ContDiff Topology BigOperators

noncomputable section

variable {E X Y Z : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private theorem precomp_jet_le (L : E →L[ℝ] X) {f : X → Y} {p : E} {m : ℕ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ContDiffAt ℝ ∞ f (L p))
    (hJ : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f (L p)‖ ≤ B) (i : ℕ) (hi : i ≤ m) :
    ‖iteratedFDeriv ℝ i (f ∘ L) p‖ ≤ B * (max 1 ‖L‖) ^ m := by
  rw [iteratedFDeriv_comp_linear_at L f p i (hf.of_le (by simp))]
  apply ((iteratedFDeriv ℝ i f (L p)).norm_compContinuousLinearMap_le _).trans
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  apply mul_le_mul (hJ i hi) _ (pow_nonneg (norm_nonneg L) i) hB
  exact (pow_le_pow_left₀ (norm_nonneg L) (le_max_right _ _) i).trans
    (pow_le_pow_right₀ (le_max_left _ _) hi)

private theorem smul_jet_le {a : E → ℝ} {b : E → Y} {p : E} {m : ℕ} {A B : ℝ}
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hJa : ∀ j ≤ m, ‖iteratedFDeriv ℝ j a p‖ ≤ A)
    (hJb : ∀ j ≤ m, ‖iteratedFDeriv ℝ j b p‖ ≤ B) (j : ℕ) (hj : j ≤ m) :
    ‖iteratedFDeriv ℝ j (fun z => a z • b z) p‖ ≤ (2 : ℝ)^m * (A*B) := by
  obtain ⟨U, hU, hau⟩ := ha.contDiffOn (m := (m : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨V, hV, hbv⟩ := hb.contDiffOn (m := (m : ℕ∞ω)) (by simp) (by simp)
  obtain ⟨W, hWUV, hW, hp⟩ := _root_.mem_nhds_iff.mp (inter_mem hU hV)
  have hh := norm_iteratedFDerivWithin_smul_le
    (hau.mono (hWUV.trans inter_subset_left)) (hbv.mono (hWUV.trans inter_subset_right))
    hW.uniqueDiffOn hp (n := j) (Nat.cast_le.mpr hj)
  simp only [iteratedFDerivWithin_of_isOpen _ hW hp] at hh
  apply hh.trans
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * (A*B) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [← mul_assoc]
      have hij := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hJa i (hij.trans hj)) (by positivity))
        (hJb (j-i) (by omega)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^j * (A*B) := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose j
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hA hB)

/-- In the short path variable `s`, the residual is the fixed model plus one
horizontal height and `s` times the normalized difference of the two heights. -/
def affineIntersectionResidual (F : E × X → Y) (L : E × X →L[ℝ] Z) (u v : Z → Y)
    (w : (ℝ × E) × X) : Y :=
  F (w.1.2,w.2) + u (L (w.1.2,w.2)) + w.1.1 • v (L (w.1.2,w.2))

/-- Bounds for every joint derivative of the residual are uniform up to the
endpoints of a short path. All three inputs are evaluated at the actual argument. -/
theorem exists_affineIntersectionResidual_jetBound (L : E × X →L[ℝ] Z) (m : ℕ)
    (M H : ℝ) (hM : 0 ≤ M) (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : E × X → Y) (u v : Z → Y) (p : (ℝ × E) × X),
      ‖p.1.1‖ ≤ 1 →
      let q := (p.1.2,p.2)
      ContDiffAt ℝ ∞ F q → ContDiffAt ℝ ∞ u (L q) → ContDiffAt ℝ ∞ v (L q) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j F q‖ ≤ M) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j u (L q)‖ ≤ H) →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j v (L q)‖ ≤ H) →
      ContDiffAt ℝ ∞ (affineIntersectionResidual F L u v) p ∧
        ∀ j ≤ m, ‖iteratedFDeriv ℝ j (affineIntersectionResidual F L u v) p‖ ≤ B := by
  let P : (ℝ × E) × X →L[ℝ] E × X :=
    ((snd ℝ ℝ E).comp (fst ℝ (ℝ × E) X)).prod (snd ℝ (ℝ × E) X)
  let S : (ℝ × E) × X →L[ℝ] ℝ := (fst ℝ ℝ E).comp (fst ℝ (ℝ × E) X)
  let A := M * (max 1 ‖P‖)^m
  let D := H * (max 1 ‖L.comp P‖)^m
  let J := max 1 ‖S‖
  have hD : 0 ≤ D := mul_nonneg hH (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  have hJ : 0 ≤ J := zero_le_one.trans (le_max_left _ _)
  have hA : 0 ≤ A := mul_nonneg hM (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  refine ⟨A + D + 2^m*(J*D), by positivity, ?_⟩
  intro F u v p hp q hF hu hv hFJ huJ hvJ
  let f := F ∘ P
  let g := u ∘ (L.comp P)
  let h := v ∘ (L.comp P)
  have hf : ContDiffAt ℝ ∞ f p := hF.comp p P.contDiff.contDiffAt
  have hg : ContDiffAt ℝ ∞ g p := hu.comp p (L.comp P).contDiff.contDiffAt
  have hh : ContDiffAt ℝ ∞ h p := hv.comp p (L.comp P).contDiff.contDiffAt
  have hS (j : ℕ) (_ : j ≤ m) : ‖iteratedFDeriv ℝ j S p‖ ≤ J := by
    rcases j with _ | j
    · rw [norm_iteratedFDeriv_zero]
      exact hp.trans (le_max_left _ _)
    · rcases j with _ | j
      · rw [norm_iteratedFDeriv_one, S.fderiv]
        exact le_max_right _ _
      · rw [iteratedFDeriv_linear_of_two_le S p (by omega), norm_zero]
        exact hJ
  have hv' (i : ℕ) (hi : i ≤ m) : ‖iteratedFDeriv ℝ i h p‖ ≤ D :=
    precomp_jet_le (L.comp P) hH hv hvJ i hi
  have hs := S.contDiff.contDiffAt.smul hh
  have heq : affineIntersectionResidual F L u v = (f + g) + (fun x => S x • h x) := rfl
  rw [heq]
  refine ⟨(hf.add hg).add hs, ?_⟩
  intro j hj
  have hle : (j : ℕ∞ω) ≤ ∞ := by simp
  change ‖iteratedFDeriv ℝ j ((fun x => f x + g x) + ((S : _ → ℝ) • h)) p‖ ≤ _
  rw [iteratedFDeriv_add_apply ((hf.add hg).of_le hle) (hs.of_le hle)]
  change ‖iteratedFDeriv ℝ j (f+g) p + _‖ ≤ _
  rw [
    iteratedFDeriv_add_apply (hf.of_le hle) (hg.of_le hle)]
  exact (norm_add_le ..).trans (add_le_add
    ((norm_add_le ..).trans (add_le_add (precomp_jet_le P hM hF hFJ j hj)
      (precomp_jet_le (L.comp P) hH hu huJ j hj)))
    (smul_jet_le S.contDiff.contDiffAt hh hJ hD hS hv' j hj))

end

end Schauder.Analyticity
