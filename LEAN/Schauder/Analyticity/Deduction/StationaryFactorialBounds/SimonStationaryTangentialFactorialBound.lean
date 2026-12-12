import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialCoefficient
import Schauder.Analyticity.Deduction.CauchyMajorization.CauchyFactorial

/-! # Factorial bounds on the half cylinder from the actual coefficient recurrence -/

namespace Schauder.Analyticity
open Set
open scoped NNReal ENNReal BigOperators
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem stationaryCoefficientRemainder_eq (C Λ : ℝ) (N : ℕ → ℝ) (p : ℕ) :
    stationaryCoefficientRemainder C Λ N p =
      (p.factorial:ℝ)*C*∑ ν ∈ Finset.range (p-1), Λ^(ν+2)*
        orderedCompositionSum (fun j => N j/(j.factorial:ℝ)) (ν+2) p := by
  simp only [stationaryCoefficientRemainder, Finset.mul_sum, mul_assoc]

/-- The smallness threshold and factorial growth constant depend only on
the constants of the recurrence, uniformly in the trial, its mixed size
and the order of its coordinate words. -/
theorem exists_stationaryTangentialFactorialBound (K C Λ D : ℝ)
    (_hK : 0 ≤ K) (hC : 0 ≤ C) (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) :
    ∃ β L : ℝ, 0 < β ∧ 0 < L ∧ ∀ (α : ℝ≥0) (T : SimonWeakTranslationTrial A k n s 1)
      (B : ℝ), 0 ≤ B → B ≤ β → T.mixedSeminorm α ≤ ENNReal.ofReal B →
      T.HasFactorialCoefficientRecurrence α B K C Λ D →
      ∀ p, T.tangentialCoefficient α p (1/2) ≤ ENNReal.ofReal (B*L^p*(p.factorial:ℝ)) := by
  let M := max 1 (max (D*K) D)
  let J := max 1 Λ
  have hM : 1 ≤ M := le_max_left _ _
  have hDK : D*K ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hDM : D ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hJ : 1 ≤ J := le_max_left _ _
  obtain ⟨β,L,hβ,hL,hest⟩ := tangential_factorial_bound_of_recurrence
    (1/2) (3/4) 1 M (D*C) J (by norm_num) le_rfl hM (mul_nonneg hD hC) hJ
  refine ⟨β,L,hβ,hL,?_⟩
  intro α T B hB hBβ hX hrec
  let N (p : ℕ) (r : ℝ) := (T.tangentialCoefficient α p r).toReal
  let H (p : ℕ) (r : ℝ) := D*stationaryCoefficientRemainder C Λ (fun j => N j r) p
  have hN (p : ℕ) (r : ℝ) : 0 ≤ N p r := ENNReal.toReal_nonneg
  have houter (p : ℕ) : T.tangentialCoefficient α p (3/4) < ⊤ := hrec.1 p (by norm_num) (by norm_num)
  have hmono (p : ℕ) {r : ℝ} (hr : r ≤ 3/4) : N p r ≤ N p (3/4) :=
    ENNReal.toReal_mono (houter p).ne (T.tangentialCoefficient_mono α p hr)
  have hinit : N 0 (3/4) ≤ B := (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((T.tangentialCoefficient_zero_le_mixedSeminorm α (by norm_num : (3/4:ℝ) ≤ 1)).trans hX)).trans_eq
      (ENNReal.toReal_ofReal hB)
  have hfinite (p : ℕ) (_ : 0 < p) : BddAbove
      ((fun r => cauchyRadiusWeight (3/4) p r * N p r) '' Ico (1/2) (3/4)) := by
    refine ⟨N p (3/4),?_⟩
    rintro _ ⟨r,hr,rfl⟩
    apply (mul_le_of_le_one_left (hN _ _) ?_).trans (hmono p hr.2.le)
    unfold cauchyRadiusWeight
    apply (div_le_one (Nat.cast_pos.mpr p.factorial_pos)).mpr
    have hp : 1 ≤ (p.factorial:ℝ) := by exact_mod_cast p.factorial_pos
    exact (pow_le_one₀ (sub_nonneg.mpr hr.2.le) (by linarith only [hr.1])).trans hp
  have hrem (p : ℕ) (_ : 0 < p) (r : ℝ) (_ : r ∈ Ico (1/2:ℝ) (3/4)) :
      0 ≤ H p r ∧ H p r/(p.factorial:ℝ) ≤
        (D*C)*∑ ν ∈ Finset.range (p-1), J^(ν+2)*
          orderedCompositionSum (fun j => N j r/(j.factorial:ℝ)) (ν+2) p := by
    let a (j : ℕ) := N j r / (j.factorial:ℝ)
    have ha (j) : 0 ≤ a j := div_nonneg (hN _ _) (Nat.cast_nonneg _)
    let V (growth : ℝ) := ∑ ν ∈ Finset.range (p-1), growth^(ν+2)*orderedCompositionSum a (ν+2) p
    have he : H p r = (p.factorial:ℝ)*((D*C)*V Λ) := by
      dsimp only [H]
      rw [stationaryCoefficientRemainder_eq]
      change D*((p.factorial:ℝ)*C*V Λ) = _
      ring
    rw [he]
    have hV : 0 ≤ V Λ := Finset.sum_nonneg fun ν _ =>
      mul_nonneg (pow_nonneg hΛ _) (orderedCompositionSum_nonneg ha _ _)
    have hle : V Λ ≤ V J := Finset.sum_le_sum fun ν _ =>
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hΛ (le_max_right _ _) _) (orderedCompositionSum_nonneg ha _ _)
    refine ⟨mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (mul_nonneg hD hC) hV),?_⟩
    have hp : (p.factorial:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
    rw [mul_div_cancel_left₀ _ hp]
    exact mul_le_mul_of_nonneg_left hle (mul_nonneg hD hC)
  have hstep (p : ℕ) (hp : 0 < p) (r : ℝ) (hr : r ∈ Ico (1/2:ℝ) (3/4))
      (R : ℝ) (hR : R ∈ Ico (1/2:ℝ) (3/4)) (hrR : r < R) :
      N p r ≤ M*B*N p R + M/(R-r)*N (p-1) R + H p R := by
    obtain ⟨q,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
    have h := hrec.2 q hr.1 hrR (hR.2.trans (by norm_num))
    change N (q+1) r ≤ D*(K*B*N (q+1) R + stationaryCoefficientRemainder C Λ
      (fun o => N o R) (q+1) + (R-r)⁻¹*N q R) at h
    apply h.trans
    calc
      _ = D*K*B*N (q+1) R + D/(R-r)*N q R + H (q+1) R := by
        dsimp only [H, div_eq_mul_inv]; ring
      _ ≤ _ := add_le_add (add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hDK hB) (hN _ _))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hDM (sub_pos.mpr hrR).le) (hN _ _))) le_rfl
  intro p
  have hp := hest B N H hB hBβ (fun p r _ => hN p r) (fun r hr => hmono 0 hr.2.le)
    (by simpa only [one_mul] using hinit) hfinite hrem hstep p
  rw [one_mul] at hp
  exact (ENNReal.ofReal_toReal (hrec.1 p le_rfl (by norm_num)).ne).symm.trans_le
    (ENNReal.ofReal_le_ofReal hp)

end
end Schauder.Analyticity
