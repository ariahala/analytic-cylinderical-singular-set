import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpine
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineJets
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationVectorInterior

/-!
# Weighted off-spine estimates for the finite blocks
-/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Laplacian NNReal RealInnerProductSpace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem offSpine_radius_product {v p x : V} {ρ : ℝ}
    (h₀ : 0 < superlinearRadius v p) :
    let r₀ := superlinearRadius v p
    superlinearRadius v (p + ρ • x) = r₀ * (1 + superlinearRadius v ((ρ / r₀) • x)) := by
  intro r₀
  rw [superlinearRadius_rescale]
  change r₀ + ρ * superlinearRadius v x = r₀ * (1 + superlinearRadius v ((ρ / r₀) • x))
  simp only [superlinearRadius, real_inner_smul_right]
  have hne : r₀ ≠ 0 := h₀.ne'
  field_simp [hne]

omit [InnerProductSpace ℝ V] in
private theorem offSpine_unscale_holderBoundOn [NormedAddCommGroup E] [NormedSpace ℝ E]
    {α D C M G ratio : ℝ≥0} (hr : ratio ≠ 0) {W : Set V}
    {a : V → ℝ} {w u : V → E}
    (ha : HolderBoundOn α W a 8)
    (hu : HolderBoundOn α W u (D * (C * (M + 16 * (ratio ^ 2 * G)))))
    (h : ∀ x ∈ W, (ratio : ℝ) ^ 2 • w x = a x • u x) :
    HolderBoundOn α W w (D * ((256 * C) * (G + (ratio ^ 2)⁻¹ * M))) := by
  let c : ℝ≥0 := (ratio ^ 2)⁻¹
  have hCancel : c * ratio ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero _ hr)
  have hc : ‖(c : ℝ)‖₊ = c := NNReal.eq (Real.norm_of_nonneg c.coe_nonneg)
  have hMul : M * c ≤ 16 * (M * c) := le_mul_of_one_le_left zero_le (by norm_num)
  have hB : c * (2 * 8 * (D * (C * (M + 16 * (ratio ^ 2 * G))))) ≤
      D * ((256 * C) * (G + c * M)) := by
    calc
      _ = D * ((16 * C) * (M * c + 16 * ((c * ratio ^ 2) * G))) := by ring
      _ = D * ((16 * C) * (M * c + 16 * G)) := by rw [hCancel, one_mul]
      _ ≤ D * ((16 * C) * (16 * (M * c) + 16 * G)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add hMul le_rfl) zero_le) zero_le
      _ = _ := by ring
  have hBound := (ha.smul hu).const_smul (c : ℝ)
  rw [hc] at hBound
  refine (hBound.mono hB).congr fun x hx => ?_
  change (c : ℝ) • (a x • u x) = w x
  rw [← h x hx, smul_smul]
  have hCancelReal : (c : ℝ) * (ratio : ℝ) ^ 2 = 1 := by exact_mod_cast hCancel
  rw [hCancelReal, one_smul]

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- On an off-spine ball, the finite blocks have a common weighted jet
estimate for a scalar normalized zeroth-order coefficient. The gain
`(ρ/r₀)²` on the rescaled forcing offsets the cost of restoring the
physical radial derivatives. The constant is uniform over signed
zeroth-order coefficients bounded by `cMax`, the target type, and the two
radii. -/
theorem exists_offSpine_finiteBlock_weighted_interior_estimate
    {ι : Type*} [Fintype ι] (φ : ContDiffBump (0 : V)) (k : ℕ) (cMax : ℝ≥0)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) :
    let v := e i₀
    let S := ball (0 : V) (1 / 8)
    let W := ball (0 : V) (1 / 16)
    ∃ C : ℝ≥0, ∀ {c : ℝ}, ‖c‖₊ ≤ cMax →
      ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (p : V) {ρ : ℝ}, 0 < ρ → ρ ≤ superlinearRadius v p →
        ∀ {q f : V → E} {M G : ℝ≥0},
          let T := fun x : V => p + ρ • x
          let U := ball p (ρ * (1 / 8))
          let ratio : ℝ≥0 := (ρ / superlinearRadius v p).toNNReal
          let r := superlinearRadius v
          ContDiffOn ℝ 2 q U →
          (∀ x ∈ U, ‖q x‖ ≤ M) →
          HolderBoundOn α S (fun x => f (T x)) G →
          (∀ y ∈ U, r y ^ 2 • Δ q y +
            fderiv ℝ q y ((((k : ℝ) + 1) * r y) • v) + c • q y = f y) →
          let K : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) * (C * (G + (ratio ^ 2)⁻¹ * M))
          HolderBoundOn α W (fun x => q (T x)) K ∧
            (∀ i, HolderBoundOn α W
              (fun x => r (T x) • fderiv ℝ q (T x) (e i)) K) ∧
            (∀ i j, HolderBoundOn α W
              (fun x => r (T x) ^ 2 •
                fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i)) K) := by
  intro v S W
  obtain ⟨C, hC⟩ := exists_exceptional_real_vector_interior_estimate
    φ hα₀ hα₁ e i₀ (2 * (k + 1)) (cMax * 8) (r := 1 / 16) (R := 1 / 8)
    (by norm_num) (by norm_num)
  refine ⟨256 * C, ?_⟩
  intro c hc E _ _ _ p ρ hρ hρp q f M G T U ratio r hq hM hf heq K
  let r₀ := r p
  have hr₀ : 0 < r₀ := hρ.trans_le hρp
  have hRatio : (ratio : ℝ) = ρ / r₀ := Real.coe_toNNReal _ (div_nonneg hρ.le hr₀.le)
  have hRatioPos : (0 : ℝ) < ratio := by rw [hRatio]; exact div_pos hρ hr₀
  have hRatio₀ : ratio ≠ 0 := by exact_mod_cast hRatioPos.ne'
  have hRatio₁ : (ratio : ℝ) ≤ 1 := by rw [hRatio]; exact (div_le_one₀ hr₀).mpr hρp
  have hRatioMul : (ratio : ℝ) * r₀ = ρ := by rw [hRatio, div_mul_cancel₀ _ hr₀.ne']
  let rel (x : V) := 1 + r ((ratio : ℝ) • x)
  let a (x : V) := (rel x ^ 2)⁻¹
  let b (x : V) := (ratio : ℝ) * (((k : ℝ) + 1) / rel x)
  let d (x : V) := ((ratio : ℝ) ^ 2 * c) * a x
  let u (x : V) := q (T x)
  let g (x : V) := (ratio : ℝ) ^ 2 • (a x • f (T x))
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  obtain ⟨hrel, _, _, ha, hb⟩ :=
    superlinear_offSpine_coefficient_bounds hv k hα₁.le ratio.coe_nonneg hRatio₁
  have hmap : MapsTo T S U := mapsTo_exceptional_rescale_ball p hρ (1 / 8)
  have hW : W ⊆ S := ball_subset_ball (by norm_num)
  have hT : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul ρ)
  have hu : ContDiffOn ℝ 2 u S := hq.comp hT.contDiffOn hmap
  have hAt (x : V) (hx : x ∈ S) : ContDiffAt ℝ 2 q (T x) :=
    hq.contDiffAt (isOpen_ball.mem_nhds (hmap hx))
  have hRadius (x : V) : r (T x) = r₀ * rel x := by
    have h := offSpine_radius_product (v := v) (p := p) (x := x) (ρ := ρ) hr₀
    simpa only [r, T, r₀, rel, hRatio] using h
  have hNorm : ‖(ratio : ℝ) ^ 2‖₊ = ratio ^ 2 := by
    apply NNReal.eq
    rw [coe_nnNorm, NNReal.coe_pow, Real.norm_of_nonneg (sq_nonneg _)]
  have hg : HolderBoundOn α S g (16 * (ratio ^ 2 * G)) := by
    have h := (ha.smul hf).const_smul ((ratio : ℝ) ^ 2)
    change HolderBoundOn α S g (‖(ratio : ℝ) ^ 2‖₊ * (2 * 8 * G)) at h
    rw [hNorm, show ratio ^ 2 * (2 * 8 * G) = 16 * (ratio ^ 2 * G) by ring] at h
    exact h
  have hd : HolderBoundOn α S d (cMax * 8) := by
    have hN : ‖(ratio : ℝ) ^ 2 * c‖₊ ≤ ‖c‖₊ := by
      have hR : (ratio : ℝ) ^ 2 ≤ 1 := by
        simpa only [one_pow] using pow_le_pow_left₀ ratio.coe_nonneg hRatio₁ 2
      have h : ‖(ratio : ℝ) ^ 2 * c‖ ≤ ‖c‖ := by
        rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_of_le_one_left (norm_nonneg c) hR
      exact_mod_cast h
    simpa only [d, smul_eq_mul] using (ha.const_smul ((ratio : ℝ) ^ 2 * c)).mono
      (mul_le_mul_of_nonneg_right (hN.trans hc) zero_le)
  have hEq (x : V) (hx : x ∈ S) :
      Δ u x + b x • fderiv ℝ u x (e i₀) + d x • u x = g x := by
    have hP : 0 < r (T x) := by
      rw [hRadius]
      exact mul_pos hr₀ (hrel x hx)
    have hAngular : (r₀ / r (T x)) ^ 2 = a x := by
      change (r₀ / r (T x)) ^ 2 = (rel x ^ 2)⁻¹
      rw [hRadius, div_mul_cancel_left₀ hr₀.ne', inv_pow]
    have hDrift : (((k : ℝ) + 1) * ρ) / r (T x) = b x := by
      rw [hRadius]
      change ((k + 1) * ρ) / (r₀ * rel x) = (ratio : ℝ) * ((k + 1) / rel x)
      rw [hRatio, mul_comm ((k : ℝ) + 1) ρ, mul_div_mul_comm]
    have hForcing : (ρ / r (T x)) ^ 2 = (ratio : ℝ) ^ 2 * a x := by
      rw [hRadius, hRatio]
      change (ρ / (r₀ * rel x)) ^ 2 = (ρ / r₀) ^ 2 * (rel x ^ 2)⁻¹
      rw [← div_div, div_eq_mul_inv (ρ / r₀), mul_pow, inv_pow]
    have hNormalized :
        r (T x) ^ 2 • Δ q (T x) +
          fderiv ℝ q (T x) ((((k : ℝ) + 1) * r (T x)) • v) =
          f (T x) + (-c) • q (T x) := by
      simpa only [sub_eq_add_neg, neg_smul] using eq_sub_of_add_eq (heq _ (hmap hx))
    have hScaled := superlinear_offSpine_rescaled_equation (q := q) (f := f)
      (Aq := fun y => (-c) • q y) (p := p) (x := x) (e := v) (k := (k : ℝ))
      hr₀ hP ((hAt x hx).differentiableAt (by norm_num)) hNormalized
    change Δ u x + ((((k : ℝ) + 1) * ρ) / r (T x)) • fderiv ℝ u x v -
      (r₀ / r (T x)) ^ 2 • ((ρ / r₀) ^ 2 • ((-c) • q (T x))) =
        (ρ / r (T x)) ^ 2 • f (T x) at hScaled
    rw [hDrift, hAngular, hForcing, ← hRatio] at hScaled
    simpa only [d, g, u, v, neg_smul, smul_neg, sub_neg_eq_add, smul_smul, mul_comm (a x)] using hScaled
  obtain ⟨hBase, hFirst, hSecond⟩ :=
    hC 0 hb hd hu (fun x hx => hM _ (hmap hx)) hg hEq
  have hFactor (term : SuperlinearResolventTerm V) :
      HolderBoundOn α W (fun x => superlinearOffSpineJetFactor term (ratio : ℝ) (rel x)) 8 :=
    (superlinearOffSpineJetFactor_holderBoundOn term hv hα₁.le ratio.coe_nonneg hRatio₁).mono_set hW
  refine ⟨offSpine_unscale_holderBoundOn hRatio₀ (hFactor .value) hBase (fun _ _ => rfl), ?_, ?_⟩
  · intro i
    refine offSpine_unscale_holderBoundOn hRatio₀ (hFactor (.deriv (e i))) (hFirst i) ?_
    intro x hx
    have hD : fderiv ℝ u x (e i) = ρ • fderiv ℝ q (T x) (e i) :=
      fderiv_spine_rescale_apply ((hAt x (hW hx)).differentiableAt (by norm_num)) (e i)
    have hScale : (ratio : ℝ) ^ 2 * (r₀ * rel x) = ((ratio : ℝ) * rel x) * ρ := by
      rw [← hRatioMul]
      ring
    simp only [superlinearOffSpineJetFactor, hD, hRadius, smul_smul, hScale]
  · intro i j
    refine offSpine_unscale_holderBoundOn hRatio₀ (hFactor (.second (e i) (e j))) (hSecond i j) ?_
    intro x hx
    have hD : fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i) =
        ρ ^ 2 • fderiv ℝ (fun y => fderiv ℝ q y (e j)) (T x) (e i) :=
      fderiv_fderiv_spine_rescale_apply (hAt x (hW hx)) (e i) (e j)
    have hScale : (ratio : ℝ) ^ 2 * (r₀ * rel x) ^ 2 = rel x ^ 2 * ρ ^ 2 := by
      rw [← mul_pow, ← mul_assoc, hRatioMul, mul_pow, mul_comm]
    simp only [superlinearOffSpineJetFactor, hD, hRadius, smul_smul, hScale]

end Schauder.Analyticity
