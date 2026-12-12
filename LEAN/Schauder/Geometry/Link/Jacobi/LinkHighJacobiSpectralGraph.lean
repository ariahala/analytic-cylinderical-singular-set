import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiGraph
import Schauder.Geometry.Link.Jacobi.LinkJacobiGraphLowerOrders
import Schauder.Geometry.Link.Jacobi.LinkJacobiH2GraphClosed
import Schauder.Geometry.Link.Jacobi.LinkJacobiImageUniqueness
import Schauder.Geometry.Link.Spectral.LinkHighSobolevLowerOrder
import Schauder.Geometry.Link.Spectral.LinkSpectralSobolev

/-! The completed minimal-link Jacobi graph is diagonal on the high block. -/

namespace Schauder

open Filter
open scoped InnerProductSpace ENNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem coeff_smoothLinkSobolev_finset_eigenmodes (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k s : ℕ} {I : Set ℕ}
    (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    (E : ↥(linkHighSobolevSubspace A k s) ≃L[ℝ] lp (fun _ : I => ℝ) 2)
    (hE : ∀ u i, E u i = Real.sqrt ((1 + μ i) ^ s) *
      ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) u.val⟫_ℝ)
    (F : Finset I) (c : I → ℝ) (U : I → SmoothNormalSection A)
    (hrep : ∀ i, (smoothLinkSobolev A hsphere 0 (U i)).val = (b i).val) :
    (E.symm (∑ i ∈ F, lp.single 2 i (Real.sqrt ((1 + μ i) ^ s) * c i))).val =
      smoothLinkSobolev A hsphere s (finsetSmoothNormalSection A F c U) := by
  classical
  let W := smoothLinkSobolev A hsphere s (finsetSmoothNormalSection A F c U)
  have hW : lowerLinkJet A (Nat.zero_le s) W = ∑ i ∈ F, c i • (b i).val := by
    dsimp only [W]
    rw [lowerLinkJet_smoothLinkSobolev, smoothLinkSobolev_zero_finset_eigenmodes A hsphere F c U _ hrep]
  have hWmem : W ∈ linkHighSobolevSubspace A k s := by
    rw [mem_linkHighSobolevSubspace_iff, is_superlinear_section_iff, hW]
    exact (superlinearSubspace A k).sum_mem fun j _ => (superlinearSubspace A k).smul_mem _ (b j).property
  let w : ↥(linkHighSobolevSubspace A k s) := ⟨W, hWmem⟩
  have hb : Orthonormal ℝ (fun i : I => (b i).val) :=
    (superlinearSubspace A k).subtypeₗᵢ.orthonormal_comp_iff.2 b.orthonormal
  have hw : E w = ∑ i ∈ F, lp.single 2 i (Real.sqrt ((1 + μ i) ^ s) * c i) := by
    apply lp.ext
    funext i
    rw [hE, show w.val = W from rfl, hW, lp.coeFn_sum, Finset.sum_apply]
    by_cases hi : i ∈ F
    · rw [hb.inner_right_sum c hi, Finset.sum_eq_single_of_mem i hi]
      · exact (lp.single_apply_self (E := fun _ : I => ℝ) 2 i _).symm
      · intro j _ hj
        exact lp.single_apply_ne _ _ _ (Ne.symm hj)
    · have hzero : ⟪(b i).val, ∑ j ∈ F, c j • (b j).val⟫_ℝ = 0 := by
        rw [inner_sum]
        apply Finset.sum_eq_zero
        intro j hj
        have hij : i ≠ j := fun h => hi (h ▸ hj)
        rw [real_inner_smul_right, hb.inner_eq_zero hij, mul_zero]
      rw [hzero, mul_zero]
      symm
      exact Finset.sum_eq_zero fun j hj => lp.single_apply_ne _ _ _ (fun h => hi (h ▸ hj))
  rw [← hw, E.symm_apply_apply]

private theorem exists_high_jacobi_zero_value (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k : ℕ} (hk : 1 ≤ k) {I : Set ℕ}
    (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    (hbμ : ∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i))
    (u : ↥(linkHighSobolevSubspace A k 2)) :
    ∃ v : ↥(linkHighSobolevSubspace A k 0),
      has_shifted_jacobi_value A k (le_refl 2) u.val v.val ∧
      ∀ i, ⟪(b i).val, lowerLinkJet A (Nat.zero_le 0) v.val⟫_ℝ =
        (μ i - ((k : ℝ) - 1)) * ⟪(b i).val, lowerLinkJet A (Nat.zero_le 2) u.val⟫_ℝ := by
  classical
  obtain ⟨_, _, _, _, h₂⟩ := exists_uniform_linkHighSobolev_spectral_equiv (l := l) hsphere 2
  obtain ⟨_, _, _, _, h₀⟩ := exists_uniform_linkHighSobolev_spectral_equiv (l := l) hsphere 0
  obtain ⟨E₂, hE₂, _, _⟩ := h₂ A k hk I b μ hbμ
  obtain ⟨E₀, hE₀, _, _⟩ := h₀ A k hk I b μ hbμ
  obtain ⟨U, hU, hrep⟩ := exists_smooth_eigenmode_representatives A hsphere (fun i => (b i).val) μ
    (fun i => (hbμ i).2)
  let lam (i : I) := μ i - ((k : ℝ) - 1)
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hlam (i : I) : 0 ≤ lam i := (sub_pos.mpr (hbμ i).1).le
  have hμ (i : I) : 0 ≤ 1 + μ i := by linarith [(hbμ i).1]
  have hlamμ (i : I) : lam i ≤ 1 + μ i := by dsimp only [lam]; linarith
  let c (i : I) := ⟪(b i).val, lowerLinkJet A (Nat.zero_le 2) u.val⟫_ℝ
  let x := E₂ u
  have hx (i : I) : x i = (1 + μ i) * c i := by
    rw [hE₂, Real.sqrt_sq (hμ i)]
  let y : lp (fun _ : I => ℝ) 2 :=
    ⟨fun i => lam i * c i, (lp.memℓp x).mono' fun i => by
      rw [hx i, norm_mul, norm_mul, Real.norm_of_nonneg (hlam i), Real.norm_of_nonneg (hμ i)]
      exact mul_le_mul_of_nonneg_right (hlamμ i) (norm_nonneg _)⟩
  let v := E₀.symm y
  have hy (i : I) : y i = lam i * c i := rfl
  refine ⟨v, ?_, fun i => ?_⟩
  · let uF (F : Finset I) := (E₂.symm (∑ i ∈ F, lp.single 2 i (x i))).val
    let vF (F : Finset I) := (E₀.symm (∑ i ∈ F, lp.single 2 i (y i))).val
    have huF : Tendsto uF atTop (𝓝 u.val) := by
      have hs : Tendsto (fun F : Finset I => ∑ i ∈ F, lp.single 2 i (x i)) atTop (𝓝 x) :=
        lp.hasSum_single (by norm_num) x
      have h := ((continuous_subtype_val.comp E₂.symm.continuous).tendsto x).comp hs
      change Tendsto uF atTop (𝓝 (E₂.symm (E₂ u)).val) at h
      rwa [E₂.symm_apply_apply] at h
    have hvF : Tendsto vF atTop (𝓝 v.val) := by
      have hs : Tendsto (fun F : Finset I => ∑ i ∈ F, lp.single 2 i (y i)) atTop (𝓝 y) :=
        lp.hasSum_single (by norm_num) y
      exact ((continuous_subtype_val.comp E₀.symm.continuous).tendsto y).comp hs
    apply (isClosed_linkJacobiGraph_two_zero A ((k : ℝ) - 1)).mem_of_tendsto (huF.prodMk_nhds hvF)
    apply Eventually.of_forall
    intro F
    have huF_rewrite : uF F = smoothLinkSobolev A hsphere 2 (finsetSmoothNormalSection A F c U) := by
      simpa only [uF, hx, Real.sqrt_sq (hμ _)] using
        coeff_smoothLinkSobolev_finset_eigenmodes A hsphere b μ E₂ hE₂ F c U hrep
    have hvF_rewrite : vF F = smoothLinkSobolev A hsphere 0
        (finsetSmoothNormalSection A F (fun i => lam i * c i) U) := by
      simpa only [vF, hy, pow_zero, Real.sqrt_one, one_mul] using
        coeff_smoothLinkSobolev_finset_eigenmodes A hsphere b μ E₀ hE₀ F (fun i => lam i * c i) U hrep
    change has_jacobi_value A ((k : ℝ) - 1) (le_refl 2) (uF F) (vF F)
    rw [huF_rewrite, hvF_rewrite]
    apply has_jacobi_value_smoothLinkSobolev
    simpa only [lam, sub_eq_add_neg, add_comm] using
      shiftedJacobi_finsetSmoothNormalSection A hsphere F c μ U hU (-((k : ℝ) - 1))
  · have h := hE₀ v i
    rw [show E₀ v = y from E₀.apply_symm_apply y, hy, pow_zero, Real.sqrt_one, one_mul] at h
    exact h.symm

/-- The shifted Jacobi graph of a high geometric Sobolev section is
equivalent to membership of its image in the high block and multiplication
of its value coefficients by the shifted eigenvalues. -/
theorem has_shifted_jacobi_value_iff_high_coefficients (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {k r s : ℕ} (hk : 1 ≤ k) {I : Set ℕ}
    (b : HilbertBasis I ℝ ↥(superlinearSubspace A k)) (μ : I → ℝ)
    (hbμ : ∀ i, (k : ℝ) - 1 < μ i ∧ (b i).val ∈ linkEigenJets A (μ i))
    (hr : 2 ≤ r) {u : LinkSobolev A r} {v : LinkSobolev A s}
    (hu : is_superlinear_section A k u) :
    has_shifted_jacobi_value A k hr u v ↔ is_superlinear_section A k v ∧
      ∀ i, ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) v⟫_ℝ =
        (μ i - ((k : ℝ) - 1)) * ⟪(b i).val, lowerLinkJet A (Nat.zero_le r) u⟫_ℝ := by
  let u₂ : ↥(linkHighSobolevSubspace A k 2) :=
    ⟨lowerLinkSobolevCLM A hr u, (mem_linkHighSobolevSubspace_iff A _).2
      ((is_superlinear_section_lowerLinkSobolevCLM_iff A k hr u).2 hu)⟩
  obtain ⟨w, hw, hcoef⟩ := exists_high_jacobi_zero_value A hsphere hk b μ hbμ u₂
  simp only [u₂, lowerLinkJet_lowerLinkSobolevCLM] at hcoef
  let σ : ℝ := (k : ℝ) - 1
  have hw' : has_jacobi_value A σ hr u w.val := by
    apply (has_jacobi_value_iff_lower_orders A σ hr u w.val).2
    have hid (x : LinkSobolev A 0) : lowerLinkSobolevCLM A (Nat.zero_le 0) x = x := by
      apply lowerLinkSobolevCLM_injective A hsphere (le_refl 0)
      apply Subtype.ext
      simp only [lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
    rw [hid]
    exact hw
  have hw_mem : lowerLinkJet A (Nat.zero_le 0) w.val ∈ superlinearSubspace A k :=
    (is_superlinear_section_iff w.val).1 ((mem_linkHighSobolevSubspace_iff A w.val).1 w.property)
  constructor
  · intro hv
    have heq := lowerLinkJet_eq_of_has_jacobi_value A hr hv hw'
    exact ⟨(is_superlinear_section_iff v).2 (heq ▸ hw_mem), fun i => (congrArg (fun z => ⟪(b i).val, z⟫_ℝ) heq).trans (hcoef i)⟩
  · rintro ⟨hv, hvc⟩
    let x : ↥(superlinearSubspace A k) := ⟨lowerLinkJet A (Nat.zero_le s) v, (is_superlinear_section_iff v).1 hv⟩
    let y : ↥(superlinearSubspace A k) := ⟨lowerLinkJet A (Nat.zero_le 0) w.val, hw_mem⟩
    have hxy : x = y := by
      apply b.repr.injective
      apply lp.ext
      funext i
      simp only [b.repr_apply_apply]
      change ⟪(b i).val, lowerLinkJet A (Nat.zero_le s) v⟫_ℝ =
        ⟪(b i).val, lowerLinkJet A (Nat.zero_le 0) w.val⟫_ℝ
      exact (hvc i).trans (hcoef i).symm
    have heq : lowerLinkSobolevCLM A (Nat.zero_le s) v = w.val := by
      apply lowerLinkSobolevCLM_injective A hsphere (Nat.zero_le 0)
      apply Subtype.ext
      rw [lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_val, lowerLinkJet_lowerLinkSobolevCLM]
      exact congrArg Subtype.val hxy
    apply (has_jacobi_value_iff_lower_orders A σ hr u v).2
    rw [heq]
    exact hw

end Schauder
