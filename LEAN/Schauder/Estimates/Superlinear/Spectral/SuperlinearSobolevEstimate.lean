import Schauder.Estimates.Superlinear.Spectral.SuperlinearSobolevPullback
import Schauder.Analysis.Holder.CylinderHolderContraction

/-! Transfer the weighted estimate through the angular spectral coordinates. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal NNReal Topology

open private superlinearEstimateAtExponent from Schauder.SuperlinearEstimate

/-- The normalized weighted estimate on a projected Hilbert block follows
from bounded coordinate maps respecting the two graph weights. The estimate
constant is uniform over the coordinate realizations with the given bounds. -/
theorem exists_superlinearEstimateAtExponent_of_spectral_coordinates
    (k n : ℕ) {α : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
    {γ gap : ℝ} (hαγ : (α : ℝ) < γ) (hgap : gap = γ * (γ + k)) (B D : ℝ≥0) :
    ∃ C : ℝ≥0, ∀ (I E E₁ E₂ : Type*)
      [NormedAddCommGroup E] [NormedSpace ℝ E]
      [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
      [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
      (e : I ↪ ℕ) (eigen : I → ℝ), (∀ i, gap ≤ eigen i) →
      ∀ (P : E ≃L[ℝ] lp (fun _ : I => ℝ) 2)
        (L₁ : E₁ →L[ℝ] E) (L₂ : E₂ →L[ℝ] E)
        (R₁ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₁) (R₂ : lp (fun _ : I => ℝ) 2 →L[ℝ] E₂)
        (J : E₂ → E → Prop),
        ‖P.toContinuousLinearMap‖ ≤ B → ‖P.symm.toContinuousLinearMap‖ ≤ D →
        (∀ x, ‖R₁ x‖ ≤ (D : ℝ) * ‖x‖) → (∀ x, ‖R₂ x‖ ≤ (D : ℝ) * ‖x‖) →
        Function.Injective L₂ →
        (∀ x i, √(eigen i) * P (L₁ (R₁ x)) i = x i) →
        (∀ x i, eigen i * P (L₂ (R₂ x)) i = x i) →
        (∀ u v, J u v ↔ ∀ i, P v i = eigen i * P (L₂ u) i) →
        superlinearEstimateAtExponent k n α C γ (fun _ => True) (fun _ => True)
          (fun u v => L₁ u = v) (fun u v => L₂ u = v) J := by
  obtain ⟨K, hK⟩ := exists_superlinear_weighted_indexed_spectral_estimate k n hα hα₁ hαγ hgap
  let N : ℝ≥0 := (n + 1 : ℕ)
  let C : ℝ≥0 := 2 * (1 + N + N * N) * D * K * B
  refine ⟨C, ?_⟩
  intro I E E₁ E₂ _ _ _ _ _ _ e eigen heigen P L₁ L₂ R₁ R₂ J hP hP' hR₁ hR₂ hL₂ h₁ h₂ hJ
  intro _ q f _ hq hqsize hf hEq R z
  let A := P.toContinuousLinearMap
  let Aq (p : Point n) := normalizedSuperlinearBase k q p - f p
  have hpos_gap : 0 < gap := by
    rw [hgap]
    exact mul_pos (α.coe_nonneg.trans_lt hαγ)
      (add_pos_of_pos_of_nonneg (α.coe_nonneg.trans_lt hαγ) (Nat.cast_nonneg k))
  have hpos_eigen (i : I) := hpos_gap.trans_le (heigen i)
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have hzsize : cylSup 1 z < ⊤ := by
    apply lt_of_le_of_lt _ hqsize
    refine iSup_le fun p => le_iSup_of_le p ?_
    apply ENNReal.ofReal_le_ofReal
    change ‖p.val.1 • q p.val‖ ≤ ‖q p.val‖
    rw [norm_smul, Real.norm_of_nonneg p.property.1.1.le]
    exact mul_le_of_le_one_left (norm_nonneg _) p.property.1.2.le
  let Z := (cylSup 1 z).toNNReal
  have hbound (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖(P ∘ q) p‖ ≤ (↑(B * (cylSup 1 q).toNNReal) : ℝ) := by
    apply (A.le_of_opNorm_le hP _).trans
    rw [NNReal.coe_mul, ENNReal.coe_toNNReal_eq_toReal]
    exact mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hqsize hp) B.coe_nonneg
  have hanchor (p : Point n) (hp : p ∈ cylinder n 1) :
      p.1 * ‖(P ∘ q) p‖ ≤ (↑(B * Z) : ℝ) := by
    calc
      _ ≤ p.1 * ((B : ℝ) * ‖q p‖) := mul_le_mul_of_nonneg_left (A.le_of_opNorm_le hP _) hp.1.1.le
      _ = (B : ℝ) * ‖z p‖ := by
        change _ = (B : ℝ) * ‖p.1 • q p‖
        rw [norm_smul, Real.norm_of_nonneg hp.1.1.le]
        ring
      _ ≤ _ := by
        rw [NNReal.coe_mul, show (Z : ℝ) = (cylSup 1 z).toReal from
          ENNReal.coe_toNNReal_eq_toReal (cylSup 1 z)]
        exact mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hzsize hp) B.coe_nonneg
  have hfLe : cylHolder α 1 (P ∘ f) ≤ (B : ℝ≥0∞) * cylHolder α 1 f :=
    cylHolder_comp_clm_le A hP α 1 f
  have hfB : (B : ℝ≥0∞) * cylHolder α 1 f < ⊤ := ENNReal.mul_lt_top ENNReal.coe_lt_top hf
  have hf' := hfLe.trans_lt hfB
  have hdiag (p : Point n) (hp : p ∈ cylinder n 1) (i : I) :
      (P ∘ Aq) p i = eigen i * (P ∘ q) p i := by
    obtain ⟨u, hu, hJu⟩ := hEq p hp
    have h := (hJ u (Aq p)).mp hJu i
    rw [hu] at h
    exact h
  have hPDE (p : Point n) (hp : p ∈ cylinder n 1) :
      normalizedSuperlinearBase k (P ∘ q) p = (P ∘ f) p + (P ∘ Aq) p := by
    change normalizedSuperlinearBase k (A ∘ q) p = A (f p) + A (Aq p)
    rw [normalizedSuperlinearBase_comp_clm A k (hq.contDiffAt (hopen.mem_nhds hp)), ← map_add]
    congr 1
    dsimp only [Aq]
    abel
  obtain ⟨F, hF, hrows⟩ := hK I e eigen heigen (q := P ∘ q) (Aq := P ∘ Aq) (f := P ∘ f)
    (Manchor := B * Z) (Mbound := B * (cylSup 1 q).toNNReal)
    (A.contDiff.comp_contDiffOn hq) hbound hanchor hf' hdiag hPDE
  let M := (cylHolder α 1 (P ∘ f)).toNNReal + B * Z
  obtain ⟨Q, G, hQ, hG, hnorm, htrace, htG, htH⟩ :=
    superlinearSobolev_pullback α P L₁ L₂ hL₂ eigen hpos_eigen J hJ R₁ R₂ h₁ h₂
      (M := K * M) hR₁ hR₂ hP' hq F hF hrows
  have hM : M ≤ B * ((cylHolder α 1 f).toNNReal + Z) := by
    have h := ENNReal.toNNReal_mono hfB.ne hfLe
    simp only [ENNReal.toNNReal_mul, ENNReal.toNNReal_coe] at h
    rw [mul_add]
    exact add_le_add h le_rfl
  have hcoeff : ((2 * (1 + N + N * N) * D * (K * M) : ℝ≥0) : ℝ≥0∞) ≤
      (C : ℝ≥0∞) * (cylHolder α 1 f + cylSup 1 z) := by
    calc
      _ ≤ ((2 * (1 + N + N * N) * D * (K * (B * ((cylHolder α 1 f).toNNReal + Z))) : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hM (by positivity)) (by positivity))
      _ = _ := by
        rw [show 2 * (1 + N + N * N) * D * (K * (B * ((cylHolder α 1 f).toNNReal + Z))) =
          C * ((cylHolder α 1 f).toNNReal + Z) by dsimp only [C]; ring]
        rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_toNNReal hf.ne,
          show (Z : ℝ≥0∞) = cylSup 1 z from ENNReal.coe_toNNReal hzsize.ne]
  refine ⟨Q, G, hQ, hG, hnorm.trans hcoeff, ?_, htG, htH⟩
  intro y hy
  obtain ⟨a, b, ha, hb, hab, hu⟩ := htrace y hy
  exact ⟨a, b, ha, hb, trivial, hab, fun a' _ => hu a'⟩

end Schauder
