import Schauder.Estimates.Exceptional.ExceptionalAnnularFDeriv
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-! Estimates on the original annular balls for compactness away from the spine. -/

namespace Schauder

open Metric Set
open scoped ContDiff NNReal

noncomputable section

/-- A Lipschitz change of coordinates controls the supremum and the
Hölder seminorm by the same constant. -/
theorem HolderBoundOn.comp_dist_le_mul {X Y F : Type*}
    [PseudoMetricSpace X] [PseudoMetricSpace Y] [NormedAddCommGroup F]
    {s : Set X} {t : Set Y} {A : X → Y} {f : Y → F} {α B L : ℝ≥0}
    (hA : MapsTo A s t) (hD : ∀ x y, dist (A x) (A y) ≤ (L : ℝ) * dist x y)
    (hf : HolderBoundOn α t f B) :
    HolderBoundOn α s (f ∘ A) (max 1 (L ^ (α : ℝ)) * B) := by
  let P : ℝ≥0 := max 1 (L ^ (α : ℝ))
  have hP : 1 ≤ (P : ℝ) := by exact_mod_cast (le_max_left (1 : ℝ≥0) (L ^ (α : ℝ)))
  have hLP : (L : ℝ) ^ (α : ℝ) ≤ (P : ℝ) := by
    exact_mod_cast (le_max_right (1 : ℝ≥0) (L ^ (α : ℝ)))
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · change ‖f (A x)‖ ≤ ↑(P * B)
    rw [NNReal.coe_mul]
    exact (hf.norm_le _ (hA hx)).trans (le_mul_of_one_le_left B.coe_nonneg hP)
  · change dist (f (A x)) (f (A y)) ≤ ↑(P * B) * dist x y ^ (α : ℝ)
    calc
      _ ≤ (B : ℝ) * dist (A x) (A y) ^ (α : ℝ) := hf.holder.dist_le (hA hx) (hA hy)
      _ ≤ (B : ℝ) * ((L : ℝ) * dist x y) ^ (α : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hD x y) α.coe_nonneg) B.coe_nonneg
      _ = ((L : ℝ) ^ (α : ℝ) * B) * dist x y ^ (α : ℝ) := by
        rw [Real.mul_rpow L.coe_nonneg dist_nonneg]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hLP B.coe_nonneg) (Real.rpow_nonneg dist_nonneg _)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- For each center at positive radius, a common bound controls the value,
derivative, and Hessian on the original inner ball. This form applies
unchanged to solutions on different open domains containing the outer ball. -/
theorem exists_exceptional_annular_unscaled_fderiv_estimate {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) (k : ℕ) (c : ℝ) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (p : V) :
    let ρ := superlinearRadius (e i₀) p
    0 < ρ → ∃ K : ℝ≥0, ∀ {q f : V → ℝ} {M G : ℝ≥0},
      ContDiffOn ℝ 2 q (ball p (ρ / 8)) →
      (∀ x ∈ ball p (ρ / 8), ‖q x‖ ≤ M) →
      HolderBoundOn α (ball p (ρ / 8)) f G →
      (∀ x ∈ ball p (ρ / 8), superlinearRadialOperator (k : ℝ) (e i₀) q x + c * q x = f x) →
      let S := ball p (ρ / 16)
      HolderBoundOn α S q (K * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ q) (K * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ (fderiv ℝ q)) (K * (M + G)) := by
  intro ρ hρ
  obtain ⟨C, hC⟩ := exists_exceptional_annular_fderiv_estimate φ k c hα₀ hα₁ e i₀
  let L : ℝ≥0 := ⟨ρ, hρ.le⟩
  let P : ℝ≥0 := max 1 (L ^ (α : ℝ))
  let Q : ℝ≥0 := max 1 (L⁻¹ ^ (α : ℝ))
  let J : ℝ≥0 := 1 + ‖ρ⁻¹‖₊ + ‖(ρ ^ 2)⁻¹‖₊
  refine ⟨J * Q * C * P, ?_⟩
  intro q f M G hq hM hG heq S
  let T (x : V) := p + ρ • x
  let A (x : V) := ρ⁻¹ • (x - p)
  let u := q ∘ T
  let S₀ := ball (0 : V) (1 / 16)
  let B := Q * (C * (P * (M + G)))
  have hT : MapsTo T (ball (0 : V) (1 / 8)) (ball p (ρ / 8)) := by
    simpa only [T, div_eq_mul_inv, one_mul] using mapsTo_exceptional_rescale_ball p hρ (1 / 8)
  have hTA (x : V) : T (A x) = x := by
    dsimp only [T, A]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  have hA : MapsTo A S S₀ := by
    intro x hx
    apply mem_ball_zero_iff.mpr
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), mul_comm,
      ← div_eq_mul_inv, div_lt_iff₀ hρ, ← dist_eq_norm, ← mem_ball]
    change x ∈ ball p (1 / 16 * ρ)
    rw [show (1 / 16 : ℝ) * ρ = ρ / 16 by ring]
    exact hx
  have hTd (x y : V) : dist (T x) (T y) = (L : ℝ) * dist x y := by
    change dist (T x) (T y) = ρ * dist x y
    simp only [T, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_of_nonneg hρ.le]
  have hAd (x y : V) : dist (A x) (A y) = (↑(L⁻¹) : ℝ) * dist x y := by
    rw [NNReal.coe_inv]
    change dist (A x) (A y) = ρ⁻¹ * dist x y
    simp only [A, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
  have hsrc : HolderBoundOn α (ball (0 : V) (1 / 8)) (f ∘ T) (P * G) :=
    hG.comp_dist_le_mul hT (fun x y => (hTd x y).le)
  obtain ⟨h₀, h₁, h₂⟩ := hC p hρ hq hM hsrc heq
  have hP : 1 ≤ P := le_max_left _ _
  have hB : Q * (C * (M + P * G)) ≤ B := by
    apply mul_le_mul_of_nonneg_left _ zero_le
    apply mul_le_mul_of_nonneg_left _ zero_le
    rw [mul_add]
    exact add_le_add (le_mul_of_one_le_left' hP) le_rfl
  have hpull₀ := (h₀.comp_dist_le_mul hA (fun x y => (hAd x y).le)).mono hB
  have hpull₁ := (h₁.comp_dist_le_mul hA (fun x y => (hAd x y).le)).mono hB
  have hpull₂ := (h₂.comp_dist_le_mul hA (fun x y => (hAd x y).le)).mono hB
  have hqAt (x : V) (hx : x ∈ S) : ContDiffAt ℝ 2 q x := by
    have hsub : S ⊆ ball p (ρ / 8) := ball_subset_ball (by linarith only [hρ])
    exact hq.contDiffAt (isOpen_ball.mem_nhds (hsub hx))
  have hdu (x : V) (hx : x ∈ S) :
      fderiv ℝ u (A x) = ρ • fderiv ℝ q x := by
    have hq' : DifferentiableAt ℝ q (T (A x)) := by
      rw [hTA]
      exact (hqAt x hx).differentiableAt (by norm_num)
    ext w
    change fderiv ℝ u (A x) w = ρ • fderiv ℝ q x w
    calc
      _ = ρ • fderiv ℝ q (T (A x)) w := fderiv_spine_rescale_apply hq' w
      _ = _ := by rw [hTA]
  have hdd (x : V) (hx : x ∈ S) :
      fderiv ℝ (fderiv ℝ u) (A x) = ρ ^ 2 • fderiv ℝ (fderiv ℝ q) x := by
    have hq' : ContDiffAt ℝ 2 q (T (A x)) := by
      rw [hTA]
      exact hqAt x hx
    have huAt : ContDiffAt ℝ 2 u (A x) :=
      hq'.comp (A x) (contDiff_const.add (contDiff_id.const_smul ρ)).contDiffAt
    have huD := (huAt.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hqD := (hq'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (fderiv ℝ u) (A x) v w = ρ ^ 2 • fderiv ℝ (fderiv ℝ q) x v w
    calc
      _ = fderiv ℝ (fun y => fderiv ℝ u y w) (A x) v :=
        (TauCeti.fderiv_clm_apply_const_apply huD w v).symm
      _ = ρ ^ 2 • fderiv ℝ (fun y => fderiv ℝ q y w) (T (A x)) v :=
        fderiv_fderiv_spine_rescale_apply hq' v w
      _ = ρ ^ 2 • fderiv ℝ (fderiv ℝ q) (T (A x)) v w :=
        congrArg (fun z : ℝ => ρ ^ 2 • z) (TauCeti.fderiv_clm_apply_const_apply hqD w v)
      _ = _ := by rw [hTA]
  have hK : J * Q * C * P * (M + G) = J * B := by
    dsimp only [B]
    ring
  rw [hK]
  have hJ₀ : 1 ≤ J := le_trans (le_add_right le_rfl) (le_add_right le_rfl)
  have hJ₁ : ‖ρ⁻¹‖₊ ≤ J := le_trans (le_add_left le_rfl) (le_add_right le_rfl)
  have hJ₂ : ‖(ρ ^ 2)⁻¹‖₊ ≤ J := le_add_left le_rfl
  refine ⟨(hpull₀.congr fun x _ => congrArg q (hTA x)).mono ?_, ?_, ?_⟩
  · exact le_mul_of_one_le_left' hJ₀
  · refine ((hpull₁.const_smul ρ⁻¹).congr (fun x hx => ?_)).mono
      (mul_le_mul_of_nonneg_right hJ₁ zero_le)
    change ρ⁻¹ • fderiv ℝ u (A x) = fderiv ℝ q x
    rw [hdu x hx, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
  · refine ((hpull₂.const_smul (ρ ^ 2)⁻¹).congr (fun x hx => ?_)).mono
      (mul_le_mul_of_nonneg_right hJ₂ zero_le)
    change (ρ ^ 2)⁻¹ • fderiv ℝ (fderiv ℝ u) (A x) = fderiv ℝ (fderiv ℝ q) x
    rw [hdd x hx, smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hρ.ne'), one_smul]

end

end Schauder
