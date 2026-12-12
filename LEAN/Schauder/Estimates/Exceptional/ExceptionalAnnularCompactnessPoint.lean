import Schauder.Estimates.Exceptional.ExceptionalAnnularCompactness
import Schauder.Estimates.Superlinear.Interior.SuperlinearBaseChart

/-! The local compactness estimates in the original product coordinates. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal

noncomputable section

private def precomposeCLM {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] F) :
    (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) :=
  (ContinuousLinearMap.compL ℝ E F G).flip T

private theorem holderBoundOn_precomposeCLM {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : E →L[ℝ] F)
    {s : Set X} {α K : ℝ≥0} {f : X → F →L[ℝ] G} (hf : HolderBoundOn α s f K) :
    HolderBoundOn α s (fun x => (f x).comp T) (‖T‖₊ * K) := by
  let L : (F →L[ℝ] G) →L[ℝ] (E →L[ℝ] G) := precomposeCLM T
  have hL : ‖L‖ ≤ ‖T‖ := by
    refine L.opNorm_le_bound (norm_nonneg _) fun H => ?_
    change ‖H.comp T‖ ≤ ‖T‖ * ‖H‖
    exact (H.opNorm_comp_le T).trans_eq (mul_comm _ _)
  have hL' : ‖L‖₊ ≤ ‖T‖₊ := by exact_mod_cast hL
  exact (hf.clm L).mono (mul_le_mul_of_nonneg_right hL' zero_le)

private theorem holderBoundOn_postcomposeCLM {X E F G : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (T : F →L[ℝ] G)
    {s : Set X} {α K : ℝ≥0} {f : X → E →L[ℝ] F} (hf : HolderBoundOn α s f K) :
    HolderBoundOn α s (fun x => T.comp (f x)) (‖T‖₊ * K) := by
  let L : (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] G) := ContinuousLinearMap.compL ℝ E F G T
  have hL : ‖L‖ ≤ ‖T‖ :=
    L.opNorm_le_bound (norm_nonneg _) fun H => T.opNorm_comp_le H
  have hL' : ‖L‖₊ ≤ ‖T‖₊ := by exact_mod_cast hL
  exact (hf.clm L).mono (mul_le_mul_of_nonneg_right hL' zero_le)

/-- A solution on a product ball of radius (p.1/8) has uniform local Hölder
bounds for the value and both Fréchet derivatives on the product ball of radius
(p.1/32). The smaller product ball lies inside the inner Hilbert ball in the
orthonormal chart. -/
theorem exists_exceptional_annular_point_fderiv_estimate (k n : ℕ) (c : ℝ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) (p : Point n) (hp : 0 < p.1) :
    ∃ K : ℝ≥0, ∀ {q f : Point n → ℝ} {M G : ℝ≥0},
      ContDiffOn ℝ 2 q (ball p (p.1 / 8)) →
      (∀ x ∈ ball p (p.1 / 8), ‖q x‖ ≤ M) →
      HolderBoundOn α (ball p (p.1 / 8)) f G →
      (∀ x ∈ ball p (p.1 / 8), normalizedSuperlinearBase k q x + c * q x = f x) →
      let S := ball p (p.1 / 32)
      HolderBoundOn α S q (K * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ q) (K * (M + G)) ∧
        HolderBoundOn α S (fderiv ℝ (fderiv ℝ q)) (K * (M + G)) := by
  let A := spineBaseChart n
  let B := A.symm.toContinuousLinearMap
  let x₀ := A.symm p
  let e := spineBaseBasis n
  let φ : ContDiffBump (0 : SpineBase n) :=
    { rIn := 1 / 2, rOut := 1, rIn_pos := by norm_num, rIn_lt_rOut := by norm_num }
  have hr : superlinearRadius (e (.inl ())) x₀ = p.1 := by
    rw [show e (.inl ()) = spineBaseRadial n from rfl, superlinearRadius_spineBase]
    rw [show spineBaseChart n x₀ = p from A.apply_symm_apply p]
  obtain ⟨K, hK⟩ := exists_exceptional_annular_unscaled_fderiv_estimate
    φ k c hα₀ hα₁ e (.inl ()) x₀ (by rw [hr]; exact hp)
  dsimp only at hK
  rw [hr] at hK
  let P : (SpineBase n →L[ℝ] ℝ) →L[ℝ] (Point n →L[ℝ] ℝ) :=
    precomposeCLM B
  let J : ℝ≥0 := 1 + ‖B‖₊ + ‖P‖₊ * ‖B‖₊
  let L : ℝ≥0 := max 1 ((2 : ℝ≥0) ^ (α : ℝ))
  refine ⟨J * L * K, ?_⟩
  intro q f M G hq hM hG heq S
  let u := q ∘ A
  let g := f ∘ A
  have hAB (x : Point n) : A (B x) = x := A.apply_symm_apply x
  have hdistA (x y : SpineBase n) : dist (A x) (A y) ≤ dist x y := by
    rw [dist_eq_norm, ← map_sub, dist_eq_norm x y, Prod.norm_def, max_le_iff]
    exact ⟨WithLp.norm_fst_le ℝ (x - y), WithLp.norm_snd_le ℝ (x - y)⟩
  have hdistB (x y : Point n) : dist (B x) (B y) ≤ 2 * dist x y := by
    calc
      _ ≤ jointDist x y := by
        have h := spineBase_dist_le_jointDist (B x) (B y)
        change dist (B x) (B y) ≤ jointDist (A (B x)) (A (B y)) at h
        simpa only [hAB] using h
      _ ≤ _ := by
        rw [jointDist, ← Real.norm_eq_abs, dist_eq_norm, Prod.norm_def, two_mul]
        exact add_le_add (le_max_left _ _) (le_max_right _ _)
  have hA : MapsTo A (ball x₀ (p.1 / 8)) (ball p (p.1 / 8)) := by
    intro x hx
    apply mem_ball.mpr
    calc
      dist (A x) p = dist (A x) (A x₀) := by rw [show A x₀ = p from A.apply_symm_apply p]
      _ ≤ dist x x₀ := hdistA x x₀
      _ < _ := mem_ball.mp hx
  have hB : MapsTo B S (ball x₀ (p.1 / 16)) := by
    intro x hx
    have hh : dist x p < p.1 / 32 := mem_ball.mp hx
    apply mem_ball.mpr
    change dist (B x) (B p) < _
    exact (hdistB x p).trans_lt (by linarith only [hh])
  have hU : ContDiffOn ℝ 2 u (ball x₀ (p.1 / 8)) :=
    hq.comp A.toContinuousLinearMap.contDiff.contDiffOn hA
  have hF : HolderBoundOn α (ball x₀ (p.1 / 8)) g G := by
    have h := hG.comp_dist_le_mul (L := 1) hA (fun x y => by
      simpa only [NNReal.coe_one, one_mul] using hdistA x y)
    simpa only [NNReal.one_rpow, max_self, one_mul] using h
  have hEq (x : SpineBase n) (hx : x ∈ ball x₀ (p.1 / 8)) :
      superlinearRadialOperator (k : ℝ) (e (.inl ())) u x + c * u x = g x := by
    have h := normalizedSuperlinearBase_spineBaseChart k q x
      (hq.contDiffAt (isOpen_ball.mem_nhds (hA hx)))
    change superlinearRadialOperator (k : ℝ) (e (.inl ())) u x =
      normalizedSuperlinearBase k q (A x) at h
    rw [h]
    exact heq _ (hA hx)
  obtain ⟨h₀, h₁, h₂⟩ := hK hU (fun x hx => hM _ (hA hx)) hF hEq
  have hdist (x y : Point n) : dist (B x) (B y) ≤ (↑(2 : ℝ≥0) : ℝ) * dist x y :=
    hdistB x y
  have h₀' := h₀.comp_dist_le_mul hB hdist
  have h₁' := holderBoundOn_precomposeCLM B (h₁.comp_dist_le_mul hB hdist)
  have h₂' := holderBoundOn_postcomposeCLM P
    (holderBoundOn_precomposeCLM B (h₂.comp_dist_le_mul hB hdist))
  rw [← mul_assoc] at h₂'
  have hcomp : u ∘ B = q := by
    funext x
    exact congrArg q (hAB x)
  have huAt (x : Point n) (hx : x ∈ S) : ContDiffAt ℝ 2 u (B x) :=
    hU.contDiffAt (isOpen_ball.mem_nhds ((ball_subset_ball (by linarith only [hp])) (hB hx)))
  have hJ₀ : 1 ≤ J := (le_add_right le_rfl).trans (le_add_right le_rfl)
  have hJ₁ : ‖B‖₊ ≤ J := (le_add_left le_rfl).trans (le_add_right le_rfl)
  have hJ₂ : ‖P‖₊ * ‖B‖₊ ≤ J := le_add_left le_rfl
  have hbound : J * L * K * (M + G) = J * (L * (K * (M + G))) := by ring
  rw [hbound]
  refine ⟨(h₀'.congr fun x _ => congrFun hcomp x).mono (le_mul_of_one_le_left' hJ₀), ?_, ?_⟩
  · refine (h₁'.congr fun x hx => ?_).mono (mul_le_mul_of_nonneg_right hJ₁ zero_le)
    change (fderiv ℝ u (B x)).comp B = fderiv ℝ q x
    rw [← hcomp]
    exact (((huAt x hx).differentiableAt (by norm_num)).hasFDerivAt.comp x B.hasFDerivAt).fderiv.symm
  · refine (h₂'.congr fun x hx => ?_).mono (mul_le_mul_of_nonneg_right hJ₂ zero_le)
    apply ContinuousLinearMap.ext
    intro v
    apply ContinuousLinearMap.ext
    intro w
    change fderiv ℝ (fderiv ℝ u) (B x) (B v) (B w) = fderiv ℝ (fderiv ℝ q) x v w
    rw [← hcomp]
    exact (fderiv_fderiv_comp_clm_apply_of_contDiffAt B u x v w (huAt x hx)).symm

end

end Schauder
