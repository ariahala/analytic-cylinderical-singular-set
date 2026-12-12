import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Normed.Operator.Holder
import TauCeti.Topology.MetricSpace.Holder
import Mathlib.Topology.MetricSpace.HolderNorm
import Mathlib.Tactic

/-! Localization and the freezing error for the interior estimate in Proposition 4.4. -/

namespace Schauder

open Metric Set TauCeti
open scoped ContDiff Gradient Laplacian NNReal ENNReal

noncomputable section

variable {V E F G : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- A common bound for the supremum norm and the Hölder seminorm on a set. -/
structure HolderBoundOn {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (α : ℝ≥0) (s : Set X) (f : X → Y) (M : ℝ≥0) : Prop where
  norm_le : ∀ x ∈ s, ‖f x‖ ≤ ↑M
  holder : HolderOnWith M α f s

namespace HolderBoundOn

variable {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
  {α M N : ℝ≥0} {s t : Set X} {f g : X → Y}

theorem mono (h : HolderBoundOn α s f M) (hMN : M ≤ N) : HolderBoundOn α s f N :=
  ⟨fun x hx => (h.norm_le x hx).trans (by exact_mod_cast hMN), h.holder.mono_const hMN⟩

theorem mono_set (h : HolderBoundOn α s f M) (hts : t ⊆ s) : HolderBoundOn α t f M :=
  ⟨fun x hx => h.norm_le x (hts hx), h.holder.mono hts⟩

theorem congr (hf : HolderBoundOn α s f M) (hfg : EqOn f g s) : HolderBoundOn α s g M :=
  ⟨fun x hx => (hfg hx) ▸ hf.norm_le x hx, hf.holder.congr hfg⟩

theorem add (hf : HolderBoundOn α s f M) (hg : HolderBoundOn α s g N) :
    HolderBoundOn α s (fun x => f x + g x) (M + N) := by
  refine ⟨fun x hx => (norm_add_le _ _).trans ?_, hf.holder.add hg.holder⟩
  exact_mod_cast add_le_add (hf.norm_le x hx) (hg.norm_le x hx)

theorem sub (hf : HolderBoundOn α s f M) (hg : HolderBoundOn α s g N) :
    HolderBoundOn α s (fun x => f x - g x) (M + N) := by
  refine ⟨fun x hx => (norm_sub_le _ _).trans ?_, hf.holder.sub hg.holder⟩
  exact_mod_cast add_le_add (hf.norm_le x hx) (hg.norm_le x hx)

theorem clm {f : X → F} (hf : HolderBoundOn α s f M) (L : F →L[ℝ] G) :
    HolderBoundOn α s (fun x => L (f x)) (‖L‖₊ * M) := by
  refine ⟨fun x hx => (L.le_opNorm _).trans ?_, ?_⟩
  · push_cast
    exact mul_le_mul_of_nonneg_left (hf.norm_le x hx) (norm_nonneg L)
  · refine HolderOnWith.of_dist_le fun x hx y hy => ?_
    rw [dist_eq_norm, ← map_sub, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_eq_norm] using hf.holder.dist_le hx hy) (norm_nonneg L))

theorem const_smul [NormedSpace ℝ Y] (hf : HolderBoundOn α s f M) (c : ℝ) :
    HolderBoundOn α s (fun x => c • f x) (‖c‖₊ * M) := by
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · rw [norm_smul, NNReal.coe_mul, coe_nnNorm]
    exact mul_le_mul_of_nonneg_left (hf.norm_le x hx) (norm_nonneg _)
  · rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by simpa only [dist_eq_norm] using hf.holder.dist_le hx hy)
      (norm_nonneg _)

end HolderBoundOn

variable {X Y : Type*} [MetricSpace X] [NormedAddCommGroup Y]

/-- The greater of the supremum norm and Hölder seminorm on a set, with infinity
allowed for unbounded data. -/
def eHolderBoundOn (α : ℝ≥0) (s : Set X) (f : X → Y) : ℝ≥0∞ :=
  max (⨆ x : s, (‖f x‖₊ : ℝ≥0∞)) (eHolderNorm α (s.domRestrict f))

theorem HolderBoundOn.eHolderBoundOn_le {α M : ℝ≥0} {s : Set X} {f : X → Y}
    (h : HolderBoundOn α s f M) : eHolderBoundOn α s f ≤ M := by
  refine max_le (iSup_le fun x => ?_) h.holder.holderWith.eHolderNorm_le
  exact_mod_cast h.norm_le x x.2

theorem holderBoundOn_toNNReal_eHolderBoundOn {α M : ℝ≥0} {s : Set X} {f : X → Y}
    (h : HolderBoundOn α s f M) :
    HolderBoundOn α s f (eHolderBoundOn α s f).toNNReal := by
  have hfinite : eHolderBoundOn α s f ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top h.eHolderBoundOn_le
  constructor
  · intro x hx
    have hle : (‖f x‖₊ : ℝ≥0∞) ≤ eHolderBoundOn α s f :=
      (le_iSup (fun y : s => (‖f y‖₊ : ℝ≥0∞)) ⟨x, hx⟩).trans (le_max_left _ _)
    rw [← ENNReal.coe_toNNReal hfinite] at hle
    exact_mod_cast hle
  · have ht : MemHolder α (s.domRestrict f) := ⟨M, h.holder.holderWith⟩
    have hsmall : nnHolderNorm α (s.domRestrict f) ≤ (eHolderBoundOn α s f).toNNReal := by
      apply ENNReal.coe_le_coe.mp
      rw [ENNReal.coe_toNNReal hfinite]
      exact coe_nnHolderNorm_le_eHolderNorm.trans (le_max_right _ _)
    have hhold : HolderWith (nnHolderNorm α (s.domRestrict f)) α (s.domRestrict f) :=
      MemHolder.holderWith (r := α) (f := s.domRestrict f) ht
    exact (HolderWith.restrict_iff.mp hhold).mono_const hsmall

theorem holderBoundOn_iff_eHolderBoundOn_le {α M : ℝ≥0} {s : Set X} {f : X → Y}
    (h : ∃ N, HolderBoundOn α s f N) : HolderBoundOn α s f M ↔ eHolderBoundOn α s f ≤ M := by
  obtain ⟨N, hN⟩ := h
  refine ⟨HolderBoundOn.eHolderBoundOn_le, fun hM => (holderBoundOn_toNNReal_eHolderBoundOn hN).mono ?_⟩
  exact ENNReal.toNNReal_mono ENNReal.coe_ne_top hM

theorem HolderBoundOn.smul {α M N : ℝ≥0} {s : Set X} {a : X → ℝ} {f : X → F}
    (ha : HolderBoundOn α s a M) (hf : HolderBoundOn α s f N) :
    HolderBoundOn α s (fun x => a x • f x) (2 * M * N) := by
  let B : ℝ →L[ℝ] F →L[ℝ] F := ContinuousLinearMap.lsmul ℝ ℝ
  have hB : ‖B‖₊ ≤ 1 := ContinuousLinearMap.opNNNorm_lsmul_le
  refine ⟨fun x hx => ?_, (B.holderOnWith_comp₂ ha.holder hf.holder ha.norm_le hf.norm_le).mono_const ?_⟩
  · rw [norm_smul]
    calc
      _ ≤ (M : ℝ) * N := mul_le_mul (ha.norm_le x hx) (hf.norm_le x hx) (norm_nonneg _) M.coe_nonneg
      _ ≤ (↑(2 * M * N : ℝ≥0) : ℝ) := by push_cast; nlinarith [M.coe_nonneg, N.coe_nonneg]
  · calc
      _ ≤ 1 * (M * N + N * M) := mul_le_mul_of_nonneg_right hB zero_le
      _ = _ := by ring

private theorem holderBoundOn_bilinear_of_eq_zero {X : Type*} [PseudoMetricSpace X]
    {α M N : ℝ≥0} {s : Set X} {f : X → E} {g : X → F}
    (B : E →L[ℝ] F →L[ℝ] G)
    (hf : HolderBoundOn α s f M) (hg : HolderBoundOn α univ g N) (hg0 : ∀ x ∉ s, g x = 0) :
    HolderBoundOn α univ (fun x => B (f x) (g x)) (‖B‖₊ * (M * N + N * M)) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · by_cases hx : x ∈ s
    · refine (B.le_opNorm₂ _ _).trans ?_
      have hbound : ‖B‖ * ‖f x‖ * ‖g x‖ ≤ ‖B‖ * (↑M * ↑N : ℝ) := by
        rw [mul_assoc]
        gcongr
        · exact hf.norm_le x hx
        · exact hg.norm_le x (mem_univ _)
      refine hbound.trans ?_
      push_cast
      gcongr
      exact le_add_of_nonneg_right (by positivity)
    · simp only [hg0 x hx, map_zero, norm_zero]
      positivity
  · exact (B.holderWith_comp₂_of_eq_zero hf.holder (holderOnWith_univ.mp hg.holder)
      hf.norm_le (fun x _ => hg.norm_le x (mem_univ _)) hg0).holderOnWith univ

theorem holderBoundOn_smul_of_eq_zero
    {X : Type*} [PseudoMetricSpace X] {α M N : ℝ≥0} {s : Set X} {a : X → ℝ} {g : X → F}
    (ha : HolderBoundOn α s a M) (hg : HolderBoundOn α univ g N) (hg0 : ∀ x ∉ s, g x = 0) :
    HolderBoundOn α univ (fun x => a x • g x) (2 * M * N) := by
  refine (holderBoundOn_bilinear_of_eq_zero (ContinuousLinearMap.lsmul ℝ ℝ) ha hg hg0).mono ?_
  calc
    _ ≤ 1 * (M * N + N * M) := mul_le_mul_of_nonneg_right ContinuousLinearMap.opNNNorm_lsmul_le zero_le
    _ = _ := by ring

theorem holderBoundOn_cutoff_smul
    {X : Type*} [PseudoMetricSpace X] {α M N : ℝ≥0} {s : Set X} {ζ : X → ℝ} {f : X → F}
    (hζ : HolderBoundOn α univ ζ M) (hf : HolderBoundOn α s f N) (hζ0 : ∀ x ∉ s, ζ x = 0) :
    HolderBoundOn α univ (fun x => ζ x • f x) (2 * M * N) := by
  refine ⟨fun x _ => ?_, ?_⟩
  · by_cases hx : x ∈ s
    · rw [norm_smul]
      calc
        ‖ζ x‖ * ‖f x‖ ≤ (M : ℝ) * N :=
          mul_le_mul (hζ.norm_le x (mem_univ _)) (hf.norm_le x hx) (norm_nonneg _) M.coe_nonneg
        _ ≤ (↑(2 * M * N : ℝ≥0) : ℝ) := by push_cast; nlinarith [M.coe_nonneg, N.coe_nonneg]
    · simp only [hζ0 x hx, zero_smul, norm_zero]
      positivity
  · have hh := (holderOnWith_univ.mp hζ.holder).smul_of_eq_zero hf.holder
      (fun x => hζ.norm_le x (mem_univ _)) hf.norm_le hζ0
    have he : M * N + N * M = 2 * M * N := by ring
    exact (he ▸ hh).holderOnWith univ

omit [FiniteDimensional ℝ V] in
theorem holderBoundOn_cutoff_apply {α M N : ℝ≥0} {s : Set V}
    {D : V → V →L[ℝ] F} {q : V → V}
    (hD : HolderBoundOn α s D M) (hq : HolderBoundOn α univ q N) (hq0 : ∀ x ∉ s, q x = 0) :
    HolderBoundOn α univ (fun x => D x (q x)) (2 * M * N) := by
  let B : (V →L[ℝ] F) →L[ℝ] V →L[ℝ] F := (ContinuousLinearMap.apply ℝ F).flip
  have hB : ‖B‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L => ?_
    simp [B, ContinuousLinearMap.apply]
  refine (holderBoundOn_bilinear_of_eq_zero B hD hq hq0).mono ?_
  calc
    _ ≤ 1 * (M * N + N * M) := mul_le_mul_of_nonneg_right hB zero_le
    _ = _ := by ring

/-- The variation of a Lipschitz coefficient on a ball gains the power 1 − α.
This gain allows the coefficient-freezing error to be absorbed. -/
theorem holderBoundOn_coefficient_variation {α L : ℝ≥0} (hα : α ≤ 1)
    {x₀ : V} {r : ℝ≥0} (hr : 0 < r) (hr₁ : (2 : ℝ≥0) * r ≤ 1)
    {a : V → ℝ} (ha : LipschitzOnWith L a (ball x₀ r)) :
    HolderBoundOn α (ball x₀ r) (fun x => a x₀ - a x) (L * (2 * r) ^ (1 - (α : ℝ))) := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hr₁' : (2 : ℝ) * r ≤ 1 := by exact_mod_cast hr₁
  have hsize : (r : ℝ) ≤ (2 * (r : ℝ)) ^ (1 - (α : ℝ)) := by
    calc
      _ ≤ 2 * (r : ℝ) := by linarith
      _ ≤ _ := by
        conv_lhs => rw [← Real.rpow_one (2 * (r : ℝ))]
        exact Real.rpow_le_rpow_of_exponent_ge (by positivity) hr₁' (by linarith [α.coe_nonneg])
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · rw [← dist_eq_norm, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_ofNat]
    calc
      _ ≤ (L : ℝ) * dist x₀ x := ha.dist_le_mul x₀ (mem_ball_self hr') x hx
      _ ≤ _ := by
        have hdist : dist x₀ x ≤ (r : ℝ) := by simpa only [dist_comm] using (mem_ball.mp hx).le
        exact mul_le_mul_of_nonneg_left (hdist.trans hsize) L.coe_nonneg
  · have he : dist (a x₀ - a x) (a x₀ - a y) = dist (a x) (a y) := by
      simp only [Real.dist_eq]
      rw [show a x₀ - a x - (a x₀ - a y) = a y - a x by ring, abs_sub_comm]
    rw [he, NNReal.coe_mul, NNReal.coe_rpow, NNReal.coe_mul, NNReal.coe_ofNat]
    have hxy : dist x y ≤ 2 * (r : ℝ) := by
      calc
        _ ≤ dist x x₀ + dist y x₀ := dist_triangle_right _ _ _
        _ ≤ _ := by linarith [mem_ball.mp hx, mem_ball.mp hy]
    calc
      _ ≤ (L : ℝ) * dist x y := ha.dist_le_mul x hx y hy
      _ = (L : ℝ) * (dist x y ^ (1 - (α : ℝ)) * dist x y ^ (α : ℝ)) := by
        rw [← Real.rpow_add_of_nonneg dist_nonneg (by linarith [α.coe_nonneg]) α.coe_nonneg]
        simp
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow dist_nonneg hxy (sub_nonneg.mpr (by exact_mod_cast hα : (α : ℝ) ≤ 1)))
          (Real.rpow_nonneg dist_nonneg _)) L.coe_nonneg

/-- The localized frozen equation, with all terms defined globally. The data outside the
open set are immaterial because the cutoff and its derivatives vanish there. -/
theorem superlinear_frozen_source_cutoff_eq {s : Set V} (hs : IsOpen s)
    {u g : V → F} {a b ζ : V → ℝ} (A : F →L[ℝ] F) (v₁ : V) (a₀ : ℝ)
    (hu : ContDiffOn ℝ 2 u s) (hζ : ContDiff ℝ 2 ζ) (hζs : tsupport ζ ⊆ s)
    (heq : ∀ x ∈ s, Δ u x + b x • fderiv ℝ u x v₁ - a x • A (u x) = g x) :
    let v := fun x => ζ x • u x
    ∀ x, v x + a₀ • A (v x) - Δ v x =
      v x - ζ x • g x + ζ x • (b x • fderiv ℝ u x v₁) +
        (a₀ - a x) • A (v x) - (2 : ℝ) • fderiv ℝ u x (∇ ζ x) - (Δ ζ x) • u x := by
  intro v x
  by_cases hx : x ∈ s
  · have hd := (hζ.contDiffAt (x := x)).laplacian_fun_smul ((hu x hx).contDiffAt (hs.mem_nhds hx))
    change Δ v x = _ at hd
    have hΔ : Δ u x = g x - b x • fderiv ℝ u x v₁ + a x • A (u x) := by
      rw [← heq x hx]
      abel
    rw [hd, hΔ]
    simp only [v, map_smul, smul_add, smul_sub, smul_smul]
    module
  · have hz : x ∉ tsupport ζ := fun h => hx (hζs h)
    have hv : x ∉ tsupport v := fun h => hz (tsupport_smul_subset_left ζ u h)
    rw [image_eq_zero_of_notMem_tsupport hv, image_eq_zero_of_notMem_tsupport hz,
      gradient_of_notMem_tsupport hz,
      image_eq_zero_of_notMem_tsupport (fun h => hz (tsupport_laplacian_subset ζ h)),
      image_eq_zero_of_notMem_tsupport (fun h => hv (tsupport_laplacian_subset v h))]
    simp

end

end Schauder
