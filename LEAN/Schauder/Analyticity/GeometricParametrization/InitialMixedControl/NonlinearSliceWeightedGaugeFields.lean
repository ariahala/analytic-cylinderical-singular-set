import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedBaseJets
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceMovingIntersectionInterpolation

/-! # Weighted center, label, and height jets of the normalized angular slices -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff BigOperators Topology

noncomputable section

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E]

local notation "𝔹(" n ")" => ball ((1, 0) : Point n) (1 / 8)

/-- Supremum and two-point Hölder bounds on the base ball, using the joint distance. -/
def AnnularBaseHolderBound (u : Point n → E) (α M : ℝ) : Prop :=
  (∀ x ∈ 𝔹(n), ‖u x‖ ≤ M) ∧
  ∀ x ∈ 𝔹(n), ∀ y ∈ 𝔹(n), ‖u x - u y‖ ≤ M * jointDist x y ^ α

private theorem annularBaseHolderBound_of_dist {u : Point n → E} {α M C : ℝ}
    (hα : 0 ≤ α) (hC : 0 ≤ C) (hMC : M ≤ C)
    (h : (∀ x ∈ 𝔹(n), ‖u x‖ ≤ M) ∧
      ∀ x ∈ 𝔹(n), ∀ y ∈ 𝔹(n), ‖u x - u y‖ ≤ M * dist x y ^ α) :
    AnnularBaseHolderBound u α C := by
  refine ⟨fun x hx => (h.1 x hx).trans hMC, ?_⟩
  intro x hx y hy
  have hd : dist x y ≤ jointDist x y := by
    rw [jointDist, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (abs_nonneg _))
  calc
    ‖u x - u y‖ ≤ M * dist x y ^ α := h.2 x hx y hy
    _ ≤ C * dist x y ^ α := mul_le_mul_of_nonneg_right hMC (Real.rpow_nonneg dist_nonneg _)
    _ ≤ C * jointDist x y ^ α := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hd hα) hC

variable {d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedSpace ℝ E]

/-- The weighted jets of the normalized height and link label through order two,
and the weighted center derivatives of orders one and two. -/
def WeightedNormalizedSliceBounds (g₀ g₁ : Point n → Vec d × B) (v₀ v₁ : Point n → E)
    (α M : ℝ) : Prop :=
  (∀ j ≤ 2, AnnularBaseHolderBound (fun x : Point n =>
    x.1 ^ j • iteratedFDeriv ℝ j (fun y : Point n => y.1⁻¹ • (v₁ y - v₀ y)) x) α M) ∧
  (∀ j ≤ 2, AnnularBaseHolderBound (fun x : Point n =>
    x.1 ^ j • iteratedFDeriv ℝ j (fun y : Point n => (g₁ y).2 - (g₀ y).2) x) α M) ∧
  ∀ j, 1 ≤ j → j ≤ 2 → AnnularBaseHolderBound (fun x : Point n =>
    x.1 ^ (j - 1) • iteratedFDeriv ℝ j (fun y : Point n => (g₁ y).1 - (g₀ y).1) x) α M

/-- The second-order annular comparisons give one constant for all weighted
height, label, and center estimates, uniformly in the exponent and amplitude. -/
theorem exists_weightedNormalizedSliceBounds (n d : ℕ) (G H : ℝ) (hG : 0 ≤ G) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧
    ∀ {g₀ g₁ : Point n → Vec d × B} {v₀ v₁ : Point n → E} {α a : ℝ},
      0 ≤ α → α ≤ 1 → 0 ≤ a →
      ContDiffOn ℝ ∞ g₀ (unitAnnulusNormalizedBase n) →
      ContDiffOn ℝ ∞ g₁ (unitAnnulusNormalizedBase n) →
      ContDiffOn ℝ ∞ v₀ (unitAnnulusNormalizedBase n) →
      ContDiffOn ℝ ∞ v₁ (unitAnnulusNormalizedBase n) →
      HorizontalHolderBound (unitAnnulusNormalizedBase n) (g₁ - g₀) 2 α (G * a) →
      HorizontalHolderBound (unitAnnulusNormalizedBase n) (v₁ - v₀) 2 α (H * a) →
      WeightedNormalizedSliceBounds g₀ g₁ v₀ v₁ α (C * a) := by
  choose Kheight hKheight heightBound using
    fun j : ℕ => exists_normalizedBase_weightedHeightJetBound (E := E) n j j
  choose Klabel hKlabel labelBound using
    fun j : ℕ => exists_normalizedBase_weightedJetBound (E := B) n j j
  choose Kcenter hKcenter centerBound using
    fun j : ℕ => exists_normalizedBase_weightedJetBound (E := Vec d) n j (j - 1)
  let K (j : ℕ) := Kheight j * H + Klabel j * G + Kcenter j * G
  let C := ∑ j ∈ Finset.range 3, K j
  have hK (j : ℕ) : 0 ≤ K j :=
    add_nonneg (add_nonneg (mul_nonneg (hKheight j) hH) (mul_nonneg (hKlabel j) hG))
      (mul_nonneg (hKcenter j) hG)
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hK j
  have hKC (j : ℕ) (hj : j ≤ 2) : K j ≤ C :=
    Finset.single_le_sum (fun i _ => hK i) (Finset.mem_range.mpr (by omega))
  refine ⟨C, hC, ?_⟩
  intro g₀ g₁ v₀ v₁ α a hα hα₁ ha hg₀ hg₁ hv₀ hv₁ hGauge hHeight
  let S := unitAnnulusNormalizedBase n
  let label (x : Point n) := (g₁ x).2 - (g₀ x).2
  let center (x : Point n) := (g₁ x).1 - (g₀ x).1
  have hg := hg₁.sub hg₀
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hgAt (x : Point n) (hx : x ∈ S) : ContDiffAt ℝ ∞ (g₁ - g₀) x :=
    hg.contDiffAt (hS.mem_nhds hx)
  have hLabel : HorizontalHolderBound S label 2 α (G * a) :=
    hGauge.comp_left_of_opNorm_le_one (ContinuousLinearMap.snd ℝ (Vec d) B)
      (ContinuousLinearMap.norm_snd_le _ _ _) hgAt
  have hCenter : HorizontalHolderBound S center 2 α (G * a) :=
    hGauge.comp_left_of_opNorm_le_one (ContinuousLinearMap.fst ℝ (Vec d) B)
      (ContinuousLinearMap.norm_fst_le _ _ _) hgAt
  have hCa := mul_nonneg hC ha
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    have hle : Kheight j * H ≤ K j :=
      (le_add_of_nonneg_right (mul_nonneg (hKlabel j) hG)).trans
        (le_add_of_nonneg_right (mul_nonneg (hKcenter j) hG))
    apply annularBaseHolderBound_of_dist hα hCa
      (mul_le_mul_of_nonneg_right (hle.trans (hKC j hj)) ha)
    simpa only [mul_assoc] using
      heightBound j hα hα₁ (mul_nonneg hH ha) (hv₁.sub hv₀) hj hHeight
  · intro j hj
    have hle : Klabel j * G ≤ K j :=
      (le_add_of_nonneg_left (mul_nonneg (hKheight j) hH)).trans
        (le_add_of_nonneg_right (mul_nonneg (hKcenter j) hG))
    apply annularBaseHolderBound_of_dist hα hCa
      (mul_le_mul_of_nonneg_right (hle.trans (hKC j hj)) ha)
    simpa only [mul_assoc] using
      labelBound j (u := label) hα hα₁ (mul_nonneg hG ha) (hg₁.snd.sub hg₀.snd) hj hLabel
  · intro j _ hj
    have hle : Kcenter j * G ≤ K j :=
      le_add_of_nonneg_left (add_nonneg (mul_nonneg (hKheight j) hH) (mul_nonneg (hKlabel j) hG))
    apply annularBaseHolderBound_of_dist hα hCa
      (mul_le_mul_of_nonneg_right (hle.trans (hKC j hj)) ha)
    simpa only [mul_assoc] using
      centerBound j (u := center) hα hα₁ (mul_nonneg hG ha) (hg₁.fst.sub hg₀.fst) hj hCenter

end

end Schauder.Analyticity
