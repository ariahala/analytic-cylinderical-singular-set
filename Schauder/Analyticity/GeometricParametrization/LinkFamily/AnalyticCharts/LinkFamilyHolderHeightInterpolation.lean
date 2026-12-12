import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyCoreHeightJetBounds
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyLocalHolderInterpolation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothChartL2
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothHolderHeight

/-! # Small-constant interpolation of smooth link heights -/

namespace Schauder.Analyticity

open Metric MeasureTheory Set TauCeti
open scoped NNReal ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem scale_jet_interpolation_bound (L t η R a b : ℝ) (hscale : L * (t * 2) = η) :
    L * ((t * 2) * a + R * b) = η * a + (L * R) * b := by
  calc
    _ = (L * (t * 2)) * a + (L * R) * b := by ring
    _ = _ := by rw [hscale]

set_option maxHeartbeats 1200000 in
/-- The order-zero, order-one and order-two supremum norms on any fixed
finite family of compact subcharts are bounded by an arbitrarily small
multiple of the global Hölder height norm, plus a bounded multiple of the
angular `L²` norm. Both constants are independent of the height. -/
theorem AnnularChartCover.exists_c2_jet_interpolation_on_compact_charts
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hα : 0 < α) (hα₁ : α ≤ 1) (K : Fin C.count → Set (Vec l))
    (hK : ∀ j, IsCompact (K j)) (hKsource : ∀ j, K j ⊆ (A.param (C.index j)).source)
    {η : ℝ} (hη : 0 < η) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (U : SmoothNormalSection A) (j : Fin C.count) (m : Fin 3),
      ∀ p ∈ K j,
        ‖iteratedFDeriv ℝ (m : ℕ) (fun x => (U.val (A.param (C.index j) x)).val) p‖ ≤
          η * ‖smoothLinkHolderHeight C hα₁ U‖ + B * ‖smoothLinkSobolev A hsphere 0 U‖ := by
  obtain ⟨L, hL, htransfer⟩ := C.exists_c2_jet_bound_of_core_jet_bound K hK hKsource
  let t := η / (L * 2)
  have ht : 0 < t := div_pos hη (by positivity)
  have hscale : L * (t * 2) = η := by
    dsimp only [t]
    field_simp [hL.ne'] <;> ring
  let Ω (j : Fin C.count) := ball (C.center j) (2 * C.radius j)
  have hΩ (j : Fin C.count) : IsOpen (Ω j) := isOpen_ball
  have hcomp (j : Fin C.count) : IsCompact (closure (Ω j)) :=
    (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsrc (j : Fin C.count) : closure (Ω j) ⊆ (A.param (C.index j)).source :=
    closure_ball_subset_closedBall.trans (C.good j).2
  choose Q hQ htrace using fun j => exists_norm_toLp_linkChartValue_le A hsphere (C.index j)
    (hΩ j) (hcomp j) (hsrc j)
  have hr (j : Fin C.count) : C.radius j < 2 * C.radius j := by
    linarith only [(C.good j).1]
  choose B hB hinterp using fun j => exists_norm_c2_jet_le_of_memLp_ball
    (d := d) (C.center j) (hr j) hα ht
  let R : ℝ := ∑ j : Fin C.count, B j * Q j
  have hprod (j : Fin C.count) : 0 ≤ B j * Q j := mul_nonneg (hB j).le (hQ j)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hprod j
  refine ⟨L * R, mul_nonneg hL.le hR, ?_⟩
  intro U j m p hp
  let X := smoothLinkHolderHeight C hα₁ U
  let Y := smoothLinkSobolev A hsphere 0 U
  let M := (t * 2) * ‖X‖ + R * ‖Y‖
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hcore (k : Fin C.count) (i : Fin 3) (q : Vec l)
      (hq : q ∈ closedBall (C.center k) (C.radius k)) :
      ‖iteratedFDeriv ℝ (i : ℕ) (fun x => (U.val (A.param (C.index k) x)).val) q‖ ≤ M := by
    let u (x : Vec l) := (U.val (A.param (C.index k) x)).val
    let V := X.val k
    have hV : ∀ x : C.heightChartOpens k, u x = V x := fun x =>
      (smoothLinkHolderHeight_apply C hα₁ U k x).symm
    have hU : ContDiffOn ℝ 2 u (Ω k) := V.contDiffOn hV
    let D : ℝ≥0 := ‖V.iteratedFDeriv 1‖₊
    let H : ℝ≥0 := nnHolderNorm α (V.iteratedFDeriv (Fin.last 2))
    have hD (x : Vec l) (hx : x ∈ Ω k) : ‖fderiv ℝ u x‖ ≤ D := by
      let z : C.heightChartOpens k := ⟨x, hx⟩
      have h := (V.iteratedFDeriv 1).norm_coe_le_norm z
      rw [← V.iteratedFDeriv_eq hV 1 z] at h
      change ‖iteratedFDeriv ℝ 1 u x‖ ≤ (D : ℝ) at h
      simpa only [norm_iteratedFDeriv_one] using h
    have hH : HolderOnWith H α (iteratedFDeriv ℝ 2 u) (Ω k) := V.holderOnWith_iteratedFDeriv hV
    have hVX : ‖V‖ ≤ ‖X‖ := norm_le_pi_norm X.val k
    have hDH : (D : ℝ) + (H : ℝ) ≤ 2 * ‖X‖ := by
      have hd : (D : ℝ) ≤ ‖X‖ := (V.norm_iteratedFDeriv_le 1).trans hVX
      have hh : (H : ℝ) ≤ ‖X‖ := V.nnHolderNorm_iteratedFDeriv_le.trans hVX
      linarith only [hd, hh]
    obtain ⟨hLp, hLpN⟩ := htrace k U
    obtain ⟨h0, h1, h2⟩ := hinterp k u hU hLp D H hD hH q hq
    have hBQ : B k * Q k ≤ R := Finset.single_le_sum (fun k _ => hprod k) (Finset.mem_univ k)
    have hupper : t * ((D : ℝ) + (H : ℝ)) + B k * ‖hLp.toLp u‖ ≤ M := by
      calc
        _ ≤ t * (2 * ‖X‖) + (B k * Q k) * ‖Y‖ := by
          rw [mul_assoc (B k)]
          exact add_le_add (mul_le_mul_of_nonneg_left hDH ht.le)
            (mul_le_mul_of_nonneg_left hLpN (hB k).le)
        _ ≤ M := by
          dsimp only [M]
          rw [mul_assoc t]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hBQ (norm_nonneg Y))
    fin_cases i
    · simpa only [norm_iteratedFDeriv_zero] using h0.trans hupper
    · simpa only [norm_iteratedFDeriv_one] using h1.trans hupper
    · exact h2.trans hupper
  have h := htransfer U.val (fun i => U.property i 2) M hM hcore j m p hp
  calc
    _ ≤ L * M := h
    _ = η * ‖X‖ + (L * R) * ‖Y‖ := scale_jet_interpolation_bound L t η R ‖X‖ ‖Y‖ hscale

end Schauder.Analyticity
