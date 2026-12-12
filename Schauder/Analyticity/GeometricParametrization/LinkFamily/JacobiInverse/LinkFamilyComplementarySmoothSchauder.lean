import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryChartSchauder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureChartRestriction
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderHeightInterpolation
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-! # Global Hölder estimate for smooth shifted Jacobi solutions -/

namespace Schauder.Analyticity

open Metric Set TauCeti
open scoped NNReal ContDiff

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 1300000 in
/-- The Hölder height of a smooth shifted Jacobi solution is bounded by the
Hölder norm of its forcing and the angular `L²` norm of the solution.
The constant is uniform in both smooth sections. -/
theorem AnnularChartCover.exists_norm_smoothLinkHolderHeight_le_of_shiftedJacobi
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ (U F : SmoothNormalSection A) (f : linkNormalHolderCurvatureSpace C α),
      (∀ j (q : C.curvatureChartCore j), (F.val (A.param (C.index j) q)).val = f.val j q) →
      (∀ i (p : (A.param i).source),
        linkJacobiAt A U i p + shift • (U.val (A.param i p.val)).val =
          (F.val (A.param i p.val)).val) →
      ‖smoothLinkHolderHeight C hα₁.le U‖ ≤ B * (‖f‖ + ‖smoothLinkSobolev A hsphere 0 U‖) := by
  have hpadded (j : Fin C.count) : ∃ R : ℝ, 2 * C.radius j < R ∧
      closedBall (C.center j) R ⊆ (A.param (C.index j)).source := by
    have hclosed : IsCompact (closedBall (C.center j) (2 * C.radius j)) :=
      isCompact_closedBall _ _
    obtain ⟨δ, hδ, hsub⟩ :=
      hclosed.exists_cthickening_subset_open (A.param (C.index j)).open_source (C.good j).2
    have hr : 0 ≤ 2 * C.radius j := mul_nonneg (by norm_num) (C.good j).1.le
    rw [cthickening_closedBall hδ.le hr] at hsub
    exact ⟨δ + 2 * C.radius j, lt_add_of_pos_left _ hδ, hsub⟩
  choose R hR hsource using hpadded
  let K (j : Fin C.count) := closedBall (C.center j) (R j)
  have hK (j : Fin C.count) : IsCompact (K j) := isCompact_closedBall _ _
  have hInside (j : Fin C.count) : closedBall (C.center j) (2 * C.radius j) ⊆ K j :=
    closedBall_subset_closedBall (hR j).le
  choose S hS using fun j => exists_holderOnWith_hessian_of_smooth_shiftedJacobi_chart
    A hsphere (C.index j) shift (C.center j) (hR j) (hsource j) hα hα₁
  choose T hT using fun j => exists_holderOnWith_holderCurvatureEvalL_on_compact_chart
    (α := α) C (C.index j) (hK j) (hsource j)
  let D : ℝ := ∑ j : Fin C.count, (3 + (S j : ℝ))
  let E : ℝ := ∑ j : Fin C.count, (S j : ℝ) * (T j : ℝ)
  have hD₀ : 0 ≤ D := Finset.sum_nonneg fun j _ => by positivity
  have hE₀ : 0 ≤ E := Finset.sum_nonneg fun j _ => by positivity
  let t := 1 / (2 * (D + 1))
  have htdenom : 0 < 2 * (D + 1) := by positivity
  have ht : 0 < t := div_pos one_pos htdenom
  have hDt : D * t ≤ 1 / 2 := by
    dsimp only [t]
    rw [mul_one_div]
    apply (div_le_iff₀ htdenom).mpr
    linarith
  obtain ⟨L, hL₀, hinterp⟩ := C.exists_c2_jet_interpolation_on_compact_charts
    hsphere hα hα₁.le K hK hsource ht
  refine ⟨2 * (1 + E + D * L), by positivity, ?_⟩
  intro U F f hf hEquation
  let V := smoothLinkHolderHeight C hα₁.le U
  let U₀ := smoothLinkSobolev A hsphere 0 U
  let Q : ℝ≥0 := (t * ‖V‖ + L * ‖U₀‖).toNNReal
  have hQ : (Q : ℝ) = t * ‖V‖ + L * ‖U₀‖ := Real.coe_toNNReal _ (by positivity)
  have hjet (j : Fin C.count) (m : Fin 3) (p : Vec l) (hp : p ∈ K j) :
      ‖iteratedFDeriv ℝ (m : ℕ) (fun x => (U.val (A.param (C.index j) x)).val) p‖ ≤ Q := by
    rw [hQ]
    exact hinterp U j m p hp
  have hEval (θ : Γ) : holderCurvatureEvalL C α θ f = (F.val θ).val := by
    obtain ⟨j, q, hq, rfl⟩ := C.covers θ
    let p : C.curvatureChartCore j := ⟨q, ball_subset_closedBall hq⟩
    exact (holderCurvatureEvalL_chart C f j p).trans (hf j p).symm
  have hcover : ‖V‖ ≤ E * ‖f‖ + D * (Q : ℝ) := by
    change ‖V.val‖ ≤ _
    apply (pi_norm_le_iff_of_nonneg (by positivity)).2
    intro j
    let u (x : Vec l) := (U.val (A.param (C.index j) x)).val
    let w (x : Vec l) := (F.val (A.param (C.index j) x)).val
    let Vj := V.val j
    have hV : ∀ x : C.heightChartOpens j, u x = Vj x := fun x =>
      (smoothLinkHolderHeight_apply C hα₁.le U j x).symm
    have hdatum : HolderOnWith (T j * ‖f‖₊) α w (K j) := by
      apply (hT j f).congr
      exact fun x _ => hEval (A.param (C.index j) x)
    have h0 (p : Vec l) (hp : p ∈ K j) : ‖u p‖ ≤ Q := by
      have h := hjet j 0 p hp
      change ‖iteratedFDeriv ℝ 0 u p‖ ≤ (Q : ℝ) at h
      simpa only [norm_iteratedFDeriv_zero] using h
    have h1 (p : Vec l) (hp : p ∈ K j) : ‖fderiv ℝ u p‖ ≤ Q := by
      have h := hjet j 1 p hp
      change ‖iteratedFDeriv ℝ 1 u p‖ ≤ (Q : ℝ) at h
      simpa only [norm_iteratedFDeriv_one] using h
    have hhessian : HolderOnWith (S j * (T j * ‖f‖₊ + Q)) α (iteratedFDeriv ℝ 2 u)
        (closedBall (C.center j) (2 * C.radius j)) :=
      hS j U F hEquation h0 h1 (fun p hp => hjet j 2 p hp) hdatum
    have hfields (m : Fin 3) (p : C.heightChartOpens j) : ‖Vj.iteratedFDeriv m p‖ ≤ Q := by
      rw [← Vj.iteratedFDeriv_eq hV m p]
      exact hjet j m p (hInside j (ball_subset_closedBall p.property))
    have hHolder : HolderWith (S j * (T j * ‖f‖₊ + Q)) α
        (Vj.iteratedFDeriv (Fin.last 2)) := by
      have h := (hhessian.mono (ball_subset_closedBall : (C.heightChartOpens j : Set (Vec l)) ⊆
        closedBall (C.center j) (2 * C.radius j))).holderWith
      have he : (fun p : C.heightChartOpens j => iteratedFDeriv ℝ 2 u p) =
          (Vj.iteratedFDeriv (Fin.last 2) : C.heightChartOpens j → Vec l [×2]→L[ℝ] Vec d) :=
        funext fun p => Vj.iteratedFDeriv_eq hV (Fin.last 2) p
      rw [← he]
      exact h
    have hvnorm : ‖Vj‖ ≤ 3 * (Q : ℝ) + (↑(S j * (T j * ‖f‖₊ + Q)) : ℝ) := by
      have hsum : (∑ _ : Fin 3, (Q : ℝ)) = 3 * (Q : ℝ) := by
        norm_num [Finset.sum_const, nsmul_eq_mul]
      simpa only [hsum] using
        CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith (f := Vj)
          (M := fun _ => (Q : ℝ)) (fun _ => Q.coe_nonneg) hfields hHolder
    have hjE : (S j : ℝ) * (T j : ℝ) ≤ E :=
      Finset.single_le_sum (f := fun k => (S k : ℝ) * (T k : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    have hjD : 3 + (S j : ℝ) ≤ D :=
      Finset.single_le_sum (f := fun k => 3 + (S k : ℝ))
        (fun _ _ => by positivity) (Finset.mem_univ j)
    calc
      ‖Vj‖ ≤ 3 * (Q : ℝ) + (↑(S j * (T j * ‖f‖₊ + Q)) : ℝ) := hvnorm
      _ = ((S j : ℝ) * (T j : ℝ)) * ‖f‖ + (3 + (S j : ℝ)) * (Q : ℝ) := by
        simp only [NNReal.coe_mul, NNReal.coe_add, coe_nnNorm]
        ring
      _ ≤ E * ‖f‖ + D * (Q : ℝ) := add_le_add
        (mul_le_mul_of_nonneg_right hjE (norm_nonneg f))
        (mul_le_mul_of_nonneg_right hjD Q.coe_nonneg)
  rw [hQ] at hcover
  have hsmall := mul_le_mul_of_nonneg_right hDt (norm_nonneg V)
  have hVbound : ‖V‖ ≤ 2 * (E * ‖f‖ + (D * L) * ‖U₀‖) := by
    linarith only [hcover, hsmall]
  have hupE : E ≤ 1 + E + D * L := by linarith only [mul_nonneg hD₀ hL₀]
  have hupDL : D * L ≤ 1 + E + D * L := by linarith only [hE₀]
  calc
    ‖V‖ ≤ 2 * (E * ‖f‖ + (D * L) * ‖U₀‖) := hVbound
    _ ≤ 2 * ((1 + E + D * L) * ‖f‖ + (1 + E + D * L) * ‖U₀‖) :=
      mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right hupE (norm_nonneg f))
        (mul_le_mul_of_nonneg_right hupDL (norm_nonneg U₀))) (by norm_num)
    _ = (2 * (1 + E + D * L)) * (‖f‖ + ‖U₀‖) := by ring

end Schauder.Analyticity
