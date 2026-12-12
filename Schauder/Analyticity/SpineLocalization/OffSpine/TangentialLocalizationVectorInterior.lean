import Schauder.Estimates.Exceptional.ExceptionalInteriorScalar
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Finite-dimensional real target transport for the interior estimate
-/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped BigOperators ContDiff Laplacian NNReal

private theorem holderBoundOn_of_orthonormalCoordinates
    {X E ι : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (basis : OrthonormalBasis ι ℝ E) {s : Set X} {α K : ℝ≥0}
    {f : X → E} (h : ∀ i, HolderBoundOn α s (fun x => basis.repr (f x) i) K) :
    HolderBoundOn α s f ((Fintype.card ι : ℝ≥0) * K) := by
  have hNorm (v : E) (B : ℝ) (hv : ∀ i, ‖basis.repr v i‖ ≤ B) :
      ‖v‖ ≤ (Fintype.card ι : ℝ) * B := by
    calc
      ‖v‖ = ‖∑ i, basis.repr v i • basis i‖ := congrArg norm (basis.sum_repr v).symm
      _ ≤ ∑ i, ‖basis.repr v i • basis i‖ := norm_sum_le _ _
      _ ≤ ∑ _ : ι, B := Finset.sum_le_sum fun i _ => by
        rw [norm_smul, basis.orthonormal.norm_eq_one i, mul_one]
        exact hv i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact hNorm (f x) K fun i => (h i).norm_le x hx
  · rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
    refine hNorm (f x - f y) _ fun i => ?_
    rw [map_sub, PiLp.sub_apply, ← dist_eq_norm]
    exact (h i).holder.dist_le hx hy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The real scalar interior estimate applies to a finite-dimensional
Hilbert target by orthonormal coordinates. The only loss in this transfer
is the target dimension. -/
theorem exists_exceptional_real_vector_interior_estimate {ι : Type*} [Fintype ι]
    (φ : ContDiffBump (0 : V)) {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (B H : ℝ≥0) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (z : V) {u g : V → E} {b v : V → ℝ} {M G : ℝ≥0},
      HolderBoundOn α (ball z R) b B → HolderBoundOn α (ball z R) v H →
      ContDiffOn ℝ 2 u (ball z R) →
      (∀ x ∈ ball z R, ‖u x‖ ≤ M) → HolderBoundOn α (ball z R) g G →
      (∀ x ∈ ball z R,
        Δ u x + b x • fderiv ℝ u x (e i₀) + v x • u x = g x) →
      let K : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) * (C * (M + G))
      HolderBoundOn α (ball z r) u K ∧
        (∀ i, HolderBoundOn α (ball z r) (fun x => fderiv ℝ u x (e i)) K) ∧
        (∀ i j, HolderBoundOn α (ball z r)
          (fun x => fderiv ℝ (fun y => fderiv ℝ u y (e j)) x (e i)) K) := by
  obtain ⟨C, hC⟩ := exists_exceptional_scalar_interior_estimate
    φ hα₀ hα₁ e i₀ B H hr hrR
  refine ⟨C, ?_⟩
  intro E _ _ _ z u g b v M G hb hv hu hM hG heq K
  let d := Module.finrank ℝ E
  let basis : OrthonormalBasis (Fin d) ℝ E := stdOrthonormalBasis ℝ E
  let L (a : Fin d) : E →L[ℝ] ℝ :=
    (EuclideanSpace.proj a).comp basis.repr.toLinearIsometry.toContinuousLinearMap
  have hL (a : Fin d) (x : E) : ‖L a x‖ ≤ ‖x‖ := by
    change ‖basis.repr x a‖ ≤ ‖x‖
    exact (PiLp.norm_apply_le (basis.repr x) a).trans_eq (basis.repr.norm_map x)
  have hLNorm (a : Fin d) : ‖L a‖₊ ≤ (1 : ℝ≥0) := by
    exact_mod_cast (ContinuousLinearMap.opNorm_le_bound (L a) zero_le_one fun x => by
      simpa only [one_mul] using hL a x)
  have hAt (x : V) (hx : x ∈ ball z R) : ContDiffAt ℝ 2 u x :=
    hu.contDiffAt (isOpen_ball.mem_nhds hx)
  have hFirst (a : Fin d) (x : V) (hx : DifferentiableAt ℝ u x) (w : V) :
      fderiv ℝ (L a ∘ u) x w = L a (fderiv ℝ u x w) := by
    rw [(L a).fderiv_comp_left hx, ContinuousLinearMap.comp_apply]
  have hSecond (a : Fin d) (x : V) (hx : ContDiffAt ℝ 2 u x) (s t : V) :
      fderiv ℝ (fun y => fderiv ℝ (L a ∘ u) y t) x s =
        L a (fderiv ℝ (fun y => fderiv ℝ u y t) x s) := by
    have hNear : (fun y => fderiv ℝ (L a ∘ u) y t) =ᶠ[nhds x]
        L a ∘ fun y => fderiv ℝ u y t :=
      (hx.eventually (by norm_num)).mono fun y hy =>
        hFirst a y (hy.differentiableAt (by norm_num)) t
    have hInner : DifferentiableAt ℝ (fun y => fderiv ℝ u y t) x :=
      ((hx.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    rw [hNear.fderiv_eq, (L a).fderiv_comp_left hInner, ContinuousLinearMap.comp_apply]
  have hCoord (a : Fin d) :
      HolderBoundOn α (ball z r) (L a ∘ u) (C * (M + G)) ∧
      (∀ i, HolderBoundOn α (ball z r) (fun x => fderiv ℝ (L a ∘ u) x (e i))
        (C * (M + G))) ∧
      (∀ i j, HolderBoundOn α (ball z r)
        (fun x => fderiv ℝ (fun y => fderiv ℝ (L a ∘ u) y (e j)) x (e i))
        (C * (M + G))) := by
    have hu' : ContDiffOn ℝ 2 (L a ∘ u) (ball z R) := (L a).contDiff.comp_contDiffOn hu
    have hM' (x : V) (hx : x ∈ ball z R) : ‖(L a ∘ u) x‖ ≤ (M : ℝ) :=
      (hL a (u x)).trans (hM x hx)
    have hG' : HolderBoundOn α (ball z R) (L a ∘ g) G :=
      (hG.clm (L a)).mono ((mul_le_mul_of_nonneg_right (hLNorm a) zero_le).trans_eq (one_mul G))
    have hEq' (x : V) (hx : x ∈ ball z R) :
        Δ (L a ∘ u) x + b x * fderiv ℝ (L a ∘ u) x (e i₀) +
          v x * (L a ∘ u) x = (L a ∘ g) x := by
      rw [(hAt x hx).laplacian_CLM_comp_left,
        hFirst a x ((hAt x hx).differentiableAt (by norm_num))]
      simpa only [Function.comp_apply, map_add, map_smul, smul_eq_mul] using
        congrArg (L a) (heq x hx)
    exact hC z hb hv hu' hM' hG' hEq'
  have hsub : ball z r ⊆ ball z R := ball_subset_ball hrR.le
  rw [show K = (Fintype.card (Fin d) : ℝ≥0) * (C * (M + G)) by
    simp only [K, d, Fintype.card_fin]]
  refine ⟨holderBoundOn_of_orthonormalCoordinates basis ?_, ?_, ?_⟩
  · intro a
    exact (hCoord a).1
  · intro i
    apply holderBoundOn_of_orthonormalCoordinates basis
    intro a
    exact ((hCoord a).2.1 i).congr fun x hx =>
      hFirst a x ((hAt x (hsub hx)).differentiableAt (by norm_num)) (e i)
  · intro i j
    apply holderBoundOn_of_orthonormalCoordinates basis
    intro a
    exact ((hCoord a).2.2 i j).congr fun x hx =>
      hSecond a x (hAt x (hsub hx)) (e i) (e j)

end Schauder.Analyticity
