import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineFinite
import Schauder.Analyticity.SpineLocalization.OffSpine.TangentialLocalizationOffSpineLowModes
import Schauder.Analysis.Holder.CoordinateArrayBounds
import Schauder.LinkWeightedDerivatives

/-!
# Off-spine bounds for the original low-mode jets
-/

namespace Schauder.Analyticity

open Metric Set
open scoped BigOperators ContDiff Laplacian NNReal RealInnerProductSpace

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private def spineBasisIndex (n : ℕ) : Fin (n + 1) → Unit ⊕ Fin n :=
  Fin.cases (.inl ()) Sum.inr

private theorem spineBaseChart_basis_coordDir (i : Fin (n + 1)) :
    spineBaseChart n (spineBaseBasis n (spineBasisIndex n i)) = coordDir n i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact spineBaseChart_basis_radial n
  · exact spineBaseChart_basis_tangent j

private theorem offSpine_radius_pos {p y : SpineBase n} {ρ : ℝ}
    (h₀ : 0 < superlinearRadius (spineBaseRadial n) p)
    (hρp : ρ ≤ superlinearRadius (spineBaseRadial n) p)
    (hy : y ∈ ball p (ρ * (1 / 8))) : 0 < superlinearRadius (spineBaseRadial n) y := by
  let v := spineBaseRadial n
  have hD : |superlinearRadius v y - superlinearRadius v p| ≤ dist y p := by
    rw [superlinearRadius, superlinearRadius, ← inner_sub_right, dist_eq_norm]
    simpa only [v, norm_spineBaseRadial, one_mul] using abs_real_inner_le_norm v (y - p)
  linarith only [(abs_le.mp hD).1, mem_ball.mp hy, hρp, h₀]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private theorem holderBoundOn_piLp_coordinates {X F : Type*} [PseudoMetricSpace X]
    [NormedAddCommGroup F] {m : ℕ} {s : Set X} {α K : ℝ≥0}
    {u : X → PiLp 2 (fun _ : Fin m => F)}
    (h : ∀ i, HolderBoundOn α s (fun x => u x i) K) :
    HolderBoundOn α s u ((m : ℝ≥0) * K) := by
  have hN (w : PiLp 2 (fun _ : Fin m => F)) (a : ℝ) (hw : ∀ i, ‖w i‖ ≤ a) : ‖w‖ ≤ m * a := by
    calc
      _ ≤ ∑ i, ‖w i‖ := norm_piLp_two_le_sum w
      _ ≤ ∑ _ : Fin m, a := Finset.sum_le_sum fun i _ => hw i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  refine ⟨fun x hx => ?_, HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  · rw [NNReal.coe_mul, NNReal.coe_natCast]
    exact hN (u x) K fun i => (h i).norm_le x hx
  · rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_natCast, mul_assoc]
    refine hN (u x - u y) _ fun i => ?_
    rw [PiLp.sub_apply, ← dist_eq_norm]
    exact (h i).holder.dist_le hx hy

omit [FiniteDimensional ℝ E] in
private theorem offSpine_chart_first {z : Point n → E} {x : SpineBase n}
    (hz : DifferentiableAt ℝ z (spineBaseChart n x)) (i : Fin (n + 1)) :
    fderiv ℝ (z ∘ spineBaseChart n) x (spineBaseBasis n (spineBasisIndex n i)) =
      dirDeriv (coordDir n i) z (spineBaseChart n x) := by
  let A := (spineBaseChart n).toContinuousLinearMap
  have h : fderiv ℝ (z ∘ A) x = (fderiv ℝ z (A x)).comp A :=
    (hz.hasFDerivAt.comp x A.hasFDerivAt).fderiv
  change fderiv ℝ (z ∘ A) x _ = _
  rw [h, ContinuousLinearMap.comp_apply]
  change dirDeriv (spineBaseChart n (spineBaseBasis n (spineBasisIndex n i))) z (A x) = _
  rw [spineBaseChart_basis_coordDir]
  rfl

omit [FiniteDimensional ℝ E] in
private theorem offSpine_chart_second {z : Point n → E} {x : SpineBase n}
    (hz : ContDiffAt ℝ 2 z (spineBaseChart n x)) (i j : Fin (n + 1)) :
    fderiv ℝ
      (fun y => fderiv ℝ (z ∘ spineBaseChart n) y (spineBaseBasis n (spineBasisIndex n j))) x
      (spineBaseBasis n (spineBasisIndex n i)) =
        dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) (spineBaseChart n x) := by
  let A := (spineBaseChart n).toContinuousLinearMap
  let q := z ∘ A
  let v := spineBaseBasis n (spineBasisIndex n i)
  let w := spineBaseBasis n (spineBasisIndex n j)
  have hq : ContDiffAt ℝ 2 q x := hz.comp x A.contDiff.contDiffAt
  have hqD := (hq.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let L := ContinuousLinearMap.apply ℝ E w
  have hEval : fderiv ℝ (fun y => fderiv ℝ q y w) x v =
      fderiv ℝ (fderiv ℝ q) x v w := by
    have h := L.hasFDerivAt.comp x hqD.hasFDerivAt
    exact congrArg (fun M : SpineBase n →L[ℝ] E => M v) h.fderiv
  have h := hEval.trans
    ((fderiv_fderiv_comp_clm_apply_of_contDiffAt A z x v w hz).trans
      (dirDeriv_dirDeriv_eq_secondFDeriv hz (A v) (A w)).symm)
  simpa only [q, v, w, A, ContinuousLinearEquiv.coe_coe, spineBaseChart_basis_coordDir] using h

/-- The off-spine degree-one estimate in the original weighted cylindrical
jets, measured on the normalized inner Hilbert ball. The source norm is
already measured on the enlarged Hilbert ball and the anchor is the
supremum of the unweighted solution on the physical ball. -/
theorem exists_degreeOne_offSpine_cylinder_jet_estimate
    (n k : ℕ) (φ : ContDiffBump (0 : SpineBase n)) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (p : SpineBase n) {ρ : ℝ}, 0 < ρ →
        ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {z f : Point n → E} {M G : ℝ≥0},
        let A := spineBaseChart n
        let T := fun x : SpineBase n => p + ρ • x
        let U := A '' ball p (ρ * (1 / 8))
        let S := ball (0 : SpineBase n) (1 / 8)
        let W := ball (0 : SpineBase n) (1 / 16)
        let ratio : ℝ≥0 := (ρ / superlinearRadius (spineBaseRadial n) p).toNNReal
        ContDiffOn ℝ 2 z U →
        (∀ y ∈ U, ‖z y‖ ≤ M) →
        HolderBoundOn α S (fun x => f (A (T x))) G →
        (∀ y ∈ U, degreeOneOp k z y = (y.1 ^ 2)⁻¹ • f y) →
        let K : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) * (C * (G + (ratio ^ 2)⁻¹ * M))
        HolderBoundOn α W (fun x => z (A (T x))) K ∧
          HolderBoundOn α W (fun x => rCylGradient z (A (T x))) K ∧
          HolderBoundOn α W (fun x => rSqCylHessian z (A (T x))) K := by
  let e := spineBaseBasis n
  let i₀ : Unit ⊕ Fin n := .inl ()
  let d : ℝ≥0 := (n + 1 : ℕ)
  have hd : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  obtain ⟨C, hC⟩ := exists_offSpine_finiteBlock_weighted_interior_estimate φ k 0 hα₀ hα₁ e i₀
  refine ⟨d ^ 2 * C, ?_⟩
  intro E _ _ _ p ρ hρ hρp z f M G A T U S W ratio hz hM hf heq K
  let v := spineBaseRadial n
  let q := z ∘ A
  let B := ball p (ρ * (1 / 8))
  have h₀ : 0 < superlinearRadius v p := hρ.trans_le hρp
  have hAmap : MapsTo A B U := fun _ hx => mem_image_of_mem A hx
  have hTmap : MapsTo T W B :=
    (mapsTo_exceptional_rescale_ball p hρ (1 / 8)).mono_left (ball_subset_ball (by norm_num))
  have hq : ContDiffOn ℝ 2 q B := hz.comp A.toContinuousLinearMap.contDiff.contDiffOn hAmap
  have hAt (x : SpineBase n) (hx : x ∈ B) :
      ContDiffAt ℝ 2 z (A x) :=
    hz.contDiffAt ((A.toHomeomorph.isOpen_image.mpr isOpen_ball).mem_nhds (hAmap hx))
  have hEq (x : SpineBase n) (hx : x ∈ B) :
      superlinearRadius v x ^ 2 • Δ q x +
          fderiv ℝ q x ((((k : ℝ) + 1) * superlinearRadius v x) • v) +
          (0 : ℝ) • q x = f (A x) := by
    have h := normalizedSuperlinearBase_spineBaseChart k z x (hAt x hx)
    have hne : (A x).1 ≠ 0 := by
      exact (show 0 < (A x).1 by
        simpa only [A, superlinearRadius_spineBase] using offSpine_radius_pos h₀ hρp hx).ne'
    have hnorm : normalizedSuperlinearBase k z (A x) = f (A x) := by
      rw [normalizedSuperlinearBase_eq_degreeOneOp_smul k z hne, heq _ (hAmap hx),
        smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hne), one_smul]
    simpa only [q, v, zero_smul, add_zero] using h.trans hnorm
  obtain ⟨hQ, hD, hDD⟩ := hC (c := 0) (by simp) p hρ hρp hq
    (fun x hx => hM _ (hAmap hx)) hf hEq
  let J := (Module.finrank ℝ E : ℝ≥0) * (C * (G + (ratio ^ 2)⁻¹ * M))
  have h1 : 1 ≤ d ^ 2 := by simpa only [one_pow] using pow_le_pow_left' hd 2
  have h2 : d ≤ d ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right zero_le hd
  have hK : d ^ 2 * J = K := by dsimp only [J, K]; ring
  have hG1 : ∀ i, HolderBoundOn α W (fun x => rCylGradient z (A (T x)) i) J := by
    intro i
    refine (hD (spineBasisIndex n i)).congr fun x hx => ?_
    have hqAt := hAt (T x) (hTmap hx)
    have hf := offSpine_chart_first (i := i) (hqAt.differentiableAt (by norm_num))
    change superlinearRadius v (T x) • fderiv ℝ q (T x) (e (spineBasisIndex n i)) =
      (A (T x)).1 • dirDeriv (coordDir n i) z (A (T x))
    rw [superlinearRadius_spineBase, hf]
  have hH1 : ∀ i j, HolderBoundOn α W (fun x => rSqCylHessian z (A (T x)) i j) J := by
    intro i j
    refine (hDD (spineBasisIndex n i) (spineBasisIndex n j)).congr fun x hx => ?_
    have hf := offSpine_chart_second (i := i) (j := j) (hAt (T x) (hTmap hx))
    change superlinearRadius v (T x) ^ 2 •
      fderiv ℝ (fun y => fderiv ℝ q y (e (spineBasisIndex n j))) (T x) (e (spineBasisIndex n i)) =
      (A (T x)).1 • ((A (T x)).1 •
        dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) (A (T x)))
    rw [superlinearRadius_spineBase, hf, smul_smul, pow_two]
  have hG : HolderBoundOn α W (fun x => rCylGradient z (A (T x))) (d * J) :=
    holderBoundOn_piLp_coordinates hG1
  have hH : HolderBoundOn α W (fun x => rSqCylHessian z (A (T x))) (d * (d * J)) :=
    holderBoundOn_piLp_coordinates fun i => holderBoundOn_piLp_coordinates (hH1 i)
  refine ⟨hQ.mono ?_, hG.mono ?_, hH.mono ?_⟩
  · rw [← hK]
    exact le_mul_of_one_le_left zero_le h1
  · rw [← hK]
    exact mul_le_mul_of_nonneg_right h2 zero_le
  · rw [← hK, pow_two, mul_assoc]

private theorem offSpine_relative_inv_holderBoundOn {α : ℝ≥0} (hα : α ≤ 1)
    {ratio : ℝ} (hRatio : 0 ≤ ratio) (hRatio₁ : ratio ≤ 1) :
    HolderBoundOn α (ball (0 : SpineBase n) (1 / 8))
      (fun x => (1 + superlinearRadius (spineBaseRadial n) (ratio • x))⁻¹) 2 := by
  let S := ball (0 : SpineBase n) (1 / 8)
  let v := spineBaseRadial n
  obtain ⟨_, _, _, hb⟩ := superlinear_spine_coefficient_bounds (norm_spineBaseRadial n) 0 hα
  have hB : HolderBoundOn α S (fun x => (1 + superlinearRadius v x)⁻¹) 2 := by
    simpa only [S, v, Nat.cast_zero, zero_add, one_div, mul_one] using hb
  have hMap : MapsTo (fun x : SpineBase n => ratio • x) S S := by
    intro x hx
    change ratio • x ∈ ball (0 : SpineBase n) (1 / 8)
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hRatio]
    exact (mul_le_of_le_one_left (norm_nonneg x) hRatio₁).trans_lt (mem_ball_zero_iff.mp hx)
  have hDist (x y : SpineBase n) : dist (ratio • x) (ratio • y) ≤ dist x y := by
    rw [dist_smul₀, Real.norm_of_nonneg hRatio]
    exact mul_le_of_le_one_left dist_nonneg hRatio₁
  refine ⟨fun x hx => hB.norm_le _ (hMap hx), HolderOnWith.of_dist_le fun x hx y hy => ?_⟩
  exact (hB.holder.dist_le (hMap hx) (hMap hy)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg (hDist x y) α.coe_nonneg)
      (by norm_num))

omit [FiniteDimensional ℝ E] in
private theorem holderBoundOn_remove_radialWeight {X : Type*} [MetricSpace X]
    {α J : ℝ≥0} {W : Set X} {r₀ : ℝ≥0} (hr₀ : 0 < r₀)
    {rel : X → ℝ} {a : X → E}
    (hrel : ∀ x ∈ W, 0 < rel x)
    (hInv : HolderBoundOn α W (fun x => (rel x)⁻¹) 2)
    (ha : HolderBoundOn α W (fun x => ((r₀ : ℝ) * rel x) • a x) J) :
    HolderBoundOn α W a (r₀⁻¹ * (4 * J)) := by
  have h := (hInv.smul ha).const_smul (↑(r₀⁻¹) : ℝ)
  have hNorm : ‖(↑(r₀⁻¹) : ℝ)‖₊ = r₀⁻¹ :=
    NNReal.eq (Real.norm_of_nonneg (NNReal.coe_nonneg _))
  rw [hNorm, show (2 : ℝ≥0) * 2 = 4 by norm_num] at h
  refine h.congr fun x hx => ?_
  have hCoef : (↑(r₀⁻¹) : ℝ) * ((rel x)⁻¹ * ((r₀ : ℝ) * rel x)) = 1 := by
    have hr : (r₀ : ℝ) ≠ 0 := by exact_mod_cast hr₀.ne'
    rw [NNReal.coe_inv]
    field_simp [hr, (hrel x hx).ne']
  change (↑(r₀⁻¹) : ℝ) • ((rel x)⁻¹ • (((r₀ : ℝ) * rel x) • a x)) = a x
  simp only [smul_smul, hCoef, one_smul]

/-- The off-spine translation bound in the original cylindrical gradient
and weighted Hessian. The source norm is measured on the enlarged Hilbert
ball. The physical supremum anchor costs one power of the center radius
and two inverse powers of the base dilation. -/
theorem exists_translation_offSpine_cylinder_jet_estimate
    (n k : ℕ) (hk : 2 ≤ k) (φ : ContDiffBump (0 : SpineBase n)) {α : ℝ≥0}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] (p : SpineBase n) {ρ : ℝ}, 0 < ρ →
        ρ ≤ superlinearRadius (spineBaseRadial n) p →
      ∀ {z f : Point n → E} {M G : ℝ≥0},
        let A := spineBaseChart n
        let T := fun x : SpineBase n => p + ρ • x
        let U := A '' ball p (ρ * (1 / 8))
        let S := ball (0 : SpineBase n) (1 / 8)
        let W := ball (0 : SpineBase n) (1 / 16)
        let loss : ℝ≥0 := (superlinearRadius (spineBaseRadial n) p / ρ ^ 2).toNNReal
        ContDiffOn ℝ 2 z U →
        (∀ y ∈ U, ‖z y‖ ≤ M) →
        HolderBoundOn α S (fun x => f (A (T x))) G →
        (∀ y ∈ U, translationOp k z y = y.1⁻¹ • f y) →
        let K : ℝ≥0 := (Module.finrank ℝ E : ℝ≥0) * (C * (G + loss * M))
        HolderBoundOn α W (fun x => cylGradient z (A (T x))) K ∧
          HolderBoundOn α W (fun x => weightedHessian z (A (T x))) K := by
  let e := spineBaseBasis n
  let i₀ : Unit ⊕ Fin n := .inl ()
  let d : ℝ≥0 := (n + 1 : ℕ)
  let k' := k - 2
  have hd : 1 ≤ d := by
    dsimp only [d]
    exact_mod_cast (show 1 ≤ n + 1 by omega)
  have hkp : (k' : ℝ) + 1 = (k : ℝ) - 1 := by
    dsimp only [k']
    rw [Nat.cast_sub hk]
    push_cast
    ring
  obtain ⟨C, hC⟩ := exists_offSpine_finiteBlock_weighted_interior_estimate φ k' 0 hα₀ hα₁ e i₀
  refine ⟨d ^ 2 * (64 * C), ?_⟩
  intro E _ _ _ p ρ hρ hρp z f M G A T U S W loss hz hM hf heq K
  let v := spineBaseRadial n
  let r := superlinearRadius v
  let r₀ := r p
  let r₀NN : ℝ≥0 := r₀.toNNReal
  let ratio : ℝ≥0 := (ρ / r₀).toNNReal
  let rel (x : SpineBase n) := 1 + r ((ratio : ℝ) • x)
  let q := z ∘ A
  let F (y : SpineBase n) := r y • f (A y)
  let B := ball p (ρ * (1 / 8))
  have hr₀ : 0 < r₀ := hρ.trans_le hρp
  have hr₀val : (r₀NN : ℝ) = r₀ := Real.coe_toNNReal _ hr₀.le
  have hr₀NN : 0 < r₀NN := by exact_mod_cast (show (0 : ℝ) < r₀NN from hr₀val.symm ▸ hr₀)
  have hRatio : (ratio : ℝ) = ρ / r₀ := Real.coe_toNNReal _ (div_nonneg hρ.le hr₀.le)
  have hRatio₁ : (ratio : ℝ) ≤ 1 := by rw [hRatio]; exact (div_le_one₀ hr₀).mpr hρp
  have hLossVal : (loss : ℝ) = r₀ / ρ ^ 2 := Real.coe_toNNReal _ (div_nonneg hr₀.le (sq_nonneg _))
  have hLoss : r₀NN⁻¹ * (ratio ^ 2)⁻¹ = loss := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_inv, NNReal.coe_pow, hRatio, hr₀val, hLossVal]
    field_simp [hr₀.ne', hρ.ne']
  have hWS : W ⊆ S := ball_subset_ball (by norm_num)
  have hAmap : MapsTo A B U := fun _ hx => mem_image_of_mem A hx
  have hTmap : MapsTo T W B :=
    (mapsTo_exceptional_rescale_ball p hρ (1 / 8)).mono_left hWS
  have hq : ContDiffOn ℝ 2 q B := hz.comp A.toContinuousLinearMap.contDiff.contDiffOn hAmap
  have hAt (x : SpineBase n) (hx : x ∈ B) :
      ContDiffAt ℝ 2 z (A x) :=
    hz.contDiffAt ((A.toHomeomorph.isOpen_image.mpr isOpen_ball).mem_nhds (hAmap hx))
  have hRadius (x : SpineBase n) : r (T x) = r₀ * rel x := by
    change superlinearRadius v (p + ρ • x) = _
    rw [superlinearRadius_rescale]
    change r₀ + ρ * superlinearRadius v x = r₀ * (1 + superlinearRadius v ((ratio : ℝ) • x))
    simp only [superlinearRadius, real_inner_smul_right, hRatio]
    field_simp [hr₀.ne']
  have hR : HolderBoundOn α S rel 8 :=
    superlinearOffSpineJetFactor_holderBoundOn (.angularDeriv v)
      (norm_spineBaseRadial n) hα₁.le ratio.coe_nonneg hRatio₁
  have hF : HolderBoundOn α S (fun x => F (T x)) (16 * (r₀NN * G)) := by
    have h := (hR.smul hf).const_smul r₀
    have hN : ‖r₀‖₊ = r₀NN := NNReal.eq
      (by rw [coe_nnNorm, Real.norm_of_nonneg hr₀.le, hr₀val])
    rw [hN, show r₀NN * (2 * 8 * G) = 16 * (r₀NN * G) by ring] at h
    refine h.congr fun x _ => ?_
    change r₀ • (rel x • f (A (T x))) = r (T x) • f (A (T x))
    rw [hRadius, smul_smul]
  have hEq (x : SpineBase n) (hx : x ∈ B) :
      r x ^ 2 • Δ q x + fderiv ℝ q x ((((k' : ℝ) + 1) * r x) • v) +
          (0 : ℝ) • q x = F x := by
    have h := normalizedSuperlinearBase_spineBaseChart k' z x (hAt x hx)
    have hne : (A x).1 ≠ 0 := by
      exact (show 0 < (A x).1 by
        simpa only [A, superlinearRadius_spineBase] using offSpine_radius_pos hr₀ hρp hx).ne'
    have hOp : degreeOneOp k' z (A x) = translationOp k z (A x) := by
      simp only [degreeOneOp, translationOp, hkp]
    have hS : (A x).1 ^ 2 * (A x).1⁻¹ = (A x).1 := by
      rw [pow_two, mul_assoc, mul_inv_cancel₀ hne, mul_one]
    have hnorm : normalizedSuperlinearBase k' z (A x) = F x := by
      rw [normalizedSuperlinearBase_eq_degreeOneOp_smul k' z hne, hOp, heq _ (hAmap hx),
        smul_smul, hS]
      change (A x).1 • f (A x) = superlinearRadius v x • f (A x)
      rw [superlinearRadius_spineBase]
    simpa only [q, r, v, zero_smul, add_zero] using h.trans hnorm
  obtain ⟨_, hD, hDD⟩ := hC (c := 0) (by simp) p hρ hρp hq
    (fun x hx => hM _ (hAmap hx)) hF hEq
  let B₁ := (Module.finrank ℝ E : ℝ≥0) * (C * (16 * (r₀NN * G) + (ratio ^ 2)⁻¹ * M))
  let J := (Module.finrank ℝ E : ℝ≥0) * ((64 * C) * (G + loss * M))
  have hJ : r₀NN⁻¹ * (4 * B₁) ≤ J := by
    dsimp only [B₁, J]
    have hM' : loss * M ≤ 16 * (loss * M) := le_mul_of_one_le_left zero_le (by norm_num)
    calc
      _ = (Module.finrank ℝ E : ℝ≥0) * ((4 * C) *
          (16 * ((r₀NN⁻¹ * r₀NN) * G) + (r₀NN⁻¹ * (ratio ^ 2)⁻¹) * M)) := by ring
      _ = (Module.finrank ℝ E : ℝ≥0) * ((4 * C) * (16 * G + loss * M)) := by
        rw [inv_mul_cancel₀ hr₀NN.ne', one_mul, hLoss]
      _ ≤ (Module.finrank ℝ E : ℝ≥0) * ((4 * C) * (16 * G + 16 * (loss * M))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (add_le_add le_rfl hM') zero_le) zero_le
      _ = _ := by ring
  obtain ⟨hrel, _, _, _, _⟩ :=
    superlinear_offSpine_coefficient_bounds (norm_spineBaseRadial n) k' hα₁.le
      ratio.coe_nonneg hRatio₁
  have hrel' : ∀ x ∈ W, 0 < rel x := fun x hx => hrel x (hWS hx)
  have hInv : HolderBoundOn α W (fun x => (rel x)⁻¹) 2 :=
    (offSpine_relative_inv_holderBoundOn hα₁.le ratio.coe_nonneg hRatio₁).mono_set hWS
  have hG1 : ∀ i, HolderBoundOn α W (fun x => cylGradient z (A (T x)) i) J := by
    intro i
    have hWeighted : HolderBoundOn α W
        (fun x => ((r₀NN : ℝ) * rel x) • cylGradient z (A (T x)) i) B₁ := by
      refine (hD (spineBasisIndex n i)).congr fun x hx => ?_
      have hg := offSpine_chart_first (i := i)
        ((hAt (T x) (hTmap hx)).differentiableAt (by norm_num))
      change r (T x) • fderiv ℝ q (T x) (e (spineBasisIndex n i)) =
        ((r₀NN : ℝ) * rel x) • dirDeriv (coordDir n i) z (A (T x))
      rw [hRadius, hr₀val, hg]
    exact (holderBoundOn_remove_radialWeight hr₀NN hrel' hInv hWeighted).mono hJ
  have hH1 : ∀ i j, HolderBoundOn α W (fun x => weightedHessian z (A (T x)) i j) J := by
    intro i j
    have hWeighted : HolderBoundOn α W
        (fun x => ((r₀NN : ℝ) * rel x) • weightedHessian z (A (T x)) i j) B₁ := by
      refine (hDD (spineBasisIndex n i) (spineBasisIndex n j)).congr fun x hx => ?_
      have hh := offSpine_chart_second (i := i) (j := j) (hAt (T x) (hTmap hx))
      change r (T x) ^ 2 •
          fderiv ℝ (fun y => fderiv ℝ q y (e (spineBasisIndex n j))) (T x)
            (e (spineBasisIndex n i)) =
        ((r₀NN : ℝ) * rel x) • ((A (T x)).1 •
          dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) (A (T x)))
      have hr : (A (T x)).1 = r (T x) := (superlinearRadius_spineBase (T x)).symm
      rw [hh, hr, hRadius, hr₀val, smul_smul, pow_two]
    exact (holderBoundOn_remove_radialWeight hr₀NN hrel' hInv hWeighted).mono hJ
  have hG : HolderBoundOn α W (fun x => cylGradient z (A (T x))) (d * J) :=
    holderBoundOn_piLp_coordinates hG1
  have hH : HolderBoundOn α W (fun x => weightedHessian z (A (T x))) (d * (d * J)) :=
    holderBoundOn_piLp_coordinates fun i => holderBoundOn_piLp_coordinates (hH1 i)
  have h2 : d ≤ d ^ 2 := by rw [pow_two]; exact le_mul_of_one_le_right zero_le hd
  have hK : d ^ 2 * J = K := by dsimp only [J, K]; ring
  refine ⟨hG.mono ?_, hH.mono ?_⟩
  · rw [← hK]
    exact mul_le_mul_of_nonneg_right h2 zero_le
  · rw [← hK, pow_two, mul_assoc]

end Schauder.Analyticity
