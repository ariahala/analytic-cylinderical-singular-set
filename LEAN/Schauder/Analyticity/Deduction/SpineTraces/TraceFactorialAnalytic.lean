import Mathlib.Analysis.Analytic.Basic
import TauCeti.Analysis.Calculus.ContDiff.FTaylorSeries
import TauCeti.Analysis.Calculus.Taylor.Integral

/-!
# Analyticity from factorial bounds on the spine
-/

namespace Schauder.Analyticity

open Filter Metric
open scoped ContDiff ENNReal NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth real map with uniform factorial bounds on its positive-order Fréchet derivatives
on a ball is analytic there. The proof uses the usual Taylor coefficients. -/
theorem analyticOnNhd_of_iteratedFDeriv_factorial_bound [CompleteSpace F]
    {f : E → F} {a : E} {R C L : ℝ} (hL : 0 < L)
    (hf : ContDiffOn ℝ ∞ f (ball a R))
    (hbound : ∀ n : ℕ, 0 < n → ∀ x ∈ ball a R,
      ‖iteratedFDeriv ℝ n f x‖ ≤ C * L ^ n * (n.factorial : ℝ)) :
    AnalyticOnNhd ℝ f (ball a R) := by
  intro x hx
  let p : FormalMultilinearSeries ℝ E F := fun n =>
    (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n f x
  have hd : 0 < R - dist x a := sub_pos.mpr (mem_ball.mp hx)
  let r : ℝ≥0 := ⟨min (R - dist x a) L⁻¹, (lt_min hd (inv_pos.mpr hL)).le⟩
  have hr : 0 < (r : ℝ) := lt_min hd (inv_pos.mpr hL)
  have hrL : (r : ℝ) ≤ L⁻¹ := min_le_right _ _
  have hrR : (r : ℝ) ≤ R - dist x a := min_le_left _ _
  let M := max C ‖f x‖
  have hM : 0 ≤ M := (norm_nonneg _).trans (le_max_right _ _)
  have hp (n : ℕ) : ‖p n‖ ≤ M * L ^ n := by
    cases n with
    | zero =>
      simpa only [p, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
        norm_iteratedFDeriv_zero, pow_zero, mul_one] using (le_max_right C ‖f x‖)
    | succ n =>
      have hn : 0 < ((n + 1).factorial : ℝ) := by positivity
      rw [show p (n + 1) = ((n + 1).factorial : ℝ)⁻¹ • iteratedFDeriv ℝ (n + 1) f x from rfl,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn.le), ← div_eq_inv_mul, div_le_iff₀ hn]
      exact (hbound (n + 1) (Nat.succ_pos n) x hx).trans <|
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hL.le _)) hn.le
  have hradius : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound M fun n => ?_
    calc
      ‖p n‖ * (r : ℝ) ^ n ≤ (M * L ^ n) * (r : ℝ) ^ n :=
        mul_le_mul_of_nonneg_right (hp n) (by positivity)
      _ = M * (L * (r : ℝ)) ^ n := by rw [mul_pow, mul_assoc]
      _ ≤ M := mul_le_of_le_one_right hM <|
        pow_le_one₀ (mul_nonneg hL.le r.coe_nonneg) <| by
          rw [mul_comm]
          exact (le_div_iff₀ hL).mp (by rwa [one_div])
  refine HasFPowerSeriesOnBall.analyticAt (r := (r : ℝ≥0∞))
    ⟨hradius, ENNReal.coe_pos.mpr (NNReal.coe_pos.mp hr), ?_⟩
  intro y hy
  have hyNorm : ‖y‖ < (r : ℝ) := by
    rwa [Metric.eball_coe, mem_ball, dist_zero_right] at hy
  have hseg (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • y ∈ ball a R := by
    have hdist : dist (x + t • y) x ≤ ‖y‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2
    apply mem_ball.mpr
    calc
      dist (x + t • y) a ≤ dist (x + t • y) x + dist x a := dist_triangle _ _ _
      _ ≤ ‖y‖ + dist x a := add_le_add_left hdist _
      _ < R := by linarith only [hyNorm, hrR]
  have hrem (n : ℕ) :
      ‖f (x + y) - ∑ k ∈ Finset.range (n + 1), p k (fun _ => y)‖ ≤
        C * (L * ‖y‖) ^ (n + 1) := by
    have hn : 0 < ((n + 1).factorial : ℝ) := by positivity
    calc
      _ ≤ (C * L ^ (n + 1) * ((n + 1).factorial : ℝ)) *
            ‖y‖ ^ (n + 1) / ((n + 1).factorial : ℝ) :=
        TauCeti.norm_map_add_sub_sum_iteratedFDeriv_le
          (fun t ht => (hf.contDiffAt (isOpen_ball.mem_nhds (hseg t ht))).of_le (by simp))
          (fun t ht => hbound (n + 1) (Nat.succ_pos n) _ (hseg t (Set.Ioo_subset_Icc_self ht)))
      _ = _ := by
        rw [mul_right_comm (C * L ^ (n + 1)), mul_div_cancel_right₀ _ hn.ne', mul_pow, mul_assoc]
  have hratio : L * ‖y‖ < 1 := by
    rw [mul_comm]
    exact (lt_div_iff₀ hL).mp (by rw [one_div]; exact hyNorm.trans_le hrL)
  have hsmall : Tendsto (fun n : ℕ => C * (L * ‖y‖) ^ (n + 1)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using
      ((tendsto_pow_atTop_nhds_zero_of_lt_one (mul_nonneg hL.le (norm_nonneg y)) hratio).comp
        (tendsto_add_atTop_nat 1)).const_mul C
  have hlimit : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range (n + 1), p k (fun _ => y))
      atTop (𝓝 (f (x + y))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (norm_sub_rev _ _).le.trans (hrem n))
      hsmall
  have hs := (p.summable (show y ∈ eball 0 p.radius from eball_subset_eball hradius hy)).hasSum
  have heq := tendsto_nhds_unique (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) hlimit
  exact heq ▸ hs

/-- A pointwise trace of smooth slices is analytic if the slice jets converge locally
uniformly and satisfy uniform factorial bounds in the positive orders. -/
theorem analyticOnNhd_of_locallyUniform_jet_limits_factorial_bound [CompleteSpace F]
    {ι : Type*} {l : Filter ι} [l.NeBot] {u : E → F} {f : ι → E → F}
    {g : (n : ℕ) → E → E [×n]→L[ℝ] F} {a : E} {R C L : ℝ} (hL : 0 < L)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (ball a R))
    (hjet : ∀ n, TendstoLocallyUniformlyOn (fun i => iteratedFDeriv ℝ n (f i)) (g n) l (ball a R))
    (hu : ∀ x ∈ ball a R, Tendsto (fun i => f i x) l (𝓝 (u x)))
    (hbound : ∀ n : ℕ, 0 < n → ∀ x ∈ ball a R, ∀ᶠ i in l,
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * L ^ n * (n.factorial : ℝ)) :
    AnalyticOnNhd ℝ u (ball a R) := by
  obtain ⟨v, hv, hEq⟩ := isOpen_ball.exists_smooth_of_locallyUniform_jet_limits f hf g hjet
  refine AnalyticOnNhd.congr isOpen_ball
    (analyticOnNhd_of_iteratedFDeriv_factorial_bound (C := C) hL hv ?_) ?_
  · intro n hn x hx
    rw [hEq n hx]
    exact le_of_tendsto ((hjet n).tendsto_at hx).norm (hbound n hn x hx)
  · intro x hx
    have h0 := (hjet 0).tendsto_at hx
    rw [← hEq 0 hx] at h0
    have hlim := ((continuousMultilinearCurryFin0 ℝ E F).continuous.tendsto _).comp h0
    change Tendsto (fun i => f i x) l (𝓝 (v x)) at hlim
    exact tendsto_nhds_unique hlim (hu x hx)

section Coordinates

variable {d : ℕ}

/-- The ordered mixed coordinate derivative indexed by a tuple of coordinate indices. -/
noncomputable def spineCoordinateDeriv :
    (n : ℕ) → (Fin n → Fin d) → (EuclideanSpace ℝ (Fin d) → F) →
      EuclideanSpace ℝ (Fin d) → F
  | 0, _, f => f
  | n + 1, j, f => fun x =>
      fderiv ℝ (spineCoordinateDeriv n (Fin.tail j) f) x (EuclideanSpace.single (j 0) 1)

/-- Evaluating the iterated Fréchet derivative on coordinate vectors gives the corresponding
ordered mixed coordinate derivative. -/
theorem iteratedFDeriv_apply_spine_coordinate_vectors
    {f : EuclideanSpace ℝ (Fin d) → F} {s : Set (EuclideanSpace ℝ (Fin d))}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) (j : Fin n → Fin d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ s) :
    iteratedFDeriv ℝ n f x (fun i => EuclideanSpace.single (j i) 1) =
      spineCoordinateDeriv n j f x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ n f) x :=
      ((hf.contDiffAt (hs.mem_nhds hx)).iteratedFDeriv_right (m := 1) (by simp)).differentiableAt
        one_ne_zero
    have heq : (fun y => iteratedFDeriv ℝ n f y (fun i => EuclideanSpace.single (j i.succ) 1))
        =ᶠ[𝓝 x] spineCoordinateDeriv n (Fin.tail j) f :=
      Filter.mem_of_superset (hs.mem_nhds hx) fun y hy => ih (Fin.tail j) hy
    rw [hdiff.iteratedFDeriv_succ_apply_left']
    change fderiv ℝ _ x (EuclideanSpace.single (j 0) 1) =
      fderiv ℝ (spineCoordinateDeriv n (Fin.tail j) f) x (EuclideanSpace.single (j 0) 1)
    rw [show (Fin.tail (fun i => EuclideanSpace.single (j i) (1 : ℝ))) =
        (fun i => EuclideanSpace.single (j i.succ) 1) from rfl, heq.fderiv_eq]

private theorem spine_multilinear_opNorm_le_of_coordinate_bound {n : ℕ}
    (A : EuclideanSpace ℝ (Fin d) [×n]→L[ℝ] F) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ j : Fin n → Fin d, ‖A (fun i => EuclideanSpace.single (j i) 1)‖ ≤ B) :
    ‖A‖ ≤ (d : ℝ) ^ n * B := by
  refine A.opNorm_le_bound (mul_nonneg (by positivity) hB) fun v => ?_
  have hrepr (i : Fin n) : (∑ j : Fin d, v i j • EuclideanSpace.single j 1) = v i := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin d) ℝ).sum_repr (v i)
  calc
    ‖A v‖ =
        ‖∑ j : Fin n → Fin d, (∏ i, v i (j i)) • A (fun i => EuclideanSpace.single (j i) 1)‖ := by
      have hv := funext hrepr
      nth_rw 1 [← hv]
      rw [A.map_sum]
      simp only [A.map_smul_univ]
    _ ≤ ∑ j : Fin n → Fin d, ‖(∏ i, v i (j i)) • A (fun i => EuclideanSpace.single (j i) 1)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j : Fin n → Fin d, (∏ i, ‖v i‖) * B := by
      refine Finset.sum_le_sum fun j _ => ?_
      rw [norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ =>
          PiLp.norm_apply_le (v i) (j i))
        (hA j) (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow]
      ring

variable [CompleteSpace F]

/-- Uniform factorial bounds on positive-order mixed coordinate derivatives imply
real analyticity of a smooth Euclidean spine trace with values in a real Banach space. -/
theorem analyticOnNhd_of_spineCoordinateDeriv_factorial_bound
    {f : EuclideanSpace ℝ (Fin d) → F} {a : EuclideanSpace ℝ (Fin d)} {R C L : ℝ}
    (hC : 0 ≤ C) (hL : 0 < L) (hf : ContDiffOn ℝ ∞ f (ball a R))
    (hbound : ∀ (n : ℕ), 0 < n → ∀ (j : Fin n → Fin d), ∀ x ∈ ball a R,
      ‖spineCoordinateDeriv n j f x‖ ≤ C * L ^ n * (n.factorial : ℝ)) :
    AnalyticOnNhd ℝ f (ball a R) := by
  have hd : 0 < max 1 (d : ℝ) := zero_lt_one.trans_le (le_max_left _ _)
  refine analyticOnNhd_of_iteratedFDeriv_factorial_bound (C := C) (mul_pos hd hL) hf
    fun n hn x hx => ?_
  have h := spine_multilinear_opNorm_le_of_coordinate_bound (iteratedFDeriv ℝ n f x)
    (B := C * L ^ n * (n.factorial : ℝ)) (by positivity) fun j => by
      rw [iteratedFDeriv_apply_spine_coordinate_vectors isOpen_ball hf n j hx]
      exact hbound n hn j x hx
  calc
    _ ≤ (d : ℝ) ^ n * (C * L ^ n * (n.factorial : ℝ)) := h
    _ ≤ (max 1 (d : ℝ)) ^ n * (C * L ^ n * (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _)
        (by positivity)
    _ = _ := by
      rw [mul_pow]
      ring

/-- The shifted factorial bounds for the graph trace also imply real analyticity.
Only the positive-order derivatives enter this criterion. -/
theorem analyticOnNhd_of_spineCoordinateDeriv_shifted_factorial_bound
    {f : EuclideanSpace ℝ (Fin d) → F} {a : EuclideanSpace ℝ (Fin d)} {R C L : ℝ}
    (hC : 0 ≤ C) (hL : 1 ≤ L) (hf : ContDiffOn ℝ ∞ f (ball a R))
    (hbound : ∀ (n : ℕ), 0 < n → ∀ (j : Fin n → Fin d), ∀ x ∈ ball a R,
      ‖spineCoordinateDeriv n j f x‖ ≤ C * L ^ (n - 1) * ((n - 1).factorial : ℝ)) :
    AnalyticOnNhd ℝ f (ball a R) := by
  refine analyticOnNhd_of_spineCoordinateDeriv_factorial_bound hC (zero_lt_one.trans_le hL) hf
    fun n hn j x hx => (hbound n hn j x hx).trans ?_
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Nat.succ_sub_one, pow_succ]
  have hL₀ : 0 ≤ L := (zero_le_one : (0 : ℝ) ≤ 1).trans hL
  have hpow : L ^ m ≤ L ^ m * L :=
    le_mul_of_one_le_right (pow_nonneg hL₀ _) hL
  have hfact : (m.factorial : ℝ) ≤ ((m + 1).factorial : ℝ) := by
    exact_mod_cast (Nat.monotone_factorial (Nat.le_succ m))
  exact mul_le_mul (mul_le_mul_of_nonneg_left hpow hC) hfact (by positivity) (by positivity)

end Coordinates

end Schauder.Analyticity
