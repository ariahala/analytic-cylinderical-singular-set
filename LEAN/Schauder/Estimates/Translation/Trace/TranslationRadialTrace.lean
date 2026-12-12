import Schauder.Estimates.Translation.Forcing.ForcingSpineLimit

namespace Schauder

open Filter
open scoped BigOperators Topology

/-- A joint spine limit persists when the cylinder radius is decreased. -/
theorem has_spine_value.restrict_radius {n : ℕ} {F : Type*} [TopologicalSpace F]
    {R₁ R₂ : ℝ} {u : Point n → F} {y : Vec n} {v : F}
    (h : has_spine_value R₂ u y v) (hR : R₁ ≤ R₂) :
    has_spine_value R₁ u y v := by
  have hsub : cylinder n R₁ ⊆ cylinder n R₂ :=
    Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (Metric.ball_subset_ball hR)
  exact Tendsto.mono_left h (nhdsWithin_mono _ hsub)

/-- The pointwise translation equation determines the radial derivative trace
when the forcing has a joint spine limit and the weighted Hessian tends to zero. -/
theorem translation_radial_trace_of_weightedHessian_zero
    {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (hk : 2 ≤ k) (R : ℝ) (z f : Point n → E) (y : Vec n) (b : E)
    (hPDE : ∀ p ∈ cylinder n R, translationOp k z p = p.1⁻¹ • f p)
    (hf : has_spine_value R f y b)
    (hH : has_spine_value R (weightedHessian z) y 0) :
    has_spine_value R (dirDeriv (radialDir n) z) y ((((k : ℝ) - 1)⁻¹) • b) := by
  let l : Filter (Point n) := 𝓝[cylinder n R] (0, y)
  change Tendsto f l (𝓝 b) at hf
  change Tendsto (weightedHessian z) l (𝓝 0) at hH
  have hcoord (i j : Fin (n + 1)) :
      Tendsto
        (fun p : Point n => p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) z) p)
        l (𝓝 0) := by
    have hrow :
        Continuous (fun A : PiLp 2 (fun _ : Fin (n + 1) =>
          PiLp 2 (fun _ : Fin (n + 1) => E)) => A i) :=
      PiLp.continuous_apply 2 _ i
    have hentry : Continuous (fun row : PiLp 2 (fun _ : Fin (n + 1) => E) => row j) :=
      PiLp.continuous_apply 2 _ j
    have hproj :
        ContinuousAt (fun A : PiLp 2 (fun _ : Fin (n + 1) =>
          PiLp 2 (fun _ : Fin (n + 1) => E)) => A i j) 0 :=
      (hentry.comp hrow).continuousAt
    exact hproj.tendsto.comp hH
  let rr := fun p : Point n => p.1 • dirDeriv (radialDir n) (dirDeriv (radialDir n) z) p
  let tt := fun (i : Fin n) (p : Point n) =>
    p.1 • dirDeriv (tangentDir i) (dirDeriv (tangentDir i) z) p
  have hrr : Tendsto rr l (𝓝 0) := by
    simpa only [rr, coordDir, Fin.cases_zero] using hcoord 0 0
  have htt (i : Fin n) : Tendsto (tt i) l (𝓝 0) := by
    simpa only [tt, coordDir, Fin.cases_succ] using hcoord i.succ i.succ
  have hsum : Tendsto (fun p => ∑ i : Fin n, tt i p) l (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun i _ => htt i)
  let a : ℝ := (k : ℝ) - 1
  have ha : a ≠ 0 := by
    have hk' : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [a]
    linarith only [hk']
  have hsub : Tendsto (fun p => f p - (rr p + ∑ i : Fin n, tt i p)) l (𝓝 b) := by
    simpa only [add_zero, sub_zero] using hf.sub (hrr.add hsum)
  have hlimit :
      Tendsto (fun p => a⁻¹ • (f p - (rr p + ∑ i : Fin n, tt i p))) l
        (𝓝 (a⁻¹ • b)) :=
    tendsto_const_nhds.smul hsub
  change Tendsto (dirDeriv (radialDir n) z) l (𝓝 (a⁻¹ • b))
  refine hlimit.congr' ?_
  have hmem : ∀ᶠ p in l, p ∈ cylinder n R := self_mem_nhdsWithin
  filter_upwards [hmem] with p hp
  have hr : 0 < p.1 := hp.1.1
  have hdrift : p.1 * (((k : ℝ) - 1) / p.1) = a := by
    rw [mul_comm, div_mul_cancel₀ _ hr.ne']
  have hscaled := congrArg (fun v : E => p.1 • v) (hPDE p hp)
  simp only [translationOp, smul_add, Finset.smul_sum, smul_smul, hdrift,
    mul_inv_cancel₀ hr.ne', one_smul] at hscaled
  have hbalanced :
      a • dirDeriv (radialDir n) z p + (rr p + ∑ i : Fin n, tt i p) = f p := by
    calc
      _ = rr p + a • dirDeriv (radialDir n) z p + ∑ i : Fin n, tt i p := by ac_rfl
      _ = f p := hscaled
  rw [← eq_sub_of_add_eq hbalanced, smul_smul, inv_mul_cancel₀ ha, one_smul]

end Schauder
