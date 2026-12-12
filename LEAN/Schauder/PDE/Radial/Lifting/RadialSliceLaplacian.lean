import Schauder.Basic
import Schauder.PDE.Radial.Coordinates.RadialLineNormDerivatives

namespace Schauder

open Filter
open scoped BigOperators RealInnerProductSpace Topology

private theorem radialSlice_secondDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (x v : Vec k) (hx : x ≠ 0) (u : ℝ → F) (hu : ContDiffAt ℝ 2 u ‖x‖) :
    let a : ℝ := ⟪x, v⟫ / ‖x‖
    deriv (deriv (fun t : ℝ => u ‖x + t • v‖)) 0 =
      a ^ 2 • deriv (deriv u) ‖x‖ + ((‖v‖ ^ 2 - a ^ 2) / ‖x‖) • deriv u ‖x‖ := by
  let ρ : ℝ → ℝ := fun t => ‖x + t • v‖
  let a : ℝ := ⟪x, v⟫ / ‖x‖
  let b : ℝ := (‖v‖ ^ 2 - a ^ 2) / ‖x‖
  change deriv (deriv (u ∘ ρ)) 0 = a ^ 2 • deriv (deriv u) ‖x‖ + b • deriv u ‖x‖
  have hzero : ρ 0 = ‖x‖ := by
    simp only [ρ, zero_smul, add_zero]
  have hnorm : HasDerivAt ρ a 0 ∧ HasDerivAt (deriv ρ) b 0 :=
    radialLine_norm_derivatives x v hx
  have hcont : Continuous ρ :=
    (continuous_const.add (continuous_id.smul continuous_const)).norm
  have hpos : 0 < ρ 0 := by
    rw [hzero]
    exact norm_pos_iff.mpr hx
  have hnear : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ρ t :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  have huNear : ∀ᶠ r in 𝓝 ‖x‖, ContDiffAt ℝ 2 u r :=
    hu.eventually (by decide)
  have huAtZero : ∀ᶠ r in 𝓝 (ρ 0), ContDiffAt ℝ 2 u r := by
    rw [hzero]
    exact huNear
  have huAlong : ∀ᶠ t in 𝓝 (0 : ℝ), ContDiffAt ℝ 2 u (ρ t) :=
    hcont.continuousAt.eventually huAtZero
  have hlocal :
      deriv (u ∘ ρ) =ᶠ[𝓝 (0 : ℝ)] fun t => deriv ρ t • deriv u (ρ t) := by
    filter_upwards [hnear, huAlong] with t ht hut
    have hxt : x + t • v ≠ 0 := norm_pos_iff.mp ht
    let c : ℝ := ⟪x + t • v, v⟫ / ‖x + t • v‖
    have hbase : HasDerivAt (fun s : ℝ => ‖(x + t • v) + s • v‖) c 0 :=
      (radialLine_norm_derivatives (x + t • v) v hxt).1
    have htranslate : HasDerivAt (fun s : ℝ => s - t) 1 t :=
      (hasDerivAt_id t).sub_const t
    have hbase' :
        HasDerivAt (fun s : ℝ => ‖(x + t • v) + s • v‖) c (t - t) := by
      simpa only [sub_self] using hbase
    have hshift : (fun s : ℝ => ‖(x + t • v) + s • v‖) ∘ (fun s => s - t) = ρ := by
      funext s
      change ‖(x + t • v) + (s - t) • v‖ = ‖x + s • v‖
      rw [add_assoc, ← add_smul, show t + (s - t) = s by ring]
    have hs : HasDerivAt
        ((fun s : ℝ => ‖(x + t • v) + s • v‖) ∘ (fun s : ℝ => s - t)) (c * 1) t := by
      refine HasDerivAt.comp t ?_ htranslate
      exact hbase'
    rw [hshift, mul_one] at hs
    have hut' : HasDerivAt u (deriv u (ρ t)) (ρ t) :=
      (hut.differentiableAt (by decide)).hasDerivAt
    have hchain : HasDerivAt (u ∘ ρ) (c • deriv u (ρ t)) t := hut'.scomp t hs
    rw [hchain.deriv, hs.deriv]
  have hdf : ContDiffAt ℝ 1 (fderiv ℝ u) ‖x‖ := hu.fderiv_right (by norm_num)
  have hdu : ContDiffAt ℝ 1 (deriv u) ‖x‖ := by
    let evalOne := ContinuousLinearMap.apply ℝ F (1 : ℝ)
    change ContDiffAt ℝ 1 (evalOne ∘ fderiv ℝ u) ‖x‖
    exact evalOne.contDiff.contDiffAt.comp ‖x‖ hdf
  have hdu' : HasDerivAt (deriv u) (deriv (deriv u) ‖x‖) (ρ 0) := by
    rw [hzero]
    exact (hdu.differentiableAt (by decide)).hasDerivAt
  have hchain :
      HasDerivAt (deriv u ∘ ρ) (a • deriv (deriv u) ‖x‖) 0 :=
    hdu'.scomp 0 hnorm.1
  have hprod :
      HasDerivAt (fun t => deriv ρ t • deriv u (ρ t))
        (a ^ 2 • deriv (deriv u) ‖x‖ + b • deriv u ‖x‖) 0 := by
    have hsmul := hnorm.2.smul hchain
    change HasDerivAt (fun t => deriv ρ t • deriv u (ρ t)) _ 0 at hsmul
    simpa only [Function.comp_apply, hnorm.1.deriv, hzero, smul_smul, pow_two, add_comm]
      using hsmul
  exact (hprod.congr_of_eventuallyEq hlocal).deriv

/-- The radial block of the coordinate Laplacian of a norm-dependent function. -/
theorem radialSlice_sum_secondDeriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ}
    (e : OrthonormalBasis (Fin k) ℝ (Vec k)) (x : Vec k) (hx : x ≠ 0)
    (u : ℝ → F) (hu : ContDiffAt ℝ 2 u ‖x‖) :
    (∑ i : Fin k, deriv (deriv (fun t : ℝ => u ‖x + t • e i‖)) 0) =
      deriv (deriv u) ‖x‖ + (((k : ℝ) - 1) / ‖x‖) • deriv u ‖x‖ := by
  let a : Fin k → ℝ := fun i => ⟪x, e i⟫ / ‖x‖
  have hn : ‖x‖ ≠ 0 := (norm_pos_iff.mpr hx).ne'
  have hinner : (∑ i : Fin k, ⟪x, e i⟫ ^ 2) = ‖x‖ ^ 2 := by
    calc
      (∑ i : Fin k, ⟪x, e i⟫ ^ 2) = ∑ i : Fin k, ⟪x, e i⟫ * ⟪e i, x⟫ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pow_two, real_inner_comm (e i) x]
      _ = ⟪x, x⟫ := e.sum_inner_mul_inner x x
      _ = ‖x‖ ^ 2 := real_inner_self_eq_norm_sq x
  have ha : (∑ i : Fin k, a i ^ 2) = 1 := by
    simp only [a, div_pow, ← Finset.sum_div, hinner, div_self (pow_ne_zero 2 hn)]
  have hunit (i : Fin k) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have hb : (∑ i : Fin k, (‖e i‖ ^ 2 - a i ^ 2) / ‖x‖) =
      ((k : ℝ) - 1) / ‖x‖ := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ha]
    simp only [hunit, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
  calc
    (∑ i : Fin k, deriv (deriv (fun t : ℝ => u ‖x + t • e i‖)) 0) =
        ∑ i : Fin k, (a i ^ 2 • deriv (deriv u) ‖x‖ +
          ((‖e i‖ ^ 2 - a i ^ 2) / ‖x‖) • deriv u ‖x‖) := by
      exact Finset.sum_congr rfl fun i _ => radialSlice_secondDeriv x (e i) hx u hu
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_smul, ← Finset.sum_smul, ha, hb, one_smul]

end Schauder
