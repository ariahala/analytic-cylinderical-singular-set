import Schauder.PDE.Radial.Flux.RadialFluxPrimitive
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Module

namespace Schauder

open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Topology

/-- Rescale the unit-interval primitive identity to an arbitrary positive radius. -/
private theorem hasDerivAt_radialFlux_of_radius
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (k : ℕ) (hk : 2 ≤ k) (R : ℝ) (g : ℝ → V)
    (hg : ContinuousOn g (Set.Icc 0 R)) (r : ℝ) (hr₀ : 0 < r) (hrR : r < R) :
    HasDerivAt
      (fun t : ℝ => t ^ (k - 1) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * t)))
      (r ^ (k - 2) • g r) r := by
  have hR : 0 < R := hr₀.trans hrR
  have harg (t : ℝ) : t / R * R = t := by
    field_simp [hR.ne']
  have hg' : ContinuousOn (fun t : ℝ => g (t * R)) (Set.Icc 0 1) := by
    apply hg.comp (continuous_id.mul continuous_const).continuousOn
    intro t ht
    exact ⟨mul_nonneg ht.1 hR.le, by
      calc
        t * R ≤ 1 * R := mul_le_mul_of_nonneg_right ht.2 hR.le
        _ = R := one_mul R⟩
  let G : ℝ → V := fun t =>
    t ^ (k - 1) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g ((s * t) * R))
  have hG : HasDerivAt G ((r / R) ^ (k - 2) • g ((r / R) * R)) (r / R) :=
    hasDerivAt_weighted_radialFlux k hk (fun t => g (t * R)) hg' (r / R)
      (div_pos hr₀ hR) ((div_lt_iff₀ hR).2 (by simpa only [one_mul] using hrR))
  have hdiv : HasDerivAt (fun t : ℝ => t / R) R⁻¹ r := by
    simpa only [id_eq, one_div] using (hasDerivAt_id r).div_const R
  have hscaled :
      HasDerivAt (fun t : ℝ => R ^ (k - 1) • G (t / R))
        (R ^ (k - 1) • (R⁻¹ • ((r / R) ^ (k - 2) • g ((r / R) * R)))) r :=
    (hG.scomp r hdiv).const_smul (R ^ (k - 1))
  have hsucc : k - 1 = (k - 2) + 1 := by omega
  have hcoeff : (R ^ (k - 1) * R⁻¹) * (r / R) ^ (k - 2) = r ^ (k - 2) := by
    rw [hsucc, pow_succ]
    calc
      _ = R ^ (k - 2) * (r / R) ^ (k - 2) := by field_simp [hR.ne']
      _ = _ := by rw [← mul_pow, mul_comm R (r / R), harg]
  have hvalue :
      R ^ (k - 1) • (R⁻¹ • ((r / R) ^ (k - 2) • g ((r / R) * R))) =
        r ^ (k - 2) • g r := by
    rw [harg, ← mul_smul, ← mul_smul, hcoeff]
  rw [hvalue] at hscaled
  apply hscaled.congr_of_eventuallyEq
  filter_upwards with t
  have hb :
      (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g ((s * (t / R)) * R)) =
        ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * t) := by
    apply intervalIntegral.integral_congr
    intro s _
    change s ^ (k - 2) • g ((s * (t / R)) * R) =
      s ^ (k - 2) • g (s * t)
    rw [mul_assoc, harg]
  dsimp only [G]
  rw [hb, ← mul_smul, ← mul_pow, mul_comm R (t / R), harg]

/-- Away from the axis, the sum of the coordinate flux derivatives is the radial forcing
divided by the radius. -/
theorem radialFlux_coordinate_divergence
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (k : ℕ) (hk : 2 ≤ k)
    (e : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)))
    (R : ℝ) (g : ℝ → V) (hg : ContinuousOn g (Set.Icc 0 R))
    (x : EuclideanSpace ℝ (Fin k)) (hr₀ : 0 < ‖x‖) (hrR : ‖x‖ < R) :
    ∑ i, fderiv ℝ
      (fun u : EuclideanSpace ℝ (Fin k) =>
        (⟪u, e i⟫ / ‖u‖) • (∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * ‖u‖)))
      x (e i) = ‖x‖⁻¹ • g ‖x‖ := by
  let E := EuclideanSpace ℝ (Fin k)
  let r : ℝ := ‖x‖
  let b : ℝ → V := fun t => ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * t)
  let F : ℝ → V := fun t => t ^ (k - 1) • b t
  let D : V := r ^ (k - 2) • g r
  let A (i : Fin k) (u : E) : V := (⟪u, e i⟫ / ‖u‖) • b ‖u‖
  let a (i : Fin k) : ℝ := ⟪x, e i⟫
  let p : ℝ := (r ^ k)⁻¹
  let q : ℝ := -(k : ℝ) * p / r
  let L (y : E) : E →L[ℝ] ℝ := innerSL ℝ y
  change ∑ i, fderiv ℝ (A i) x (e i) = r⁻¹ • g r
  have hrne : r ≠ 0 := hr₀.ne'
  have hone (t : ℝ) : (1 : ℝ →L[ℝ] ℝ) t = t := rfl
  have hk₁ : k = (k - 1) + 1 := by omega
  have hpow (t : ℝ) : t ^ k = t ^ (k - 1) * t :=
    (congrArg (fun n : ℕ => t ^ n) hk₁).trans (pow_succ t (k - 1))
  have hF : HasDerivAt F D r := hasDerivAt_radialFlux_of_radius k hk R g hg r hr₀ hrR
  have hp : HasDerivAt (fun t : ℝ => (t ^ k)⁻¹) q r := by
    have hinv := ((hasDerivAt_id r).pow k).inv (pow_ne_zero k hrne)
    change HasDerivAt (fun t : ℝ => (t ^ k)⁻¹)
      (-(↑k * r ^ (k - 1) * 1) / (r ^ k) ^ 2) r at hinv
    have hq : (-(↑k * r ^ (k - 1) * 1) / (r ^ k) ^ 2) = q := by
      dsimp only [q, p]
      rw [hpow r]
      field_simp [hrne, pow_ne_zero (k - 1) hrne] <;> ring
    rwa [hq] at hinv
  have hL (y z : E) : L y z = ⟪y, z⟫ := rfl
  have hnormSq : HasFDerivAt (fun u : E => ‖u‖ ^ 2) ((2 : ℝ) • L x) x := by
    have hsquare : (fun u : E => ‖u‖ ^ 2) = (fun u : E => ⟪u, u⟫) :=
      funext fun u => (real_inner_self_eq_norm_sq u).symm
    rw [hsquare]
    have hself :=
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt (x := x)).clm_apply
        (hasFDerivAt_id x)
    change HasFDerivAt (fun u : E => ⟪u, u⟫) _ x at hself
    convert hself using 1
    apply ContinuousLinearMap.ext
    intro y
    first
    | change 2 * ⟪x, y⟫ = ⟪x, y⟫ + ⟪y, x⟫
    | change 2 * ⟪x, y⟫ = ⟪y, x⟫ + ⟪x, y⟫
    have hsym : ⟪y, x⟫ = ⟪x, y⟫ := by rw [real_inner_comm]
    rw [hsym, two_mul]
  have hnorm : HasFDerivAt (fun u : E => ‖u‖) (r⁻¹ • L x) x := by
    have hsqrt := Real.hasDerivAt_sqrt (x := ‖x‖ ^ 2) (pow_ne_zero 2 hr₀.ne')
    have hcomp := hsqrt.hasFDerivAt.comp x hnormSq
    have hfun : (Real.sqrt ∘ fun u : E => ‖u‖ ^ 2) = (fun u : E => ‖u‖) :=
      funext fun u => Real.sqrt_sq (norm_nonneg u)
    rw [hfun] at hcomp
    convert hcomp using 1
    apply ContinuousLinearMap.ext
    intro y
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.toSpanSingleton_apply, Real.sqrt_sq (norm_nonneg x),
      smul_eq_mul, r]
    field_simp [hr₀.ne'] <;> ring
  have hcoord (i : Fin k) : HasFDerivAt (fun u : E => ⟪u, e i⟫) (L (e i)) x := by
    have hfun : (fun u : E => ⟪u, e i⟫) = (L (e i) : E → ℝ) := by
      funext u
      rw [hL, real_inner_comm]
    rw [hfun]
    exact (L (e i)).hasFDerivAt
  have hunit (i : Fin k) : ⟪e i, e i⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, e.orthonormal.norm_eq_one i, one_pow]
  have hlocal (i : Fin k) :
      A i =ᶠ[𝓝 x] (fun u : E => (⟪u, e i⟫ * (‖u‖ ^ k)⁻¹) • F ‖u‖) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hr₀)] with u hu
    have hun : ‖u‖ ≠ 0 := (show 0 < ‖u‖ from hu).ne'
    change (⟪u, e i⟫ / ‖u‖) • b ‖u‖ =
      (⟪u, e i⟫ * (‖u‖ ^ k)⁻¹) • (‖u‖ ^ (k - 1) • b ‖u‖)
    rw [← mul_smul]
    congr 1
    rw [hpow ‖u‖]
    field_simp [hun, pow_ne_zero (k - 1) hun] <;> ring
  have hcolumn (i : Fin k) :
      fderiv ℝ (A i) x (e i) =
        (p + (q * r⁻¹) * a i ^ 2) • F r + ((p * r⁻¹) * a i ^ 2) • D := by
    have hscalar := (hcoord i).mul (hp.hasFDerivAt.comp x hnorm)
    have hcolumnDeriv :=
      (hscalar.smul (hF.hasFDerivAt.comp x hnorm)).congr_of_eventuallyEq (hlocal i)
    rw [hcolumnDeriv.fderiv]
    simp only [Pi.mul_apply, Function.comp_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.toSpanSingleton_apply,
      hone, hL, hunit, smul_eq_mul, a, p, r]
    module
  have hsquares : ∑ i, a i ^ 2 = r ^ 2 := by
    calc
      _ = ∑ i, ⟪x, e i⟫ * ⟪e i, x⟫ := by
        apply Finset.sum_congr rfl
        intro i _
        change ⟪x, e i⟫ ^ 2 = ⟪x, e i⟫ * ⟪e i, x⟫
        rw [pow_two, real_inner_comm (e i) x]
      _ = _ := (e.sum_inner_mul_inner x x).trans (real_inner_self_eq_norm_sq x)
  have hcancel : (k : ℝ) * p + (q * r⁻¹) * r ^ 2 = 0 := by
    dsimp only [q]
    field_simp [hrne] <;> ring
  have hk₂ : k = (k - 2) + 2 := by omega
  have hpow₂ : r ^ k = r ^ (k - 2) * r ^ 2 :=
    (congrArg (fun n : ℕ => r ^ n) hk₂).trans (pow_add r (k - 2) 2)
  have hforce : ((p * r⁻¹) * r ^ 2) * r ^ (k - 2) = r⁻¹ := by
    dsimp only [p]
    rw [hpow₂]
    field_simp [hrne, pow_ne_zero (k - 2) hrne] <;> ring
  calc
    _ = (∑ i, (p + (q * r⁻¹) * a i ^ 2)) • F r +
        (∑ i, (p * r⁻¹) * a i ^ 2) • D := by
      simp only [hcolumn, Finset.sum_add_distrib, Finset.sum_smul, add_smul]
    _ = ((k : ℝ) * p + (q * r⁻¹) * r ^ 2) • F r +
        ((p * r⁻¹) * r ^ 2) • D := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hsquares]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = _ := by
      rw [hcancel, zero_smul, zero_add]
      change ((p * r⁻¹) * r ^ 2) • (r ^ (k - 2) • g r) = r⁻¹ • g r
      rw [← mul_smul, hforce]

end Schauder
