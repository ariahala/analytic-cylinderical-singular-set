import Schauder.PDE.Radial.Coordinates.RadialLineNormDerivatives

namespace Schauder

open MeasureTheory Filter
open scoped BigOperators RealInnerProductSpace Topology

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

private theorem hasDerivAt_inv_smul_radialFlux
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (k : ℕ) (hk : 2 ≤ k) (R : ℝ) (g : ℝ → V)
    (hg : ContinuousOn g (Set.Icc 0 R)) (r : ℝ) (hr₀ : 0 < r) (hrR : r < R) :
    let b (t : ℝ) : V := ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * t)
    HasDerivAt (fun t => t⁻¹ • b t)
      ((r ^ 2)⁻¹ • (g r - (k : ℝ) • b r)) r := by
  intro b
  let P (t : ℝ) := t ^ (k - 1) • b t
  have hP : HasDerivAt P (r ^ (k - 2) • g r) r :=
    hasDerivAt_radialFlux_of_radius k hk R g hg r hr₀ hrR
  have hp : HasDerivAt (fun t : ℝ => (t ^ k)⁻¹)
      (-(↑k * r ^ (k - 1)) / (r ^ k) ^ 2) r := by
    have hinv := ((hasDerivAt_id r).pow k).inv (pow_ne_zero k hr₀.ne')
    change HasDerivAt (fun t : ℝ => (t ^ k)⁻¹)
      (-(↑k * r ^ (k - 1) * 1) / (r ^ k) ^ 2) r at hinv
    simpa only [mul_one] using hinv
  have hpow (t : ℝ) : t ^ k = t ^ (k - 1) * t :=
    (congrArg (fun j : ℕ => t ^ j) (show k = k - 1 + 1 by omega)).trans
      (pow_succ t (k - 1))
  have hpow₂ : r ^ k = r ^ (k - 2) * r ^ 2 :=
    (congrArg (fun j : ℕ => r ^ j) (show k = k - 2 + 2 by omega)).trans
      (pow_add r (k - 2) 2)
  have ha : (r ^ k)⁻¹ * r ^ (k - 2) = (r ^ 2)⁻¹ := by
    rw [hpow₂]
    field_simp [hr₀.ne', pow_ne_zero (k - 2) hr₀.ne']
  have hb : (-(↑k * r ^ (k - 1)) / (r ^ k) ^ 2) * r ^ (k - 1) =
      -((r ^ 2)⁻¹ * (k : ℝ)) := by
    rw [hpow r]
    field_simp [hr₀.ne', pow_ne_zero (k - 1) hr₀.ne'] <;> ring
  have h := hp.smul hP
  change HasDerivAt (fun t => (t ^ k)⁻¹ • P t)
    ((r ^ k)⁻¹ • (r ^ (k - 2) • g r) +
      (-(↑k * r ^ (k - 1)) / (r ^ k) ^ 2) • (r ^ (k - 1) • b r)) r at h
  rw [← mul_smul, ← mul_smul, ha, hb, neg_smul, ← sub_eq_add_neg,
    ← smul_smul, ← smul_sub] at h
  apply h.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr₀] with t ht
  change t⁻¹ • b t = (t ^ k)⁻¹ • (t ^ (k - 1) • b t)
  rw [← mul_smul, hpow t]
  congr 1
  field_simp [(show (0 : ℝ) < t from ht).ne', pow_ne_zero (k - 1) (ne_of_gt ht)]

/-- The radial flux has the indicated coordinate line derivative wherever the
radial norm is positive and the radial profile is continuous up to a larger radius. -/
theorem hasLineDerivAt_radialFlux_coordinate
    {k n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    (hk : 2 ≤ k) (g : Point n → V) (x : Vec k) (y : Vec n) (i : Fin k)
    (R : ℝ) (hr₀ : 0 < ‖x‖) (hrR : ‖x‖ < R)
    (hg : ContinuousOn (fun t : ℝ => g (t, y)) (Set.Icc 0 R)) :
    let b (p : Point n) : V := ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * p.1, p.2)
    let r := ‖x‖
    HasLineDerivAt ℝ
      (fun p : Vec k × Vec n => (p.1 i / ‖p.1‖) • b (‖p.1‖, p.2))
      (r⁻¹ • b (r, y) + (x i ^ 2 / r ^ 3) • (g (r, y) - (k : ℝ) • b (r, y)))
      (x, y) (EuclideanSpace.single i 1, 0) := by
  intro b r
  let e : Vec k := EuclideanSpace.single i 1
  let ρ (t : ℝ) := ‖x + t • e‖
  let J (s : ℝ) := s⁻¹ • b (s, y)
  let D : V := g (r, y) - (k : ℝ) • b (r, y)
  have hρ₀ : ρ 0 = r := by simp only [ρ, r, zero_smul, add_zero]
  have he : EuclideanSpace.basisFun (Fin k) ℝ i = e :=
    EuclideanSpace.basisFun_apply (Fin k) ℝ i
  have hξ : ⟪x, e⟫ = x i := by
    rw [← he, EuclideanSpace.inner_basisFun_real]
  have hρ : HasDerivAt ρ (x i / r) 0 := by
    have h := (radialLine_norm_derivatives x e (norm_pos_iff.mp hr₀)).1
    simpa only [hξ, ρ, r] using h
  have hJ : HasDerivAt J ((r ^ 2)⁻¹ • D) r :=
    hasDerivAt_inv_smul_radialFlux k hk R (fun t => g (t, y)) hg r hr₀ hrR
  have hJρ : HasDerivAt (fun t => J (ρ t)) ((x i / r) • ((r ^ 2)⁻¹ • D)) 0 :=
    hJ.scomp_of_eq 0 hρ hρ₀.symm
  have heᵢ : e i = 1 := by
    simp [e, EuclideanSpace.single]
  have hcoord : HasDerivAt (fun t : ℝ => (x + t • e) i) 1 0 := by
    have heq (t : ℝ) : (x + t • e) i = x i + t := by
      change x i + t * e i = x i + t
      rw [heᵢ, mul_one]
    simp_rw [heq]
    exact (hasDerivAt_id 0).const_add _
  have h := hcoord.smul hJρ
  have hx₀ : (x + (0 : ℝ) • e) i = x i := by rw [zero_smul, add_zero]
  have hcoef : x i * (x i / r) * (r ^ 2)⁻¹ = x i ^ 2 / r ^ 3 := by
    have hne : r ≠ 0 := hr₀.ne'
    field_simp [hne] <;> ring
  change HasDerivAt (fun t => (x + t • e) i • J (ρ t))
    ((x + (0 : ℝ) • e) i • ((x i / r) • ((r ^ 2)⁻¹ • D)) +
      (1 : ℝ) • J (ρ 0)) 0 at h
  rw [hx₀, hρ₀, one_smul, ← mul_smul, ← mul_smul, hcoef, add_comm] at h
  have hfun :
      (fun t : ℝ => (x + t • e) i • J (ρ t)) =
      fun t : ℝ => (((x, y) + t • (e, (0 : Vec n))).1 i /
          ‖((x, y) + t • (e, (0 : Vec n))).1‖) •
        b (‖((x, y) + t • (e, (0 : Vec n))).1‖, ((x, y) + t • (e, (0 : Vec n))).2) := by
    funext t
    change (x + t • e) i • (ρ t)⁻¹ • b (ρ t, y) =
      ((x + t • e) i / ρ t) • b (ρ t, y + t • 0)
    rw [← mul_smul, div_eq_mul_inv, smul_zero, add_zero]
  change HasDerivAt _ (J r + (x i ^ 2 / r ^ 3) • D) 0
  exact hfun ▸ h

/-- The diagonal derivative expression preserves continuity off the radial axis. -/
theorem continuousOn_radialFlux_coordinate_derivative
    {k n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {U : Set (Vec k × Vec n)} {b g : Vec k × Vec n → V}
    (hb : ContinuousOn b U) (hg : ContinuousOn g U)
    (hU : ∀ p ∈ U, p.1 ≠ 0) (i : Fin k) :
    ContinuousOn (fun p => ‖p.1‖⁻¹ • b p +
      (p.1 i ^ 2 / ‖p.1‖ ^ 3) • (g p - (k : ℝ) • b p)) U := by
  have hr : ContinuousOn (fun p : Vec k × Vec n => ‖p.1‖) U :=
    continuous_fst.norm.continuousOn
  have hx : ContinuousOn (fun p : Vec k × Vec n => p.1 i) U :=
    ((EuclideanSpace.proj i).continuous.comp continuous_fst).continuousOn
  have hne (p : Vec k × Vec n) (hp : p ∈ U) : ‖p.1‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (hU p hp)
  exact ((hr.inv₀ hne).smul hb).add
    (((hx.pow 2).div (hr.pow 3) (fun p hp => pow_ne_zero 3 (hne p hp))).smul
      (hg.sub (continuousOn_const.smul hb)))

/-- Summing the coordinate derivative expressions cancels the primitive. -/
theorem sum_radialFlux_coordinate_derivatives
    {k : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (x : Vec k) (hx : x ≠ 0) (b g : V) :
    (∑ i : Fin k, (‖x‖⁻¹ • b + (x i ^ 2 / ‖x‖ ^ 3) • (g - (k : ℝ) • b))) =
      ‖x‖⁻¹ • g := by
  have hnorm : (∑ i : Fin k, x i ^ 2) = ‖x‖ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs] using
      (PiLp.norm_sq_eq_of_L2 (fun _ : Fin k => ℝ) x).symm
  have hcoeff : ‖x‖ ^ 2 / ‖x‖ ^ 3 = ‖x‖⁻¹ := by
    field_simp [norm_ne_zero_iff.mpr hx]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ, ← Finset.sum_smul, ← Finset.sum_div, hnorm, hcoeff,
    smul_sub, smul_comm (‖x‖⁻¹) (k : ℝ) b]
  abel

end Schauder
