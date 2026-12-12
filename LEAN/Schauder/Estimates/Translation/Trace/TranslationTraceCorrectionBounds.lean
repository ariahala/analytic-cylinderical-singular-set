import Schauder.Estimates.Translation.Trace.TraceMollifierSmooth
import Schauder.Estimates.Translation.Trace.TraceLiftWeightedJets
import Schauder.Estimates.Translation.Trace.TraceMollifierWeightedJets
import Schauder.Analysis.Holder.CoordinateArrayBounds
import Schauder.Estimates.Translation.Trace.TraceLiftingIdentities
import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization
import Schauder.Analysis.Holder.CylinderHolderBound

namespace Schauder

open Filter MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_smul_le_of_abs_le_one (c : ℝ) (h : |c| ≤ 1) (u : E) :
    ‖c • u‖ ≤ ‖u‖ := by
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) h

private theorem traceLift_inv_abs_le_one {k : ℕ} (hk : 2 ≤ k) :
    |((k : ℝ) - 1)⁻¹| ≤ 1 := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h : 1 ≤ (k : ℝ) - 1 := by linarith
  rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans h))]
  exact inv_le_one_of_one_le₀ h

private theorem coordDir_fst_abs_le_one (n : ℕ) (i : Fin (n + 1)) :
    |(coordDir n i).1| ≤ 1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [coordDir, radialDir]
  · simp [coordDir, tangentDir]

private theorem norm_traceLift_gradient_expr_le {k : ℕ} (hk : 2 ≤ k)
    (i : Fin (n + 1)) (u v : E) :
    ‖((k : ℝ) - 1)⁻¹ • ((coordDir n i).1 • u + v)‖ ≤ ‖u‖ + ‖v‖ := by
  exact (norm_smul_le_of_abs_le_one _ (traceLift_inv_abs_le_one hk) _).trans
    ((norm_add_le _ _).trans
      (add_le_add (norm_smul_le_of_abs_le_one _ (coordDir_fst_abs_le_one n i) _) le_rfl))

private theorem norm_traceLift_hessian_expr_le {k : ℕ} (hk : 2 ≤ k)
    (i j : Fin (n + 1)) (u v w : E) :
    ‖((k : ℝ) - 1)⁻¹ • ((coordDir n j).1 • u + (coordDir n i).1 • v + w)‖ ≤
      ‖u‖ + ‖v‖ + ‖w‖ := by
  refine (norm_smul_le_of_abs_le_one _ (traceLift_inv_abs_le_one hk) _).trans ?_
  exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (norm_smul_le_of_abs_le_one _ (coordDir_fst_abs_le_one n j) _)
      (norm_smul_le_of_abs_le_one _ (coordDir_fst_abs_le_one n i) _))) le_rfl)

private theorem norm_traceLift_forcing_expr_le {k : ℕ} (hk : 2 ≤ k)
    (u v : E) (w : Fin n → E) :
    ‖((k : ℝ) - 1)⁻¹ • (((k : ℝ) + 1) • u + (v + ∑ i, w i))‖ ≤
      ((k : ℝ) + 1) * ‖u‖ + (‖v‖ + ∑ i, ‖w i‖) := by
  have hkpos : 0 ≤ (k : ℝ) + 1 := by positivity
  refine (norm_smul_le_of_abs_le_one _ (traceLift_inv_abs_le_one hk) _).trans ?_
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hkpos]
  · exact (norm_add_le _ _).trans
      (add_le_add le_rfl (norm_sum_le Finset.univ w))

private theorem radial_rpow_le_one {p : Point n} (hp : p ∈ cylinder n 1) (α : ℝ≥0) :
    p.1 ^ (α : ℝ) ≤ 1 :=
  Real.rpow_le_one hp.1.1.le hp.1.2.le α.coe_nonneg

/-- First and second weighted jet bounds give coordinate bounds for the trace lift. -/
private theorem traceLift_coordinate_pointwise_bounds
    {k : ℕ} (hk : 2 ≤ k) {S : Point n → E} {α M : ℝ≥0}
    (hS : ContDiffOn ℝ 2 S (cylinder n 1))
    (A : Fin (n + 1) → ℝ≥0) (B : Fin (n + 1) → Fin (n + 1) → ℝ≥0) :
    let J₁ (i : Fin (n + 1)) (p : Point n) := p.1 • dirDeriv (coordDir n i) S p
    let J₂ (i j : Fin (n + 1)) (p : Point n) :=
      p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p
    let a := traceLift k S
    let D (i : Fin (n + 1)) := dirDeriv (coordDir n i) a
    let T (i j : Fin (n + 1)) (p : Point n) := p.1 • dirDeriv (coordDir n i) (D j) p
    (∀ p ∈ cylinder n 1, ‖S p‖ ≤ (M : ℝ)) →
    (∀ p q, ‖S p - S q‖ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ)) →
    (∀ i p, p ∈ cylinder n 1 → ‖J₁ i p‖ ≤ (A i : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₁ i p - J₁ i q‖ ≤ (A i : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ i j p, p ∈ cylinder n 1 →
      ‖J₂ i j p‖ ≤ (B i j : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i j p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₂ i j p - J₂ i j q‖ ≤ (B i j : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ i j p, p ∈ cylinder n 1 →
      T i j p = ((k : ℝ) - 1)⁻¹ •
        ((coordDir n j).1 • J₁ i p + (coordDir n i).1 • J₁ j p + J₂ i j p)) →
    (∀ p ∈ cylinder n 1, ‖a p‖ ≤ (M : ℝ)) ∧
    (∀ i p, p ∈ cylinder n 1 → ‖D i p‖ ≤ (1 + (A i : ℝ)) * (M : ℝ)) ∧
    (∀ i p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖D i p - D i q‖ ≤ (1 + (A i : ℝ)) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) ∧
    (∀ i j p, p ∈ cylinder n 1 →
      ‖T i j p‖ ≤ ((A i : ℝ) + (A j : ℝ) + (B i j : ℝ)) * (M : ℝ)) ∧
    (∀ i j p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖T i j p - T i j q‖ ≤ ((A i : ℝ) + (A j : ℝ) + (B i j : ℝ)) *
        ((M : ℝ) * jointDist p q ^ (α : ℝ))) := by
  intro J₁ J₂ a D T hnorm hhold hJ₁ hJ₁diff hJ₂ hJ₂diff hT
  have hU : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  have hD (i : Fin (n + 1)) (p : Point n) (hp : p ∈ cylinder n 1) :
      D i p = ((k : ℝ) - 1)⁻¹ • ((coordDir n i).1 • S p + J₁ i p) :=
    dirDeriv_traceLift k S p (coordDir n i)
      ((hS.contDiffAt (hU.mem_nhds hp)).differentiableAt (by decide))
  have hsmall (p : Point n) (hp : p ∈ cylinder n 1) :
      (M : ℝ) * p.1 ^ (α : ℝ) ≤ (M : ℝ) :=
    mul_le_of_le_one_right M.coe_nonneg (radial_rpow_le_one hp α)
  have hJ₁max (i : Fin (n + 1)) (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖J₁ i p‖ ≤ (A i : ℝ) * (M : ℝ) :=
    (hJ₁ i p hp).trans (mul_le_mul_of_nonneg_left (hsmall p hp) (A i).coe_nonneg)
  have hJ₂max (i j : Fin (n + 1)) (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖J₂ i j p‖ ≤ (B i j : ℝ) * (M : ℝ) :=
    (hJ₂ i j p hp).trans (mul_le_mul_of_nonneg_left (hsmall p hp) (B i j).coe_nonneg)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hr : |p.1| ≤ 1 := by rw [abs_of_pos hp.1.1]; exact hp.1.2.le
    exact (norm_smul_le_of_abs_le_one _ (traceLift_inv_abs_le_one hk) _).trans
      ((norm_smul_le_of_abs_le_one _ hr _).trans (hnorm p hp))
  · intro i p hp
    rw [hD i p hp]
    refine (norm_traceLift_gradient_expr_le hk i _ _).trans ?_
    simpa only [add_mul, one_mul] using add_le_add (hnorm p hp) (hJ₁max i p hp)
  · intro i p q hp hq
    rw [hD i p hp, hD i q hq, ← smul_sub]
    have he : ((coordDir n i).1 • S p + J₁ i p) - ((coordDir n i).1 • S q + J₁ i q) =
        (coordDir n i).1 • (S p - S q) + (J₁ i p - J₁ i q) := by rw [smul_sub]; abel
    rw [he]
    refine (norm_traceLift_gradient_expr_le hk i _ _).trans ?_
    simpa only [add_mul, one_mul] using add_le_add (hhold p q) (hJ₁diff i p q hp hq)
  · intro i j p hp
    rw [hT i j p hp]
    refine (norm_traceLift_hessian_expr_le hk i j _ _ _).trans ?_
    simpa only [add_mul] using add_le_add (add_le_add (hJ₁max i p hp) (hJ₁max j p hp))
      (hJ₂max i j p hp)
  · intro i j p q hp hq
    rw [hT i j p hp, hT i j q hq, ← smul_sub]
    have he :
        ((coordDir n j).1 • J₁ i p + (coordDir n i).1 • J₁ j p + J₂ i j p) -
          ((coordDir n j).1 • J₁ i q + (coordDir n i).1 • J₁ j q + J₂ i j q) =
        (coordDir n j).1 • (J₁ i p - J₁ i q) + (coordDir n i).1 • (J₁ j p - J₁ j q) +
          (J₂ i j p - J₂ i j q) := by simp only [smul_sub]; abel
    rw [he]
    refine (norm_traceLift_hessian_expr_le hk i j _ _ _).trans ?_
    simpa only [add_mul] using add_le_add
      (add_le_add (hJ₁diff i p q hp hq) (hJ₁diff j p q hp hq)) (hJ₂diff i j p q hp hq)


/-- The decay and joint Hölder bounds of the weighted jets control the
forcing after subtraction of the smoothed trace lifting. -/
private theorem traceLift_remainder_bounds
    {k : ℕ} (hk : 2 ≤ k) {f S : Point n → E} {α M : ℝ≥0} (hα : 0 < α)
    (A : Fin (n + 1) → ℝ≥0) (B : Fin (n + 1) → Fin (n + 1) → ℝ≥0) :
    let J₁ (i : Fin (n + 1)) (p : Point n) := p.1 • dirDeriv (coordDir n i) S p
    let J₂ (i j : Fin (n + 1)) (p : Point n) :=
      p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p
    let T (p : Point n) := ((k : ℝ) - 1)⁻¹ •
      (((k : ℝ) + 1) • J₁ 0 p + (J₂ 0 0 p + ∑ i : Fin n, J₂ i.succ i.succ p))
    let K : ℝ≥0 := ((k : ℝ≥0) + 1) * A 0 + (B 0 0 + ∑ i : Fin n, B i.succ i.succ)
    let g (p : Point n) := f p - p.1 • translationOp k (traceLift k S) p
    (∀ p q, ‖S p - S q‖ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ)) →
    (∀ p ∈ cylinder n 1, ‖f p - S p‖ ≤ 2 * (M : ℝ) * p.1 ^ (α : ℝ)) →
    (∀ p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖f p - f q‖ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ)) →
    (∀ i p, p ∈ cylinder n 1 → ‖J₁ i p‖ ≤ (A i : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₁ i p - J₁ i q‖ ≤ (A i : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ i j p, p ∈ cylinder n 1 →
      ‖J₂ i j p‖ ≤ (B i j : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i j p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₂ i j p - J₂ i j q‖ ≤ (B i j : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ p ∈ cylinder n 1, p.1 • translationOp k (traceLift k S) p = S p + T p) →
    (cylHolder α 1 g ≤ ((((2 + K) * M + (2 + K) * M : ℝ≥0)) : ℝ≥0∞)) ∧
    (∀ p ∈ cylinder n 1, ‖g p‖ ≤ ((2 + K : ℝ≥0) : ℝ) * (M : ℝ) * p.1 ^ (α : ℝ)) ∧
    (∀ y : Vec n, has_spine_value 1 g y 0) := by
  intro J₁ J₂ T K g hS hdiff hf hJ₁ hJ₁diff hJ₂ hJ₂diff hformula
  have hsum {w : Fin n → E} {L : ℝ}
      (hw : ∀ i : Fin n, ‖w i‖ ≤ (B i.succ i.succ : ℝ) * L) :
      ∑ i, ‖w i‖ ≤ (∑ i : Fin n, (B i.succ i.succ : ℝ)) * L := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hw i
  have hterm {u v : E} {w : Fin n → E} {L : ℝ}
      (hu : ‖u‖ ≤ (A 0 : ℝ) * L) (hv : ‖v‖ ≤ (B 0 0 : ℝ) * L)
      (hw : ∀ i : Fin n, ‖w i‖ ≤ (B i.succ i.succ : ℝ) * L) :
      ‖((k : ℝ) - 1)⁻¹ • (((k : ℝ) + 1) • u + (v + ∑ i, w i))‖ ≤ (K : ℝ) * L := by
    refine (norm_traceLift_forcing_expr_le hk u v w).trans ?_
    have hkpos : 0 ≤ (k : ℝ) + 1 := by positivity
    have h := add_le_add (mul_le_mul_of_nonneg_left hu hkpos) (add_le_add hv (hsum hw))
    simpa only [K, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_one,
      NNReal.coe_sum, add_mul, mul_assoc] using h
  have hTnorm (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖T p‖ ≤ (K : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ)) :=
    hterm (hJ₁ 0 p hp) (hJ₂ 0 0 p hp) (fun i => hJ₂ i.succ i.succ p hp)
  have hTdiff (p q : Point n) (hp : p ∈ cylinder n 1) (hq : q ∈ cylinder n 1) :
      ‖T p - T q‖ ≤ (K : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ)) := by
    dsimp only [T]
    rw [← smul_sub]
    have he :
        (((k : ℝ) + 1) • J₁ 0 p + (J₂ 0 0 p + ∑ i : Fin n, J₂ i.succ i.succ p)) -
          (((k : ℝ) + 1) • J₁ 0 q + (J₂ 0 0 q + ∑ i : Fin n, J₂ i.succ i.succ q)) =
        ((k : ℝ) + 1) • (J₁ 0 p - J₁ 0 q) +
          ((J₂ 0 0 p - J₂ 0 0 q) + ∑ i : Fin n, (J₂ i.succ i.succ p - J₂ i.succ i.succ q)) := by
      rw [smul_sub, Finset.sum_sub_distrib]
      abel
    rw [he]
    exact hterm (hJ₁diff 0 p q hp hq) (hJ₂diff 0 0 p q hp hq)
      (fun i => hJ₂diff i.succ i.succ p q hp hq)
  have hg (p : Point n) (hp : p ∈ cylinder n 1) : g p = (f p - S p) - T p := by
    dsimp only [g]
    rw [hformula p hp, sub_sub]
  have hdecay (p : Point n) (hp : p ∈ cylinder n 1) :
      ‖g p‖ ≤ ((2 + K : ℝ≥0) : ℝ) * (M : ℝ) * p.1 ^ (α : ℝ) := by
    rw [hg p hp]
    refine (norm_sub_le _ _).trans ?_
    calc
      _ ≤ 2 * (M : ℝ) * p.1 ^ (α : ℝ) + (K : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ)) :=
        add_le_add (hdiff p hp) (hTnorm p hp)
      _ = _ := by push_cast; ring
  have hincrement (p q : Point n) (hp : p ∈ cylinder n 1) (hq : q ∈ cylinder n 1) :
      ‖g p - g q‖ ≤ ((2 + K : ℝ≥0) : ℝ) * (M : ℝ) * jointDist p q ^ (α : ℝ) := by
    rw [hg p hp, hg q hq]
    have he : ((f p - S p) - T p) - ((f q - S q) - T q) =
        ((f p - f q) - (S p - S q)) - (T p - T q) := by abel
    rw [he]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add (norm_sub_le (f p - f q) (S p - S q)) le_rfl).trans ?_
    calc
      _ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ) + (M : ℝ) * jointDist p q ^ (α : ℝ) +
          (K : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ)) :=
        add_le_add (add_le_add (hf p q hp hq) (hS p q)) (hTdiff p q hp hq)
      _ = _ := by push_cast; ring
  refine ⟨?_, hdecay, ?_⟩
  · apply cylHolder_le_of_pointwise α 1 g ((2 + K) * M) ((2 + K) * M)
    · intro p hp
      refine (hdecay p hp).trans ?_
      push_cast
      exact mul_le_of_le_one_right (mul_nonneg (add_nonneg (by norm_num) K.coe_nonneg) M.coe_nonneg)
        (radial_rpow_le_one hp α)
    · intro p hp q hq
      simpa only [NNReal.coe_mul] using hincrement p q hp hq
  · intro y
    have hcont : Continuous (fun p : Point n => p.1 ^ (α : ℝ)) :=
      continuous_fst.rpow_const (fun _ => Or.inr α.coe_nonneg)
    let c : ℝ := ((2 + K : ℝ≥0) : ℝ) * (M : ℝ)
    have hzero : (0 : ℝ) ^ (α : ℝ) = 0 := Real.zero_rpow (by exact_mod_cast hα.ne')
    have hc : Continuous (fun p : Point n => c * p.1 ^ (α : ℝ)) :=
      continuous_const.mul hcont
    have ht : Tendsto (fun p : Point n => c * p.1 ^ (α : ℝ))
        (𝓝[cylinder n 1] (0, y)) (𝓝 (c * (0 : ℝ) ^ (α : ℝ))) :=
      hc.continuousWithinAt
    have hlim : Tendsto (fun p : Point n => c * p.1 ^ (α : ℝ))
        (𝓝[cylinder n 1] (0, y)) (𝓝 0) := by
      simpa only [hzero, mul_zero] using ht
    apply squeeze_zero_norm' _ hlim
    filter_upwards [self_mem_nhdsWithin] with p hp using hdecay p hp


/-- The lift and its PDE remainder inherit the quantitative estimates of the
regularized trace and its two weighted coordinate jets. -/
private theorem traceLift_correction_bounds_of_weighted_jets
    {k : ℕ} (hk : 2 ≤ k) {f S : Point n → E} {α : ℝ≥0} (hα : 0 < α)
    (hf : cylHolder α 1 f < ⊤) (hS : ContDiffOn ℝ 2 S (cylinder n 1))
    (A : Fin (n + 1) → ℝ≥0) (B : Fin (n + 1) → Fin (n + 1) → ℝ≥0) :
    let M := (cylHolder α 1 f).toNNReal
    let J₁ (i : Fin (n + 1)) (p : Point n) := p.1 • dirDeriv (coordDir n i) S p
    let J₂ (i j : Fin (n + 1)) (p : Point n) :=
      p.1 ^ 2 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) S) p
    let a := traceLift k S
    let g (p : Point n) := f p - p.1 • translationOp k a p
    let C₁ : ℝ≥0 := ∑ i, (1 + A i)
    let C₂ : ℝ≥0 := ∑ i, ∑ j, (A i + A j + B i j)
    let K : ℝ≥0 := ((k : ℝ≥0) + 1) * A 0 + (B 0 0 + ∑ i : Fin n, B i.succ i.succ)
    let C : ℝ≥0 := (C₁ + C₁) + (C₂ + C₂)
    let D : ℝ≥0 := (2 + K) + (2 + K)
    (∀ p ∈ cylinder n 1, ‖S p‖ ≤ (M : ℝ)) →
    (∀ p q, ‖S p - S q‖ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ)) →
    (∀ p ∈ cylinder n 1, ‖f p - S p‖ ≤ 2 * (M : ℝ) * p.1 ^ (α : ℝ)) →
    (∀ i p, p ∈ cylinder n 1 → ‖J₁ i p‖ ≤ (A i : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₁ i p - J₁ i q‖ ≤ (A i : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ i j p, p ∈ cylinder n 1 →
      ‖J₂ i j p‖ ≤ (B i j : ℝ) * ((M : ℝ) * p.1 ^ (α : ℝ))) →
    (∀ i j p q, p ∈ cylinder n 1 → q ∈ cylinder n 1 →
      ‖J₂ i j p - J₂ i j q‖ ≤ (B i j : ℝ) * ((M : ℝ) * jointDist p q ^ (α : ℝ))) →
    (∀ i j p, p ∈ cylinder n 1 →
      p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) a) p =
        ((k : ℝ) - 1)⁻¹ •
          ((coordDir n j).1 • J₁ i p + (coordDir n i).1 • J₁ j p + J₂ i j p)) →
    (∀ p ∈ cylinder n 1, p.1 • translationOp k a p =
      S p + ((k : ℝ) - 1)⁻¹ •
        (((k : ℝ) + 1) • J₁ 0 p + (J₂ 0 0 p + ∑ i : Fin n, J₂ i.succ i.succ p))) →
    ContDiffOn ℝ 2 a (cylinder n 1) ∧
    cylSup 1 a ≤ cylHolder α 1 f ∧
    cylHolder α 1 (cylGradient a) + cylHolder α 1 (weightedHessian a) ≤
      (C : ℝ≥0∞) * cylHolder α 1 f ∧
    cylHolder α 1 g ≤ (D : ℝ≥0∞) * cylHolder α 1 f ∧
    (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (D : ℝ) * (M : ℝ) * p.1 ^ (α : ℝ)) ∧
    (∀ y : Vec n, has_spine_value 1 g y 0) := by
  intro M J₁ J₂ a g C₁ C₂ K C D hSnorm hShold hFS hJ₁ hJ₁diff hJ₂ hJ₂diff hsecond hop
  have hM : (M : ℝ≥0∞) = cylHolder α 1 f := ENNReal.coe_toNNReal hf.ne
  have hfhold (p q : Point n) (hp : p ∈ cylinder n 1) (hq : q ∈ cylinder n 1) :
      ‖f p - f q‖ ≤ (M : ℝ) * jointDist p q ^ (α : ℝ) :=
    norm_sub_le_cylHolder_mul_on hf hp hq
  obtain ⟨hanorm, hgrad, hgradDiff, hhess, hhessDiff⟩ :=
    traceLift_coordinate_pointwise_bounds hk hS A B
      hSnorm hShold hJ₁ hJ₁diff hJ₂ hJ₂diff hsecond
  obtain ⟨hgHold, hgDecay, hgSpine⟩ :=
    traceLift_remainder_bounds hk hα A B hShold hFS hfhold hJ₁ hJ₁diff hJ₂ hJ₂diff hop
  have hC₁mul : (∑ i : Fin (n + 1), (1 + A i) * M) = C₁ * M := Finset.sum_mul .. |>.symm
  have hC₂mul : (∑ i : Fin (n + 1), (∑ j : Fin (n + 1), (A i + A j + B i j)) * M) =
      C₂ * M := Finset.sum_mul .. |>.symm
  have hhGrad : cylHolder α 1 (cylGradient a) ≤ (((C₁ + C₁) * M : ℝ≥0) : ℝ≥0∞) := by
    rw [add_mul, ← hC₁mul]
    apply cylHolder_piLp_two_le_of_pointwise α 1 (fun i => dirDeriv (coordDir n i) a)
      (fun i => (1 + A i) * M) (fun i => (1 + A i) * M)
    · intro i p hp
      simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one] using hgrad i p hp
    · intro i p hp q hq
      simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, mul_assoc] using
        hgradDiff i p q hp hq
  let T (i : Fin (n + 1)) (p : Point n) : PiLp 2 (fun _ : Fin (n + 1) => E) :=
    WithLp.toLp 2 (fun j => p.1 • dirDeriv (coordDir n i) (dirDeriv (coordDir n j) a) p)
  have hhHess : cylHolder α 1 (weightedHessian a) ≤ (((C₂ + C₂) * M : ℝ≥0) : ℝ≥0∞) := by
    rw [add_mul, ← hC₂mul]
    apply cylHolder_piLp_two_le_of_pointwise α 1 T
      (fun i => (∑ j, (A i + A j + B i j)) * M) (fun i => (∑ j, (A i + A j + B i j)) * M)
    · intro i p hp
      refine (norm_piLp_two_le_sum _).trans ?_
      push_cast
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hhess i j p hp
    · intro i p hp q hq
      refine (norm_piLp_two_le_sum _).trans ?_
      push_cast
      rw [mul_assoc, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => hhessDiff i j p q hp hq
  refine ⟨?_, ?_, ?_, ?_, ?_, hgSpine⟩
  · exact ((contDiff_fst.contDiffOn.smul hS).const_smul _)
  · rw [← hM]
    refine iSup_le fun p => ?_
    simpa only [ENNReal.ofReal_coe_nnreal] using
      ENNReal.ofReal_le_ofReal (hanorm p p.property)
  · rw [← hM, ← ENNReal.coe_mul]
    change _ ≤ (((((C₁ + C₁) + (C₂ + C₂)) * M) : ℝ≥0) : ℝ≥0∞)
    rw [add_mul, ENNReal.coe_add]
    exact add_le_add hhGrad hhHess
  · rw [← hM, ← ENNReal.coe_mul]
    change _ ≤ (((((2 + K) + (2 + K)) * M) : ℝ≥0) : ℝ≥0∞)
    rw [add_mul]
    exact hgHold
  · intro p hp
    refine (hgDecay p hp).trans ?_
    have hle : ((2 + K : ℝ≥0) : ℝ) ≤ (D : ℝ) := by
      have hNN : (2 + K : ℝ≥0) ≤ D := le_add_of_nonneg_right (zero_le : 0 ≤ 2 + K)
      exact_mod_cast hNN
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle M.coe_nonneg)
      (Real.rpow_nonneg hp.1.1.le _)


/-- A uniform bound is preserved by the normalized trace mollifier. -/
theorem norm_traceMollify_le_of_bound {n d : ℕ}
    (φ : ContDiffBump (0 : Vec n)) {F : Vec n → Vec d} {M : ℝ}
    (hF : ∀ y, ‖F y‖ ≤ M) (p : Point n) : ‖traceMollify φ F p‖ ≤ M := by
  unfold traceMollify
  calc
    _ ≤ ∫ z : Vec n, φ.normed volume z * M := by
      refine norm_integral_le_of_norm_le ((φ.integrable_normed (μ := volume)).mul_const M) ?_
      refine Eventually.of_forall fun z => ?_
      have hφ := φ.nonneg_normed (μ := volume) z
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hφ]
      exact mul_le_mul_of_nonneg_left (hF _) hφ
    _ = M := by rw [integral_mul_const, φ.integral_normed, one_mul]

/-- The lift of the smoothed forcing trace is bounded, has quantitatively
controlled gradient and weighted Hessian, and leaves a Hölder forcing
remainder decaying to zero at the spine. -/
theorem exists_translation_trace_correction_bounds
    (k n : ℕ) (hk : 2 ≤ k) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C D : ℝ≥0, ∀ {d : ℕ} {f : Point n → Vec d}, cylHolder α 1 f < ⊤ →
      ∃ a : Point n → Vec d,
        let g (p : Point n) := f p - p.1 • translationOp k a p
        ContDiffOn ℝ 2 a (cylinder n 1) ∧
        cylSup 1 a ≤ cylHolder α 1 f ∧
        cylHolder α 1 (cylGradient a) + cylHolder α 1 (weightedHessian a) ≤
          (C : ℝ≥0∞) * cylHolder α 1 f ∧
        cylHolder α 1 g ≤ (D : ℝ≥0∞) * cylHolder α 1 f ∧
        (∀ p ∈ cylinder n 1, ‖g p‖ ≤ (D : ℝ) * (cylHolder α 1 f).toReal * p.1 ^ (α : ℝ)) ∧
        (∀ y : Vec n, has_spine_value 1 g y 0) := by
  obtain ⟨A, B, hJets⟩ := exists_traceMollify_weighted_coordinate_bounds n
  let C₁ : ℝ≥0 := ∑ i, (1 + A i)
  let C₂ : ℝ≥0 := ∑ i, ∑ j, (A i + A j + B i j)
  let K : ℝ≥0 := ((k : ℝ≥0) + 1) * A 0 + (B 0 0 + ∑ i : Fin n, B i.succ i.succ)
  refine ⟨(C₁ + C₁) + (C₂ + C₂), (2 + K) + (2 + K), ?_⟩
  intro d f hf
  obtain ⟨G, _, hGnorm, hGhold, hShold, _, _, hFS⟩ :=
    exists_regularized_forcing_trace hα hα₁ hf
  let φ := standardTraceBump n
  let S := traceMollify φ G
  have hS : ContDiffOn ℝ 2 S (cylinder n 1) := by
    have hh := traceMollify_contDiffOn φ le_rfl (hGhold.continuous hα)
    exact (hh.of_le (by norm_num)).mono fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hn (p : Point n) (_ : p ∈ cylinder n 1) :
      ‖S p‖ ≤ (cylHolder α 1 f).toReal :=
    norm_traceMollify_le_of_bound φ hGnorm p
  obtain ⟨hJ₁, hJ₁diff, hJ₂, hJ₂diff⟩ := hJets hα hGhold
  have hU : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  refine ⟨traceLift k S, ?_⟩
  apply traceLift_correction_bounds_of_weighted_jets hk hα hf hS A B
    hn hShold hFS hJ₁ hJ₁diff hJ₂ hJ₂diff
  · intro i j p hp
    exact smul_dirDeriv_dirDeriv_traceLift k S p (coordDir n i) (coordDir n j)
      (hS.contDiffAt (hU.mem_nhds hp))
  · intro p hp
    simpa only [coordDir, Fin.cases_zero, Fin.cases_succ] using
      smul_translationOp_traceLift_of_weightedJets k S p hk hp.1.1
        (hS.contDiffAt (hU.mem_nhds hp))

end Schauder
