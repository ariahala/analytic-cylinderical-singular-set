import Schauder.Analyticity.Deduction.SpineTraces.TraceFactorialAnalytic
import Schauder.Analysis.Holder.CylinderHolderBound

/-! # Analyticity of spine limits from tangential cylinder Hölder bounds -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology
open private spine_multilinear_opNorm_le_of_coordinate_bound
  from Schauder.Analyticity.Deduction.SpineTraces.TraceFactorialAnalytic

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem nhdsWithin_radial_neBot {R : ℝ} (hR : 0 < R) :
    (𝓝[Ioo (0 : ℝ) R] 0).NeBot := by
  apply mem_closure_iff_nhdsWithin_neBot.mp
  rw [closure_Ioo hR.ne]
  exact ⟨le_rfl, hR.le⟩

private theorem tendsto_verticalCylinder {R : ℝ} {y : Vec n} (hy : y ∈ ball 0 R) :
    Tendsto (fun r : ℝ => (r, y)) (𝓝[Ioo 0 R] 0) (𝓝[cylinder n R] (0, y)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · exact (continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact ⟨hr, hy⟩

omit [NormedSpace ℝ F] in
/-- Positive cylinder Hölder control gives a single uniform radial limit on
the whole spine ball. At radius `r`, the error is bounded by the same norm
times `r ^ α`. -/
theorem exists_uniform_spineTrace_of_cylHolder {α : ℝ≥0} {R : ℝ} {f : Point n → F}
    (hα : 0 < α) (hR : 0 < R) (hf : cylHolder α R f < ⊤) :
    ∃ t : Vec n → F,
      (∀ y ∈ ball 0 R, has_spine_value R f y (t y)) ∧
      (∀ r ∈ Ioo 0 R, ∀ y ∈ ball 0 R,
        ‖f (r, y) - t y‖ ≤ (cylHolder α R f).toReal * r ^ (α : ℝ)) ∧
      TendstoUniformlyOn (fun r y => f (r, y)) t (𝓝[Ioo 0 R] 0) (ball 0 R) := by
  classical
  have : (𝓝[Ioo (0 : ℝ) R] 0).NeBot := nhdsWithin_radial_neBot hR
  have htrace (y : ball (0 : Vec n) R) := exists_spine_value_of_cylHolder hα hR hf y.property
  choose b hb using htrace
  let t (y : Vec n) := if hy : y ∈ ball 0 R then b ⟨y, hy⟩ else 0
  have ht (y : Vec n) (hy : y ∈ ball 0 R) : has_spine_value R f y (t y) := by
    simpa only [t, dite_eq_left hy] using hb ⟨y, hy⟩
  have hbound (r : ℝ) (hr : r ∈ Ioo 0 R) (y : Vec n) (hy : y ∈ ball 0 R) :
      ‖f (r, y) - t y‖ ≤ (cylHolder α R f).toReal * r ^ (α : ℝ) := by
    have hlim := (ht y hy).comp (tendsto_verticalCylinder hy)
    have halpha : 0 ≤ (α : ℝ) := α.property
    have hmod : ContinuousAt (fun s : ℝ => (cylHolder α R f).toReal * |r - s| ^ (α : ℝ)) 0 :=
      continuous_const.continuousAt.mul
        ((continuous_const.sub continuous_id).abs.continuousAt.rpow_const (Or.inr halpha))
    have hmodlim : Tendsto (fun s : ℝ => (cylHolder α R f).toReal * |r - s| ^ (α : ℝ))
        (𝓝[Ioo 0 R] 0) (𝓝 ((cylHolder α R f).toReal * r ^ (α : ℝ))) := by
      simpa only [sub_zero, abs_of_pos hr.1] using hmod.tendsto.mono_left nhdsWithin_le_nhds
    refine le_of_tendsto_of_tendsto ((tendsto_const_nhds.sub hlim).norm) hmodlim ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [Function.comp_def, jointDist, sub_self, norm_zero, add_zero] using
      norm_sub_le_cylHolder_mul_on hf (p := (r, y)) (q := (s, y)) ⟨hr, hy⟩ ⟨hs, hy⟩
  refine ⟨t, ht, hbound, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have hαreal : 0 < (α : ℝ) := hα
  have hmod : Tendsto (fun r : ℝ => (cylHolder α R f).toReal * r ^ (α : ℝ))
      (𝓝[Ioo 0 R] 0) (𝓝 0) := by
    have hc : ContinuousAt (fun r : ℝ => (cylHolder α R f).toReal * r ^ (α : ℝ)) 0 :=
      continuous_const.continuousAt.mul (continuous_id.continuousAt.rpow_const (Or.inr hαreal.le))
    simpa only [Real.zero_rpow hαreal.ne', mul_zero] using hc.tendsto.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hmod.eventually (gt_mem_nhds hε)] with r hr hsmall y hy
  rw [dist_comm, dist_eq_norm]
  exact (hbound r hr y hy).trans_lt hsmall

/-- The pointwise spine trace of a smooth family has the manuscript's
analyticity when every tangential jet has finite cylinder Hölder norm and
the positive-order jet norms satisfy a uniform factorial estimate. -/
theorem analyticOnNhd_of_tangentialCylHolder_factorial {R C L : ℝ} {α : ℝ≥0}
    {f : Point n → F} {t : Vec n → F} (hR : 0 < R) (hα : 0 < α) (hL : 0 < L)
    (hf : ∀ r ∈ Ioo 0 R, ContDiffOn ℝ ∞ (fun y => f (r, y)) (ball 0 R))
    (ht : ∀ y ∈ ball 0 R, Tendsto (fun r => f (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t y)))
    (hjet : ∀ m : ℕ, cylHolder α R
      (fun p => iteratedFDeriv ℝ m (fun y => f (p.1, y)) p.2) < ⊤)
    (hfac : ∀ m : ℕ, 0 < m → ∀ p ∈ cylinder n R,
      ‖iteratedFDeriv ℝ m (fun y => f (p.1, y)) p.2‖ ≤ C * L ^ m * (m.factorial : ℝ)) :
    AnalyticOnNhd ℝ t (ball 0 R) := by
  classical
  let u (r : ℝ) : Vec n → F := if r ∈ Ioo 0 R then (fun y => f (r, y)) else fun _ => 0
  have hu (r : ℝ) : ContDiffOn ℝ ∞ (u r) (ball 0 R) := by
    by_cases hr : r ∈ Ioo 0 R
    · simpa only [u, ite_eq_left hr] using hf r hr
    · simpa only [u, ite_eq_right hr] using (contDiffOn_const (c := (0 : F)))
  have heq : ∀ᶠ r in 𝓝[Ioo (0 : ℝ) R] 0, u r = fun y => f (r, y) := by
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp only [u, ite_eq_left hr]
  have hlim (m : ℕ) := exists_uniform_spineTrace_of_cylHolder hα hR (hjet m)
  choose g _ _ hg using hlim
  have : (𝓝[Ioo (0 : ℝ) R] 0).NeBot := nhdsWithin_radial_neBot hR
  apply analyticOnNhd_of_locallyUniform_jet_limits_factorial_bound (l := 𝓝[Ioo (0 : ℝ) R] 0)
    (f := u) (g := g) hL hu
  · intro m
    exact ((hg m).congr (heq.mono fun r hr _ _ => by rw [hr])).tendstoLocallyUniformlyOn
  · intro y hy
    refine (ht y hy).congr' ?_
    filter_upwards [heq] with r hr
    rw [hr]
  · intro m hm y hy
    filter_upwards [self_mem_nhdsWithin] with r hr
    simpa only [u, ite_eq_left hr] using hfac m hm (r, y) ⟨hr, hy⟩

omit [CompleteSpace F] in
/-- Coordinate bounds control the entire tangential Fréchet jet, including
its two-point Hölder increments. The loss is at most exponential in the
order and is independent of the radial variable. -/
theorem cylHolder_iteratedFDeriv_le_of_spineCoordinateDeriv {R B : ℝ} {α : ℝ≥0}
    {f : Point n → F} (m : ℕ) (hB : 0 ≤ B)
    (hf : ∀ r ∈ Ioo 0 R, ContDiffOn ℝ ∞ (fun y => f (r, y)) (ball 0 R))
    (hcoord : ∀ j : Fin m → Fin n, cylHolder α R
      (fun p => spineCoordinateDeriv m j (fun y => f (p.1, y)) p.2) ≤ ENNReal.ofReal B) :
    let D (p : Point n) := iteratedFDeriv ℝ m (fun y => f (p.1, y)) p.2
    (∀ p ∈ cylinder n R, ‖D p‖ ≤ (n : ℝ) ^ m * B) ∧
      cylHolder α R D ≤ ENNReal.ofReal (2 * ((n : ℝ) ^ m * B)) := by
  intro D
  let c (j : Fin m → Fin n) (p : Point n) := spineCoordinateDeriv m j (fun y => f (p.1, y)) p.2
  have hD (p : Point n) (hp : p ∈ cylinder n R) (j : Fin m → Fin n) :
      D p (fun i => EuclideanSpace.single (j i) 1) = c j p :=
    iteratedFDeriv_apply_spine_coordinate_vectors isOpen_ball (hf p.1 hp.1) m j hp.2
  have hcSize (p : Point n) (hp : p ∈ cylinder n R) (j : Fin m → Fin n) : ‖c j p‖ ≤ B := by
    apply (ENNReal.ofReal_le_ofReal_iff hB).mp
    have hs : ENNReal.ofReal ‖c j p‖ ≤ cylSup R (c j) :=
      le_iSup (fun q : cylinder n R => ENNReal.ofReal ‖c j q.val‖) ⟨p, hp⟩
    exact hs.trans ((le_self_add : cylSup R (c j) ≤ cylHolder α R (c j)).trans (hcoord j))
  have hcDiff (p : Point n) (hp : p ∈ cylinder n R) (q : Point n) (hq : q ∈ cylinder n R)
      (j : Fin m → Fin n) : ‖c j p - c j q‖ ≤ B * (jointDist p q) ^ (α : ℝ) := by
    have hfinit : cylHolder α R (c j) < ⊤ := (hcoord j).trans_lt ENNReal.ofReal_lt_top
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hcoord j)
    rw [ENNReal.toReal_ofReal hB] at hb
    exact (norm_sub_le_cylHolder_mul_on hfinit hp hq).trans (mul_le_mul_of_nonneg_right hb
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _))
  have hsize (p : Point n) (hp : p ∈ cylinder n R) : ‖D p‖ ≤ (n : ℝ) ^ m * B :=
    spine_multilinear_opNorm_le_of_coordinate_bound (D p) hB fun j => by
      rw [hD p hp j]
      exact hcSize p hp j
  refine ⟨hsize, ?_⟩
  let M : ℝ≥0 := ⟨(n : ℝ) ^ m * B, by positivity⟩
  have hdiff (p : Point n) (hp : p ∈ cylinder n R) (q : Point n) (hq : q ∈ cylinder n R) :
      ‖D p - D q‖ ≤ (M : ℝ) * (jointDist p q) ^ (α : ℝ) := by
    have hpow := Real.rpow_nonneg (add_nonneg (abs_nonneg (p.1-q.1)) (norm_nonneg (p.2-q.2))) (α : ℝ)
    rw [show (M : ℝ) * (jointDist p q) ^ (α : ℝ) =
      (n : ℝ) ^ m * (B * (jointDist p q) ^ (α : ℝ)) from mul_assoc _ _ _]
    apply spine_multilinear_opNorm_le_of_coordinate_bound _ (mul_nonneg hB hpow)
    intro j
    rw [sub_apply, hD p hp j, hD q hq j]
    exact hcDiff p hp q hq j
  have h := cylHolder_le_of_pointwise α R D M M hsize hdiff
  convert h using 1
  rw [← ENNReal.ofReal_coe_nnreal]
  congr 1
  change 2 * ((n : ℝ) ^ m * B) = (n : ℝ) ^ m * B + (n : ℝ) ^ m * B
  exact two_mul _

/-- In the manuscript's ordered coordinate form, one factorial estimate for
the Hölder norms of the tangential derivatives makes the actual trace analytic.
Only finiteness of the order-zero norm is needed. -/
theorem analyticOnNhd_of_spineCoordinateCylHolder_factorial {R C L : ℝ} {α : ℝ≥0}
    {f : Point n → F} {t : Vec n → F} (hR : 0 < R) (hα : 0 < α) (hL : 0 < L)
    (hf : ∀ r ∈ Ioo 0 R, ContDiffOn ℝ ∞ (fun y => f (r, y)) (ball 0 R))
    (ht : ∀ y ∈ ball 0 R, Tendsto (fun r => f (r, y)) (𝓝[Ioo 0 R] 0) (𝓝 (t y)))
    (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m)
    (hcoord : ∀ (m : ℕ) (j : Fin m → Fin n), cylHolder α R
      (fun p => spineCoordinateDeriv m j (fun y => f (p.1, y)) p.2) ≤ ENNReal.ofReal (B m))
    (hfac : ∀ m : ℕ, 0 < m → B m ≤ C * L ^ m * (m.factorial : ℝ)) :
    AnalyticOnNhd ℝ t (ball 0 R) := by
  have hjet (m : ℕ) := cylHolder_iteratedFDeriv_le_of_spineCoordinateDeriv m (hB m) hf (hcoord m)
  have hd : 0 < max 1 (n : ℝ) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  apply analyticOnNhd_of_tangentialCylHolder_factorial (C := C) hR hα (mul_pos hd hL) hf ht
    (fun m => (hjet m).2.trans_lt ENNReal.ofReal_lt_top)
  intro m hm p hp
  calc
    _ ≤ (n : ℝ) ^ m * B m := (hjet m).1 p hp
    _ ≤ (max 1 (n : ℝ)) ^ m * (C * L ^ m * (m.factorial : ℝ)) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_max_right _ _) _) (hfac m hm)
        (hB m) (by positivity)
    _ = _ := by rw [mul_pow]; ring

end Schauder.Analyticity
