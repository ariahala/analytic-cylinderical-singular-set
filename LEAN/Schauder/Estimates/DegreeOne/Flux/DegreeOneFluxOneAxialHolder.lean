import Schauder.Estimates.Translation.Forcing.ForcingTraceRegularization
import Schauder.PDE.Radial.Lifting.RadialHolderLift

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section

variable {n d : ℕ}

/-- Average along the segment from the base point to the translated point. -/
def degreeOneFluxOneAxialAverage (F : Vec n → Vec d) (r : ℝ) (ζ y : Vec n) : Vec d :=
  ∫ t in Ioc (0 : ℝ) 1, F (y - (r * t) • ζ)

theorem continuous_degreeOneFluxOneAxialAverage {F : Vec n → Vec d}
    (hF : Continuous F) (r : ℝ) :
    Continuous (fun p : Vec n × Vec n => degreeOneFluxOneAxialAverage F r p.1 p.2) := by
  let g (p : Vec n × Vec n) (t : ℝ) : Vec d := F (p.2 - (r * t) • p.1)
  have hg : ContDiff ℝ 0 (Function.uncurry g) := by
    rw [contDiff_zero]
    change Continuous (fun p : (Vec n × Vec n) × ℝ => F (p.1.2 - (r * p.2) • p.1.1))
    exact hF.comp (by fun_prop)
  rw [← contDiff_zero (𝕜 := ℝ)]
  change ContDiff ℝ 0 (fun p => ∫ t in Ioc (0 : ℝ) 1, g p t)
  apply ContDiff.parametric_integral
  all_goals
    first
    | exact (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))
    | exact Ioc_subset_Icc_self
    | rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    | exact hg

private theorem integrableOn_axial_average_integrand {F : Vec n → Vec d}
    (hF : Continuous F) (r : ℝ) (ζ y : Vec n) :
    IntegrableOn (fun t : ℝ => F (y - (r * t) • ζ)) (Ioc (0 : ℝ) 1) := by
  have hc : Continuous (fun t : ℝ => F (y - (r * t) • ζ)) := hF.comp (by fun_prop)
  exact (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private theorem norm_interval_average_le {f : ℝ → Vec d} {C : ℝ}
    (h : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ C) :
    ‖∫ t in Ioc (0 : ℝ) 1, f t‖ ≤ C := by
  have hmass : (volume : Measure ℝ) (Ioc (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_one]
  have : IsFiniteMeasure ((volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, hmass]; exact ENNReal.one_lt_top⟩
  calc
    _ ≤ ∫ _ : ℝ in Ioc (0 : ℝ) 1, C :=
      norm_integral_le_of_norm_le (integrable_const C)
        ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall h))
    _ = C := by rw [integral_const, measureReal_def, Measure.restrict_apply_univ, hmass,
      ENNReal.toReal_one, one_smul]

/-- The tangential flux column before odd reflection across the spine. -/
def degreeOneFluxOneAxialColumn (F : Vec n → Vec d) (r : ℝ) (j : Fin n) (y : Vec n) :
    Vec d :=
  ∫ ζ : Vec n, (((standardTraceBump n).normed volume ζ) * ζ j) •
    degreeOneFluxOneAxialAverage F r ζ y

theorem integrable_degreeOneFluxOneAxialColumn_integrand {F : Vec n → Vec d}
    (hF : Continuous F) (r : ℝ) (j : Fin n) (y : Vec n) :
    Integrable (fun ζ : Vec n => (((standardTraceBump n).normed volume ζ) * ζ j) •
      degreeOneFluxOneAxialAverage F r ζ y) := by
  let η := standardTraceBump n
  have harg : Continuous (fun ζ : Vec n => (ζ, y)) := by fun_prop
  have hc : Continuous (fun ζ : Vec n => degreeOneFluxOneAxialAverage F r ζ y) := by
    change Continuous ((fun p : Vec n × Vec n => degreeOneFluxOneAxialAverage F r p.1 p.2) ∘
      fun ζ : Vec n => (ζ, y))
    exact (continuous_degreeOneFluxOneAxialAverage hF r).comp harg
  have hj : Continuous (fun ζ : Vec n => ζ j) := by fun_prop
  simp only [mul_smul]
  exact (η.continuous_normed.smul (hj.smul hc)).integrable_of_hasCompactSupport
    η.hasCompactSupport_normed.smul_right

private theorem norm_axial_kernel_integral_le {G : Vec n → Vec d} (j : Fin n) {M : ℝ}
    (hG : ∀ ζ : Vec n, ‖ζ‖ ≤ 1 → ‖G ζ‖ ≤ M) :
    ‖∫ ζ : Vec n, (((standardTraceBump n).normed volume ζ) * ζ j) • G ζ‖ ≤ M := by
  let η := standardTraceBump n
  calc
    _ ≤ ∫ ζ : Vec n, η.normed volume ζ * M := by
      refine norm_integral_le_of_norm_le (η.integrable_normed.mul_const M) ?_
      refine Eventually.of_forall fun ζ => ?_
      by_cases hζ : ζ ∈ Function.support (η.normed volume)
      · have hzmem := hζ
        rw [η.support_normed_eq] at hzmem
        have hz : ‖ζ‖ ≤ 1 := by
          have : ‖ζ‖ < η.rOut := by
            simpa only [Metric.mem_ball, dist_zero_right] using hzmem
          exact this.le
        have hj : |ζ j| ≤ 1 :=
          (by simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le ζ j : |ζ j| ≤ ‖ζ‖).trans hz
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (η.nonneg_normed ζ), mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (η.nonneg_normed ζ)
        calc
          _ ≤ 1 * ‖G ζ‖ := mul_le_mul_of_nonneg_right hj (norm_nonneg _)
          _ ≤ M := by simpa only [one_mul] using hG ζ hz
      · have hzero : η.normed volume ζ = 0 := by
          simpa only [Function.mem_support, not_not] using hζ
        change ‖(η.normed volume ζ * ζ j) • G ζ‖ ≤ _
        simp only [hzero, zero_mul, zero_smul, norm_zero, le_refl]
    _ = M := by rw [integral_mul_const, η.integral_normed, one_mul]

variable {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1)
variable (F : Ioo (0 : ℝ) 1 → Vec n → Vec d)
variable (hsize : ∀ r y, ‖F r y‖ ≤ (K : ℝ) * r.1 ^ (α : ℝ))
variable (hdiff : ∀ r s y w,
  ‖F r y - F s w‖ ≤ (K : ℝ) * (|r.1 - s.1| + ‖y - w‖) ^ (α : ℝ))

include hα hdiff in
theorem continuous_degreeOneFluxOneAxial_forcing_slice (r : Ioo (0 : ℝ) 1) :
    Continuous (F r) := by
  have hh : HolderWith K α (F r) := by
    intro y w
    simp only [edist_nndist]
    rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm, sub_self,
      abs_zero, zero_add] using hdiff r r y w
  exact hh.continuous hα

include hsize in
private theorem norm_axial_column_le (r : Ioo (0 : ℝ) 1) (j : Fin n) (y : Vec n) :
    ‖degreeOneFluxOneAxialColumn (F r) r.1 j y‖ ≤ (K : ℝ) * r.1 ^ (α : ℝ) := by
  refine norm_axial_kernel_integral_le j fun ζ _ => ?_
  exact norm_interval_average_le fun t _ => hsize r (y - (r.1 * t) • ζ)

private theorem rpow_two_mul_le {α : ℝ} (hα : α ≤ 1) {x : ℝ} (hx : 0 ≤ x) :
    (2 * x) ^ α ≤ 2 * x ^ α := by
  have htwo : (2 : ℝ) ^ α ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hα
  rw [Real.mul_rpow (by norm_num) hx]
  exact mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg hx _)

include hα hα₁ hdiff in
private theorem norm_axial_column_sub_le (r s : Ioo (0 : ℝ) 1) (j : Fin n) (y w : Vec n) :
    ‖degreeOneFluxOneAxialColumn (F r) r.1 j y - degreeOneFluxOneAxialColumn (F s) s.1 j w‖ ≤
      (2 * (K : ℝ)) * (|r.1 - s.1| + ‖y - w‖) ^ (α : ℝ) := by
  have hFr := continuous_degreeOneFluxOneAxial_forcing_slice hα F hdiff r
  have hFs := continuous_degreeOneFluxOneAxial_forcing_slice hα F hdiff s
  unfold degreeOneFluxOneAxialColumn
  rw [← integral_sub (integrable_degreeOneFluxOneAxialColumn_integrand hFr r.1 j y)
    (integrable_degreeOneFluxOneAxialColumn_integrand hFs s.1 j w)]
  simp only [← smul_sub]
  refine norm_axial_kernel_integral_le j fun ζ hζ => ?_
  unfold degreeOneFluxOneAxialAverage
  rw [← integral_sub (integrableOn_axial_average_integrand hFr r.1 ζ y)
    (integrableOn_axial_average_integrand hFs s.1 ζ w)]
  apply norm_interval_average_le
  intro t ht
  have heq : y - (r.1 * t) • ζ - (w - (s.1 * t) • ζ) =
      (y - w) - ((r.1 - s.1) * t) • ζ := by
    rw [sub_mul, sub_smul]
    abel
  have hnorm : ‖y - (r.1 * t) • ζ - (w - (s.1 * t) • ζ)‖ ≤ ‖y - w‖ + |r.1 - s.1| := by
    rw [heq]
    apply (norm_sub_le _ _).trans
    refine add_le_add le_rfl ?_
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1.le, mul_assoc]
    exact mul_le_of_le_one_right (abs_nonneg _) ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hζ)
  have hshift : |r.1 - s.1| + ‖y - (r.1 * t) • ζ - (w - (s.1 * t) • ζ)‖ ≤
      2 * (|r.1 - s.1| + ‖y - w‖) := by linarith only [hnorm, norm_nonneg (y - w)]
  have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  calc
    _ ≤ (K : ℝ) * (|r.1 - s.1| + ‖y - (r.1 * t) • ζ - (w - (s.1 * t) • ζ)‖) ^ (α : ℝ) :=
      hdiff r s _ _
    _ ≤ (K : ℝ) * (2 * (|r.1 - s.1| + ‖y - w‖)) ^ (α : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hshift α.coe_nonneg)
        K.coe_nonneg
    _ ≤ (K : ℝ) * (2 * (|r.1 - s.1| + ‖y - w‖) ^ (α : ℝ)) :=
      mul_le_mul_of_nonneg_left (rpow_two_mul_le hα1' (by positivity)) K.coe_nonneg
    _ = _ := by ring

private def unsignedAxial (F : Ioo (0 : ℝ) 1 → Vec n → Vec d) (j : Fin n)
    (r : ℝ) (y : Vec n) : Vec d :=
  if h : r ∈ Ioo (0 : ℝ) 1 then degreeOneFluxOneAxialColumn (F ⟨r, h⟩) r j y else 0

/-- Odd extension of a tangential flux column for the one-dimensional lift. -/
def degreeOneFluxOneAxial (F : Ioo (0 : ℝ) 1 → Vec n → Vec d) (j : Fin n)
    (p : Point n) : Vec d :=
  (p.1 / |p.1|) • unsignedAxial F j |p.1| p.2

theorem degreeOneFluxOneAxial_apply_pos_radius (F : Ioo (0 : ℝ) 1 → Vec n → Vec d)
    (j : Fin n) (p : Point n) (h : |p.1| ∈ Ioo (0 : ℝ) 1) :
    degreeOneFluxOneAxial F j p =
      (p.1 / |p.1|) • degreeOneFluxOneAxialColumn (F ⟨|p.1|, h⟩) |p.1| j p.2 := by
  simp [degreeOneFluxOneAxial, unsignedAxial, h]

@[simp] theorem degreeOneFluxOneAxial_at_spine (F : Ioo (0 : ℝ) 1 → Vec n → Vec d)
    (j : Fin n) (y : Vec n) : degreeOneFluxOneAxial F j (0, y) = 0 := by
  simp [degreeOneFluxOneAxial]

include hsize in
private theorem norm_unsignedAxial_le (j : Fin n) {r : ℝ} (hr : 0 ≤ r) (y : Vec n) :
    ‖unsignedAxial F j r y‖ ≤ (K : ℝ) * r ^ (α : ℝ) := by
  by_cases h : r ∈ Ioo (0 : ℝ) 1
  · simpa only [unsignedAxial, dite_eq_left h] using norm_axial_column_le F hsize ⟨r, h⟩ j y
  · simp only [unsignedAxial, dite_eq_right h, norm_zero]
    exact mul_nonneg K.coe_nonneg (Real.rpow_nonneg hr _)

include hα hα₁ hsize hdiff in
private theorem norm_unsignedAxial_sub_le (j : Fin n) (r : ℝ) (hr : r ∈ Ico 0 1)
    (s : ℝ) (hs : s ∈ Ico 0 1) (y w : Vec n) :
    ‖unsignedAxial F j r y - unsignedAxial F j s w‖ ≤
      (2 * (K : ℝ)) * (|r - s| + ‖y - w‖) ^ (α : ℝ) := by
  have hK : (K : ℝ) ≤ 2 * (K : ℝ) := by linarith only [K.coe_nonneg]
  by_cases hr0 : r = 0
  · subst r
    have hzero : ¬ (0 : ℝ) ∈ Ioo 0 1 := by simp
    simp only [unsignedAxial, dite_eq_right hzero, zero_sub, norm_neg, abs_neg, abs_of_nonneg hs.1]
    exact (norm_unsignedAxial_le F hsize j hs.1 w).trans (mul_le_mul hK
      (Real.rpow_le_rpow hs.1 (le_add_of_nonneg_right (norm_nonneg _)) α.coe_nonneg)
      (Real.rpow_nonneg hs.1 _) (by positivity))
  by_cases hs0 : s = 0
  · subst s
    have hzero : ¬ (0 : ℝ) ∈ Ioo 0 1 := by simp
    simp only [unsignedAxial, dite_eq_right hzero, sub_zero, abs_of_nonneg hr.1]
    exact (norm_unsignedAxial_le F hsize j hr.1 y).trans (mul_le_mul hK
      (Real.rpow_le_rpow hr.1 (le_add_of_nonneg_right (norm_nonneg _)) α.coe_nonneg)
      (Real.rpow_nonneg hr.1 _) (by positivity))
  have hR : r ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hr.1 (Ne.symm hr0), hr.2⟩
  have hS : s ∈ Ioo 0 1 := ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0), hs.2⟩
  simpa only [unsignedAxial, dite_eq_left hR, dite_eq_left hS] using
    norm_axial_column_sub_le hα hα₁ F hdiff ⟨r, hR⟩ ⟨s, hS⟩ j y w

include hα hα₁ hsize hdiff in
theorem degreeOneFluxOneAxial_holder_bound (j : Fin n) :
    HolderOnWith (12 * K) α (degreeOneFluxOneAxial F j) (doubledUnit n : Set (Point n)) ∧
    ∀ p ∈ (doubledUnit n : Set (Point n)), ‖degreeOneFluxOneAxial F j p‖ ≤
      ((12 * K : ℝ≥0) : ℝ) := by
  have hrad {p : Point n} (hp : p ∈ (doubledUnit n : Set (Point n))) :
      |p.1| < 1 := abs_lt.mpr hp.1
  constructor
  · intro p hp q hq
    simp only [edist_nndist]
    rw [← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg, ← ENNReal.coe_mul,
      ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
    simp only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist]
    let L := ContinuousLinearMap.id ℝ ℝ
    have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hzero (y : Vec n) (_ : y ∈ (Set.univ : Set (Vec n))) :
        unsignedAxial F j 0 y = 0 := by simp [unsignedAxial]
    have hb (r : ℝ) (hr : r ∈ Ico 0 1) (s : ℝ) (hs : s ∈ Ico 0 1)
        (y : Vec n) (_ : y ∈ (Set.univ : Set (Vec n))) (w : Vec n) (_ : w ∈ Set.univ) :=
      norm_unsignedAxial_sub_le hα hα₁ F hsize hdiff j r hr s hs y w
    have hp' : ‖p.1‖ < 1 := by simpa only [Real.norm_eq_abs] using hrad hp
    have hq' : ‖q.1‖ < 1 := by simpa only [Real.norm_eq_abs] using hrad hq
    have hα1' : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    have hbase := radial_holder_lift zero_lt_one (mul_nonneg (by norm_num) K.coe_nonneg) α.coe_nonneg hα1'
      (unsignedAxial F j) hzero hb L hL p.1 q.1 hp' hq'
      p.2 q.2 (Set.mem_univ _) (Set.mem_univ _)
    simp only [L, ContinuousLinearMap.id_apply, Real.norm_eq_abs] at hbase
    have hd : |p.1 - q.1| + ‖p.2 - q.2‖ ≤ 2 * dist p q := by
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      linarith only [le_max_left |p.1 - q.1| ‖p.2 - q.2‖,
        le_max_right |p.1 - q.1| ‖p.2 - q.2‖]
    rw [dist_eq_norm] at ⊢
    calc
      _ ≤ 3 * (2 * (K : ℝ)) * (|p.1 - q.1| + ‖p.2 - q.2‖) ^ (α : ℝ) := hbase
      _ ≤ 3 * (2 * (K : ℝ)) * (2 * ‖p - q‖) ^ (α : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact Real.rpow_le_rpow (by positivity) (by simpa only [dist_eq_norm] using hd)
          α.coe_nonneg
      _ ≤ (↑(12 * K) : ℝ) * ‖p - q‖ ^ (α : ℝ) := by
        calc
          _ ≤ 3 * (2 * (K : ℝ)) * (2 * ‖p - q‖ ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left (rpow_two_mul_le hα1' (norm_nonneg _)) (by positivity)
          _ = _ := by push_cast; ring
  · intro p hp
    have hsign : |p.1 / (|p.1|)| ≤ 1 := by
      rw [abs_div, abs_abs]
      exact div_self_le_one _
    have hpow : |p.1| ^ (α : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow (abs_nonneg p.1)
        (hrad hp).le α.coe_nonneg
    unfold degreeOneFluxOneAxial
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ 1 * ‖unsignedAxial F j |p.1| p.2‖ :=
        mul_le_mul_of_nonneg_right hsign (norm_nonneg _)
      _ ≤ (K : ℝ) * |p.1| ^ (α : ℝ) := by
        simpa only [one_mul] using norm_unsignedAxial_le F hsize j (abs_nonneg p.1) p.2
      _ ≤ (K : ℝ) := mul_le_of_le_one_right K.coe_nonneg hpow
      _ ≤ (↑(12 * K) : ℝ) := by push_cast; linarith only [K.coe_nonneg]

end

end Schauder
