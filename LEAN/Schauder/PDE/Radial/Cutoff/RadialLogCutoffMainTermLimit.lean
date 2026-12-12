import Schauder.Basic
import Schauder.PDE.Radial.Cutoff.LogCutoffTest
import Schauder.PDE.Radial.Cutoff.RadialLogCutoff

namespace Schauder

open Filter MeasureTheory Set
open scoped Topology

/-- The undifferentiated logarithmic cutoff error tends to zero in `L¹`
with respect to product volume. -/
theorem tendsto_integral_norm_radialLogCutoff_main_error
    (k n d : ℕ) (hk : 2 ≤ k) (F : Vec k × Vec n → Vec d)
    (hF : Integrable F volume) :
    Tendsto
      (fun j : ℕ => ∫ p, ‖(1 - radialLogCutoff ((j : ℝ) + 1) ‖p.1‖) • F p‖)
      atTop (𝓝 0) := by
  let i : Fin k := ⟨0, by omega⟩
  letI : Nontrivial (Vec k) :=
    ⟨⟨EuclideanSpace.single i 1, 0, by
      intro h
      have hi := congrArg (fun x : Vec k => x i) h
      simpa using hi⟩⟩
  let axis : Set (Vec k × Vec n) := ({0} : Set (Vec k)) ×ˢ (Set.univ : Set (Vec n))
  have haxis : volume axis = 0 := by
    change (volume.prod volume) (({0} : Set (Vec k)) ×ˢ (Set.univ : Set (Vec n))) = 0
    simp only [Measure.prod_prod, measure_singleton, zero_mul]
  have hoff : ∀ᵐ p ∂(volume : Measure (Vec k × Vec n)), p ∉ axis := by
    apply ae_iff.2
    have hbad : {p : Vec k × Vec n | ¬ (p ∉ axis)} = axis := by
      ext p
      simp only [Set.mem_setOf_eq, not_not]
    rw [hbad]
    exact haxis

  let length : ℕ → ℝ := fun j => (j : ℝ) + 1
  let χ : ℕ → Vec k × Vec n → ℝ := fun j p => radialLogCutoff (length j) ‖p.1‖
  have hpos (j : ℕ) : 0 < length j := by
    dsimp only [length]
    positivity
  have hlength : Tendsto length atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨J, hJ⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj' : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact hJ.trans (hj'.trans (le_add_of_nonneg_right zero_le_one))

  change Tendsto (fun j : ℕ => ∫ p, ‖(1 - χ j p) • F p‖) atTop (𝓝 0)
  have hmeas (j : ℕ) :
      AEStronglyMeasurable (fun p => ‖(1 - χ j p) • F p‖) volume := by
    have hχ : Continuous (χ j) :=
      (radialLogCutoff_properties (length j) (hpos j)).1.continuous.comp
        continuous_fst.norm
    exact (((continuous_const.sub hχ).aestronglyMeasurable).smul
      hF.aestronglyMeasurable).norm
  have hbound (j : ℕ) (p : Vec k × Vec n) : ‖‖(1 - χ j p) • F p‖‖ ≤ ‖F p‖ := by
    have hχ : 0 ≤ χ j p ∧ χ j p ≤ 1 :=
      (radialLogCutoff_properties (length j) (hpos j)).2.2.2 ‖p.1‖
    rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul,
      Real.norm_of_nonneg (sub_nonneg.mpr hχ.2)]
    exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ hχ.1)
  have hlim : ∀ᵐ p ∂(volume : Measure (Vec k × Vec n)),
      Tendsto (fun j : ℕ => ‖(1 - χ j p) • F p‖) atTop (𝓝 0) := by
    filter_upwards [hoff] with p hp
    have hp₁ : p.1 ≠ 0 := by
      intro h
      exact hp ⟨by simpa only [Set.mem_singleton_iff] using h, Set.mem_univ _⟩
    have hone : ∀ᶠ j in atTop, χ j p = 1 :=
      hlength.eventually (radialLogCutoff_eventuallyEq_one (norm_pos_iff.mpr hp₁))
    have herr : (fun j : ℕ => ‖(1 - χ j p) • F p‖) =ᶠ[atTop] fun _ => 0 := by
      filter_upwards [hone] with j hj
      simp only [hj, sub_self, zero_smul, norm_zero]
    exact (tendsto_congr' herr).2 tendsto_const_nhds
  simpa only [integral_zero] using
    (tendsto_integral_filter_of_dominated_convergence
      (F := fun j p => ‖(1 - χ j p) • F p‖) (f := fun _ => (0 : ℝ))
      (fun p => ‖F p‖) (Eventually.of_forall hmeas)
      (Eventually.of_forall fun j => Eventually.of_forall (hbound j))
      hF.norm hlim)

end Schauder
