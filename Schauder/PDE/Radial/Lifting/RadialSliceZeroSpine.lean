import Schauder.Basic

namespace Schauder

open Set Filter MeasureTheory
open scoped Topology Interval

/-- The zero-spine extension is continuous on any closed radial slice
strictly inside the unit cylinder. -/
theorem continuousOn_radialSlice_zeroSpine {n d : ℕ} (g : Point n → Vec d)
    (hg : ContinuousOn g (cylinder n 1)) (y : Vec n)
    (hy : y ∈ Metric.ball (0 : Vec n) 1) (hspine : has_spine_value 1 g y 0)
    (R : ℝ) (hR : R < 1) :
    ContinuousOn (fun r : ℝ => if r = 0 then 0 else g (r, y)) (Icc 0 R) := by
  let G : ℝ → Vec d := fun r => if r = 0 then 0 else g (r, y)
  let γ : ℝ → Point n := fun r => (r, y)
  have hγ : Continuous γ := continuous_id.prodMk continuous_const
  have hopen : IsOpen (cylinder n 1) := isOpen_Ioo.prod Metric.isOpen_ball
  intro r hr
  change ContinuousWithinAt G (Icc 0 R) r
  by_cases hr₀ : r = 0
  · subst r
    apply continuousWithinAt_sdiff_self.mp
    let l : Filter ℝ := 𝓝[Icc 0 R \ {(0 : ℝ)}] 0
    have hgood : ∀ᶠ t in l, 0 < t ∧ t < 1 := by
      filter_upwards [show ∀ᶠ t in l, t ∈ Icc 0 R \ {(0 : ℝ)} from
          self_mem_nhdsWithin] with t ht
      exact ⟨lt_of_le_of_ne ht.1.1 (fun he => ht.2 (mem_singleton_iff.mpr he.symm)),
        ht.1.2.trans_lt hR⟩
    have hline : Tendsto γ l (𝓝[cylinder n 1] (0, y)) := by
      refine tendsto_inf.mpr ⟨?_, tendsto_principal.mpr ?_⟩
      · exact hγ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [hgood] with t ht
        exact ⟨ht, hy⟩
    have hlim : Tendsto (g ∘ γ) l (𝓝 (0 : Vec d)) := hspine.comp hline
    have heq : (g ∘ γ) =ᶠ[l] G := by
      filter_upwards [hgood] with t ht
      exact (if_neg ht.1.ne').symm
    simpa only [ContinuousWithinAt, G, if_pos rfl] using hlim.congr' heq
  · have hrpos : 0 < r := lt_of_le_of_ne hr.1 (Ne.symm hr₀)
    have hp : γ r ∈ cylinder n 1 := ⟨⟨hrpos, hr.2.trans_lt hR⟩, hy⟩
    have hcont : ContinuousAt (g ∘ γ) r :=
      ((hg (γ r) hp).continuousAt (hopen.mem_nhds hp)).comp hγ.continuousAt
    have heq : G =ᶠ[𝓝 r] g ∘ γ := by
      filter_upwards [Ioi_mem_nhds hrpos] with t ht
      exact if_neg (ne_of_gt ht)
    exact (hcont.congr heq.symm).continuousWithinAt

/-- Replacing the raw spine value by zero leaves the positive-scale primitive
unchanged. -/
theorem radialFlux_primitive_eq_zeroSpine {n d : ℕ} (g : Point n → Vec d)
    (k : ℕ) (y : Vec n) {r : ℝ} (hr : 0 < r) :
    (∫ s in (0 : ℝ)..1, s ^ (k - 2) •
      (if s * r = 0 then (0 : Vec d) else g (s * r, y))) =
      ∫ s in (0 : ℝ)..1, s ^ (k - 2) • g (s * r, y) := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro s hs
  simp only [ite_eq_right (mul_pos hs.1 hr).ne']

end Schauder
