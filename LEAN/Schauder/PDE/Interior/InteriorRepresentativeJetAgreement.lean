import Schauder.PDE.Interior.InteriorWeakDivergenceSchauder
import Schauder.PDE.Interior.Poisson.InteriorWeakPoissonSchauder
import Mathlib.MeasureTheory.Measure.OpenPos

namespace Schauder

open Filter MeasureTheory Set
open scoped Topology

/-- Continuous representatives that agree almost everywhere agree on every
open subset where both are continuous, as do their first and second derivatives. -/
theorem eqOn_jets_of_ae_eq_on_open_subset {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U V : Set (EuclideanSpace ℝ (Fin d))} {u v : EuclideanSpace ℝ (Fin d) → F}
    (hU : MeasurableSet U) (hV : IsOpen V) (hVU : V ⊆ U)
    (huv : u =ᵐ[volume.restrict U] v) (hu : ContinuousOn u V) (hv : ContinuousOn v V) :
    Set.EqOn u v V ∧
      Set.EqOn (fderiv ℝ u) (fderiv ℝ v) V ∧
      Set.EqOn (fderiv ℝ (fderiv ℝ u)) (fderiv ℝ (fderiv ℝ v)) V := by
  let D := {x ∈ V | u x ≠ v x}
  have hD : IsOpen D := by
    refine isOpen_iff_mem_nhds.mpr ?_
    intro x hx
    have hxV : x ∈ V := hx.1
    have hxne : u x ≠ v x := hx.2
    have hcont := (hu.continuousAt (hV.mem_nhds hxV)).sub
      (hv.continuousAt (hV.mem_nhds hxV))
    have hnonzero : ∀ᶠ z : F in 𝓝 (u x - v x), z ∈ ({0} : Set F)ᶜ :=
      isClosed_singleton.isOpen_compl.mem_nhds
        (by simpa only [mem_compl_iff, mem_singleton_iff] using sub_ne_zero.mpr hxne)
    have hdiff : ∀ᶠ y in 𝓝 x, u y - v y ∈ ({0} : Set F)ᶜ :=
      hcont.eventually hnonzero
    filter_upwards [hV.mem_nhds hxV, hdiff] with y hy hyn
    refine ⟨hy, ?_⟩
    intro heq
    exact hyn (by simp only [heq, sub_self, mem_singleton_iff])
  have hnull : volume ({x | u x ≠ v x} ∩ U) = 0 := by
    have h : (volume.restrict U) {x | u x ≠ v x} = 0 := ae_iff.mp huv
    rwa [Measure.restrict_apply' hU] at h
  have hDnull : volume D = 0 := by
    have hsub : D ⊆ {x | u x ≠ v x} ∩ U :=
      fun _ hx => ⟨hx.2, hVU hx.1⟩
    exact le_antisymm ((measure_mono hsub).trans_eq hnull) zero_le
  have hEq : Set.EqOn u v V := by
    intro x hx
    by_contra hne
    exact (ne_of_gt (hD.measure_pos (μ := volume) ⟨x, hx, hne⟩)) hDnull
  have hFirst : Set.EqOn (fderiv ℝ u) (fderiv ℝ v) V := by
    intro x hx
    have hnear : u =ᶠ[𝓝 x] v := by
      filter_upwards [hV.mem_nhds hx] with y hy
      exact hEq hy
    exact hnear.fderiv_eq (𝕜 := ℝ)
  refine ⟨hEq, hFirst, ?_⟩
  intro x hx
  have hnear : fderiv ℝ u =ᶠ[𝓝 x] fderiv ℝ v := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact hFirst hy
  exact hnear.fderiv_eq (𝕜 := ℝ)

end Schauder
