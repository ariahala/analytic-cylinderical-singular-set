import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalProjection
import Schauder.Analyticity.Foundations.ModelCone.Varifold

/-!
# Continuity on the smooth locus of an embedded set

The orthogonal projection onto a chart derivative range varies continuously
where the derivative is injective. Continuity of a field on the regular locus
can be tested in the smooth charts defining that locus.
-/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped Topology ContDiff

variable {D N : ℕ} {S : Set (Vec D)}

/-- The inverse-Gram formula for the normal projection gives continuity
of the complementary tangent projection at any injective operator. -/
theorem continuousAt_starProjection_range {B : Vec N →L[ℝ] Vec D}
    (hB : Function.Injective B) :
    ContinuousAt (fun A : Vec N →L[ℝ] Vec D => A.range.starProjection) B := by
  have h := (analyticAt_starProjection_orthogonal_range hB).continuousAt
  have hc : ContinuousAt (fun _ : Vec N →L[ℝ] Vec D => (1 : PlaneMatrix D)) B :=
    continuousAt_const
  have hsub := hc.sub h
  change ContinuousAt (fun A : Vec N →L[ℝ] Vec D => 1 - A.rangeᗮ.starProjection) B at hsub
  simpa only [Submodule.starProjection_orthogonal', sub_sub_cancel] using hsub

/-- Orthogonal projection onto the chart derivative range, in operator norm. -/
theorem continuousOn_chartFDeriv_starProjection (e : OpenPartialHomeomorph (Vec N) S)
    (hs : ContDiffOn ℝ 1 (fun a => (e a).val) e.source)
    (hi : ∀ a ∈ e.source, Function.Injective (fderiv ℝ (fun t => (e t).val) a)) :
    ContinuousOn (fun a => (fderiv ℝ (fun t => (e t).val) a).range.starProjection) e.source := by
  intro p hp
  have hD := (hs.contDiffAt (e.open_source.mem_nhds hp)).continuousAt_fderiv one_ne_zero
  exact ((continuousAt_starProjection_range (hi p hp)).comp hD).continuousWithinAt

/-- The regular locus is relatively open in the ambient set. -/
theorem isOpen_preimage_regularSet (N : ℕ) (S : Set (Vec D)) :
    IsOpen ((Subtype.val : S → Vec D) ⁻¹' regularSet N S) := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨_, e, he, hs, hi⟩ := hp
  exact Filter.mem_of_superset (e.open_target.mem_nhds he)
    fun z hz => ⟨z.property, e, hz, hs, hi⟩

/-- The regular locus of a measurable set is measurable in the ambient space. -/
theorem measurableSet_regularSet (N : ℕ) (hS : MeasurableSet S) :
    MeasurableSet (regularSet N S) := by
  have hsub : regularSet N S ⊆ S := fun _ ⟨hx, _⟩ => hx
  have h := (MeasurableEmbedding.subtype_coe hS).measurableSet_image'
    ((isOpen_preimage_regularSet N S).measurableSet)
  rwa [Subtype.image_preimage_coe, inter_eq_right.mpr hsub] at h

/-- Pullback continuity in the defining smooth charts implies continuity on
the regular locus, even when the ambient set is not closed. -/
theorem continuousOn_regularSet_of_chart {E : Type*} [TopologicalSpace E] {g : Vec D → E}
    (hg : ∀ e : OpenPartialHomeomorph (Vec N) S,
      (∀ m : ℕ, ContDiffOn ℝ m (fun a => (e a).val) e.source) →
      (∀ a ∈ e.source, Function.Injective (fderiv ℝ (fun t => (e t).val) a)) →
      ContinuousOn (fun a => g (e a).val) e.source) :
    ContinuousOn g (regularSet N S) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
  let inclusion (z : regularSet N S) : S := ⟨z.val, z.property.elim fun hz _ => hz⟩
  have hc : Continuous inclusion := continuous_subtype_val.subtype_mk _
  intro z
  obtain ⟨_, e, he, hs, hi⟩ := z.property
  have hChart : ContinuousOn (fun u : S => g u.val) e.target := by
    have h := (hg e hs hi).comp e.continuousOn_symm e.mapsTo_symm
    apply h.congr
    intro u hu
    change g u.val = g (e (e.symm u)).val
    rw [e.right_inv hu]
  have hpoint : ContinuousAt (fun u : S => g u.val) (inclusion z) :=
    hChart.continuousAt (e.open_target.mem_nhds he)
  exact hpoint.comp (hc.continuousAt (x := z))

end Schauder.Analyticity
