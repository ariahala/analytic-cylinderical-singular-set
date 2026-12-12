import Schauder.PDE.Radial.Coordinates.FlatCartesianChart

namespace Schauder

open MeasureTheory Filter Set

/-- A bounded, continuous function off the radial spine is measurable
and bounded almost everywhere on the full flat unit ball. -/
theorem flatRadialSpine_aestronglyMeasurable_and_bound
    {k n d : ℕ} (hk : 2 ≤ k) (u : Vec (k + n) → Vec d) (M : ℝ) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let S : Set (Vec (k + n)) := {x | (L x).1 = 0}
    ContinuousOn u (B \ S) →
      (∀ x ∈ B \ S, ‖u x‖ ≤ M) →
      AEStronglyMeasurable u (volume.restrict B) ∧
        (∀ᵐ x ∂volume.restrict B, ‖u x‖ ≤ M) := by
  intro L B S hu hM
  let i : Fin k := ⟨0, by omega⟩
  letI : Nontrivial (Vec k) :=
    ⟨⟨EuclideanSpace.single i 1, 0, by
      intro h
      have hi := congrArg (fun z : Vec k => z i) h
      simpa using hi⟩⟩
  let Z : Set (Vec k × Vec n) := ({0} : Set (Vec k)) ×ˢ univ
  have hZ : MeasurableSet Z := (measurableSet_singleton 0).prod MeasurableSet.univ
  have hzero : volume Z = 0 := by
    change (volume.prod volume) (({0} : Set (Vec k)) ×ˢ (univ : Set (Vec n))) = 0
    simp only [Measure.prod_prod, measure_singleton, zero_mul]
  have hpre : L ⁻¹' Z = S := by
    ext x
    change ((L x).1 ∈ ({0} : Set (Vec k)) ∧ (L x).2 ∈ univ) ↔ (L x).1 = 0
    simp only [mem_singleton_iff, mem_univ, and_true]
  have hL : MeasurePreserving L := (finAddEquivProd_volume_and_norm k n).1
  have hSnull : volume S = 0 := by
    rw [← hpre, ← Measure.map_apply hL.measurable hZ, hL.map_eq]
    exact hzero
  have hoff : ∀ᵐ x ∂(volume : Measure (Vec (k + n))), x ∉ S := by
    apply ae_iff.2
    simpa only [not_not, ofPred_mem_eq] using hSnull
  have hset : B \ S =ᵐ[(volume : Measure (Vec (k + n)))] B := by
    filter_upwards [hoff] with x hx
    simp [Set.mem_sdiff, hx]
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hΩ : MeasurableSet (B \ S) := hB.diff (hpre ▸ hL.measurable hZ)
  refine ⟨?_, ?_⟩
  · rw [← Measure.restrict_congr_set hset]
    exact hu.aestronglyMeasurable hΩ
  · filter_upwards [ae_restrict_mem hB, ae_restrict_of_ae hoff] with x hxB hxS
    exact hM x ⟨hxB, hxS⟩

end Schauder
