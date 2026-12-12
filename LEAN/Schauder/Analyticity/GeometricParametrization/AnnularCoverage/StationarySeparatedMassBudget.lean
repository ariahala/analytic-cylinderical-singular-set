import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryResidualMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySeparatedRestriction

/-! # Excluding an extra support point by the mass of a separated component -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set Topology

variable {D N : ℕ} {M : VarifoldMeasure D} {U W : Set (Vec D)}

/-- Spatial restriction and the spatial marginal commute. -/
theorem weight_restrict_fst (hW : MeasurableSet W) :
    weight (M.restrict (Prod.fst ⁻¹' W)) = (weight M).restrict W :=
  (Measure.restrict_map measurable_fst hW).symm

/-- A support point outside a relatively closed selected part of the support
has a ball of zero selected weight. Openness of `U` provides the ambient ball. -/
theorem exists_weight_restrict_ball_eq_zero_of_isClosed_in_support
    (hU : IsOpen U)
    (hRel : IsClosed ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)))
    {c : Vec D} (hc : c ∈ (weight M).support ∩ U) (hcW : c ∉ W) :
    ∃ δ > 0, (weight M).restrict W (ball c δ) = 0 := by
  obtain ⟨A,hA,hAT⟩ := IsInducing.subtypeVal.isClosed_iff.mp hRel
  let y : ↥((weight M).support ∩ U) := ⟨c,hc⟩
  have hcA : c ∉ A := by
    intro hcA
    have hyW : y ∈ Subtype.val ⁻¹' W := hAT ▸ (show y ∈ Subtype.val ⁻¹' A from hcA)
    exact hcW hyW
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp ((hU.inter hA.isOpen_compl).mem_nhds ⟨hc.2,hcA⟩)
  refine ⟨δ,hδ,?_⟩
  rw [Measure.restrict_apply measurableSet_ball]
  apply measure_mono_null ?_ Measure.measure_compl_support
  intro x hx hxS
  have hxU := hsub hx.1
  let z : ↥((weight M).support ∩ U) := ⟨x,hxS,hxU.1⟩
  have hzA : z ∈ Subtype.val ⁻¹' A := hAT.symm ▸ (show z ∈ Subtype.val ⁻¹' W from hx.2)
  exact hxU.2 hzA

/-- The extra-point exclusion for a relatively clopen graph: the graph's
mass and the Euclidean contribution of an extra residual ball cannot
exceed the total observed mass of the comparison region. -/
theorem IsMultiplicityOneStationary.mem_of_clopen_graph_mass_budget (hM : IsMultiplicityOneStationary N M)
    (hU : IsOpen U) (hW : MeasurableSet W)
    (hRel : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)))
    {c : Vec D} (hc : c ∈ (weight M).support) {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hIn : ball c R ⊆ U) {B : Set (Vec D)} (hB : Bornology.IsBounded B) (hsub : ball c r ⊆ B)
    (hBudget : (weight M).real B < ((weight M).restrict W).real B +
      (volume : Measure (Vec N)).real (ball 0 1) * r ^ N) : c ∈ W := by
  by_contra hcW
  have hcU : c ∈ U := hIn (mem_ball_self (hr.trans hrR))
  obtain ⟨δ,hδ,hzero⟩ := exists_weight_restrict_ball_eq_zero_of_isClosed_in_support hU hRel.isClosed
    ⟨hc,hcU⟩ hcW
  let G := M.restrict (Prod.fst ⁻¹' W)
  let V := M.restrict (Prod.fst ⁻¹' Wᶜ)
  obtain ⟨hG,_,hAdd⟩ : StationaryOn G U ∧ StationaryOn V U ∧ M = V + G :=
    (hM.2.2.stationaryOn U).restrict_fst_split_of_isClopen_in_support hW hRel
  have hWeight : weight G = (weight M).restrict W := weight_restrict_fst hW
  have hzeroG : weight G (ball c δ) = 0 := hWeight.symm ▸ hzero
  have hLower := hM.graph_mass_add_volumeUnitBall_mul_pow_le_real_of_ball_subset hAdd
    (hG.mono hIn) hc hδ hzeroG hr hrR hB hsub
  rw [hWeight] at hLower
  exact (not_lt_of_ge hLower) hBudget

end Schauder.Analyticity

