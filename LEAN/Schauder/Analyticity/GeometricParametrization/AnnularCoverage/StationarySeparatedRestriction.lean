import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryLocalBallMassMonotonicity
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! # Stationarity of a component separated in the relative support -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set Topology
open scoped ContDiff

variable {D : ℕ} {M : VarifoldMeasure D} {U W : Set (Vec D)}

/-- The restriction to a measurable part of the spatial support that is
relatively clopen inside `U` remains stationary on all of `U`. A smooth
cutoff separates the two support parts on each compact test support. -/
theorem StationaryOn.restrict_fst_of_isClopen_in_support (hM : StationaryOn M U)
    (hW : MeasurableSet W)
    (hRel : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U))) :
    StationaryOn (M.restrict (Prod.fst ⁻¹' W)) U := by
  classical
  intro X hX hc hs
  let S := (weight M).support
  let T : Set ↥(S ∩ U) := Subtype.val ⁻¹' W
  obtain ⟨A,hA,hAT⟩ := IsInducing.subtypeVal.isClosed_iff.mp (show IsClosed T from hRel.isClosed)
  obtain ⟨B,hB,hBT⟩ := IsInducing.subtypeVal.isClosed_iff.mp (show IsClosed Tᶜ from hRel.compl.isClosed)
  let K := tsupport X ∩ (S ∩ A)
  have hK : IsCompact K := hc.isCompact.inter_right ((weight M).isClosed_support.inter hA)
  have hKB : K ⊆ Bᶜ := by
    intro x hx hxB
    let y : ↥(S ∩ U) := ⟨x,hx.2.1,hs hx.1⟩
    have hyA : y ∈ T := hAT ▸ (show y ∈ Subtype.val ⁻¹' A from hx.2.2)
    have hyB : y ∈ Tᶜ := hBT ▸ (show y ∈ Subtype.val ⁻¹' B from hxB)
    exact hyB hyA
  obtain ⟨χ,hχ,_,hχ₁,_,hχs⟩ := hK.exists_contDiff_cutoff_eventuallyEq_one hB.isOpen_compl hKB
  let Y : Vec D → Vec D := fun x => χ x • X x
  have hYs : tsupport Y ⊆ tsupport X := tsupport_smul_subset_right χ X
  have hYsχ : tsupport Y ⊆ tsupport χ := tsupport_smul_subset_left χ X
  have hY : ContDiff ℝ 1 Y := (hχ.of_le (by simp)).smul hX
  have hYc : HasCompactSupport Y := hc.of_isClosed_subset (isClosed_tsupport _) hYs
  let Q : Set (Vec D × PlaneMatrix D) := Prod.fst ⁻¹' W
  let f (z : Vec D × PlaneMatrix D) :=
    LinearMap.trace ℝ (Vec D) (((fderiv ℝ X z.1).comp z.2).toLinearMap)
  let g (z : Vec D × PlaneMatrix D) :=
    LinearMap.trace ℝ (Vec D) (((fderiv ℝ Y z.1).comp z.2).toLinearMap)
  have hf : Integrable f M := (hM X hX hc hs).1
  have hg : (∫ z, g z ∂M) = 0 := (hM Y hY hYc (hYs.trans hs)).2
  have hAE : ∀ᵐ z ∂M, z.1 ∈ S :=
    ae_of_ae_map measurable_fst.aemeasurable (show S ∈ ae (weight M) from Measure.support_mem_ae)
  have heq : g =ᵐ[M] Q.indicator f := by
    filter_upwards [hAE] with z hzS
    by_cases hzX : z.1 ∈ tsupport X
    · let y : ↥(S ∩ U) := ⟨z.1,hzS,hs hzX⟩
      by_cases hzW : z.1 ∈ W
      · have hyA : z.1 ∈ A := show y ∈ Subtype.val ⁻¹' A from hAT.symm ▸ (show y ∈ T from hzW)
        have hNear : Y =ᶠ[𝓝 z.1] X :=
          (hχ₁ z.1 ⟨hzX,hzS,hyA⟩).mono fun x hx => by simp only [Y, hx, one_smul]
        rw [indicator_of_mem (show z ∈ Q from hzW)]
        simp only [g, f, hNear.fderiv_eq (𝕜 := ℝ)]
      · have hyB : z.1 ∈ B := show y ∈ Subtype.val ⁻¹' B from hBT.symm ▸ (show y ∈ Tᶜ from hzW)
        have hzY : z.1 ∉ tsupport Y := fun hz => (hχs (hYsχ hz)) hyB
        rw [indicator_of_notMem (show z ∉ Q from hzW)]
        simp only [g, fderiv_of_notMem_tsupport ℝ hzY, ContinuousLinearMap.zero_comp,
          ContinuousLinearMap.toLinearMap_zero, map_zero]
    · have hYzero : fderiv ℝ Y z.1 = 0 := fderiv_of_notMem_tsupport ℝ (fun hz => hzX (hYs hz))
      by_cases hzQ : z ∈ Q
      · rw [indicator_of_mem hzQ]
        simp only [g, f, hYzero, fderiv_of_notMem_tsupport ℝ hzX]
      · rw [indicator_of_notMem hzQ]
        simp only [g, hYzero, ContinuousLinearMap.zero_comp, ContinuousLinearMap.toLinearMap_zero, map_zero]
  refine ⟨hf.mono_measure Measure.restrict_le_self, ?_⟩
  change (∫ z in Q, f z ∂M) = 0
  rw [← integral_indicator (measurable_fst hW), ← integral_congr_ae heq]
  exact hg

/-- Restriction to two relatively clopen parts gives a positive measure
decomposition with both terms stationary on the same region. -/
theorem StationaryOn.restrict_fst_split_of_isClopen_in_support (hM : StationaryOn M U)
    (hW : MeasurableSet W)
    (hRel : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U))) :
    let G := M.restrict (Prod.fst ⁻¹' W)
    let V := M.restrict (Prod.fst ⁻¹' Wᶜ)
    StationaryOn G U ∧ StationaryOn V U ∧ M = V + G := by
  intro G V
  refine ⟨hM.restrict_fst_of_isClopen_in_support hW hRel,
    hM.restrict_fst_of_isClopen_in_support hW.compl hRel.compl, ?_⟩
  exact (Measure.restrict_compl_add_restrict (measurable_fst hW)).symm

/-- Restriction to an open region with boundary disjoint from the support
inside `U` preserves stationarity on `U`. -/
theorem StationaryOn.restrict_fst_of_disjoint_frontier (hM : StationaryOn M U)
    (hW : IsOpen W) (hfrontier : ∀ x ∈ (weight M).support ∩ U, x ∉ frontier W) :
    StationaryOn (M.restrict (Prod.fst ⁻¹' W)) U := by
  refine hM.restrict_fst_of_isClopen_in_support hW.measurableSet ⟨?_, hW.preimage continuous_subtype_val⟩
  have heq : ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) = Subtype.val ⁻¹' closure W := by
    ext x
    constructor
    · exact fun hx => subset_closure hx
    · intro hx
      by_contra hn
      have hnot : x.val ∉ W := hn
      apply hfrontier x.val x.property
      exact ⟨hx,by simpa only [hW.interior_eq] using hnot⟩
  rw [heq]
  exact isClosed_closure.preimage continuous_subtype_val

end Schauder.Analyticity

