import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

/-! # The order-zero angular jet of a continuous ambient field -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ENNReal

open private cellWeight memLp_cellWeight from Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private def continuousLinkCellField (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : C(Γ, Vec d)) (q : Vec l) : Vec d :=
  cellWeight A i q • u (A.param i q)

variable [CompactSpace Γ]

private theorem norm_continuousLinkCellField_le (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : C(Γ, Vec d)) (q : Vec l) :
    ‖continuousLinkCellField A i u q‖ ≤ ‖u‖ * ‖cellWeight A i q‖ := by
  rw [continuousLinkCellField, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right (u.norm_coe_le_norm (A.param i q)) (norm_nonneg _)

private theorem memLp_continuousLinkCellField (A : LinkAtlas l Γ) (i : Fin A.count)
    (u : C(Γ, Vec d)) : MemLp (continuousLinkCellField A i u) 2 volume := by
  apply ((memLp_cellWeight A i).norm.const_mul ‖u‖).mono' _
    (Eventually.of_forall (norm_continuousLinkCellField_le A i u))
  let f (q : Vec l) :=
    Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) • u (A.param i q)
  have heq : continuousLinkCellField A i u = (A.integrationCell i).indicator f := by
    funext q
    by_cases h : q ∈ A.integrationCell i <;> simp [continuousLinkCellField, cellWeight, h, f]
  rw [heq, aestronglyMeasurable_indicator_iff (A.measurableSet_integrationCell i)]
  apply ContinuousOn.aestronglyMeasurable _ (A.measurableSet_integrationCell i)
  apply ContinuousOn.mono _ (show A.integrationCell i ⊆ (A.param i).source from fun _ h => h.1)
  exact (Real.continuous_sqrt.comp_continuousOn (A.continuousOn_chartDensity i)).smul
    (u.continuous.comp_continuousOn (A.param i).continuousOn)

private def continuousLinkCellL (A : LinkAtlas l Γ) (i : Fin A.count) :
    C(Γ, Vec d) →L[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) := by
  let T (u : C(Γ, Vec d)) := (memLp_continuousLinkCellField A i u).toLp _
  let w := (memLp_cellWeight A i).toLp _
  let M : C(Γ, Vec d) →ₗ[ℝ] Lp (Vec d) 2 (volume : Measure (Vec l)) :=
    { toFun := T
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(memLp_continuousLinkCellField A i (u + v)).coeFn_toLp,
          Lp.coeFn_add (T u) (T v), (memLp_continuousLinkCellField A i u).coeFn_toLp,
          (memLp_continuousLinkCellField A i v).coeFn_toLp] with q h h' hu hv
        refine h.trans (Eq.trans ?_ h'.symm)
        change continuousLinkCellField A i (u + v) q = T u q + T v q
        change T u q = _ at hu
        change T v q = _ at hv
        rw [hu, hv]
        simp only [continuousLinkCellField, ContinuousMap.add_apply, smul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(memLp_continuousLinkCellField A i (c • u)).coeFn_toLp,
          Lp.coeFn_smul c (T u), (memLp_continuousLinkCellField A i u).coeFn_toLp] with q h h' hu
        refine h.trans (Eq.trans ?_ h'.symm)
        change continuousLinkCellField A i (c • u) q = c • T u q
        change T u q = _ at hu
        rw [hu]
        simp only [continuousLinkCellField, ContinuousMap.smul_apply, smul_comm (cellWeight A i q) c] }
  refine M.mkContinuous ‖w‖ fun u => ?_
  rw [mul_comm]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(memLp_continuousLinkCellField A i u).coeFn_toLp, (memLp_cellWeight A i).coeFn_toLp] with q hu hw
  change ‖T u q‖ ≤ ‖u‖ * ‖w q‖
  change T u q = _ at hu
  change w q = _ at hw
  rw [hu, hw]
  exact norm_continuousLinkCellField_le A i u q

/-- Assign the chart-weighted angular L² jet to a continuous ambient field. -/
def linkContinuousJetL (A : LinkAtlas l Γ) : C(Γ, Vec d) →L[ℝ] LinkJetL2 A 0 :=
  (PiLp.continuousLinearEquiv 2 ℝ _).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun t : LinkJetIndex A 0 => continuousLinkCellL A t.2.1)

/-- For a smooth normal field the continuous-field and Sobolev realizations
give the same order-zero jet. -/
theorem linkContinuousJetL_eq_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A) (f : C(Γ, Vec d))
    (hf : ∀ θ, f θ = (u.val θ).val) :
    linkContinuousJetL A f = (smoothLinkSobolev A hsphere 0 u).val := by
  apply (smoothLinkSobolev_eq_of_ae A hsphere u ?_).symm
  rintro ⟨j, i, a⟩
  have hj : j = 0 := Fin.eq_zero j
  subst j
  change ∀ᵐ q ∂(volume : Measure (Vec l)), continuousLinkCellL A i f q =
    weightedJetComponent A u ⟨0, i, a⟩ q
  filter_upwards [(memLp_continuousLinkCellField A i f).coeFn_toLp] with q hq
  refine hq.trans ?_
  by_cases h : q ∈ A.integrationCell i <;>
    simp [continuousLinkCellField, cellWeight, weightedJetComponent, h, hf, linkFrameJet, linkChartJet]

end

end Schauder.Analyticity
