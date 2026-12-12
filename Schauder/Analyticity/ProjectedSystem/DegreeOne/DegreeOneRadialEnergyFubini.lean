import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneRadialEnergyCancellation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.Prod

/-! # Degree-one radial energy with axial variables -/

namespace Schauder.Analyticity

open MeasureTheory Set

variable {n k : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The radial cancellation holds on the product of the positive half-line
and any axial set for a jointly C¹ variation compactly supported in positive
radius. Its radial derivative is taken on the original product domain. -/
theorem degreeOne_radial_axial_energy_cancellation (hk : 1 ≤ k)
    (b : ℝ × EuclideanSpace ℝ (Fin n) → E) (hb : ContDiff ℝ 1 b)
    (hc : HasCompactSupport b) (hs : ∀ p ∈ tsupport b, 0 < p.1)
    (Ω : Set (EuclideanSpace ℝ (Fin n))) :
    let db := fun p => fderiv ℝ b p (1,0)
    (∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k-1) *
      (‖b p + p.1 • db p‖^2 + ((k : ℝ)-1)*‖b p‖^2)) =
      ∫ p in Ioi (0 : ℝ) ×ˢ Ω, p.1^(k+1) * ‖db p‖^2 := by
  intro db
  let L (p : ℝ × EuclideanSpace ℝ (Fin n)) := p.1^(k-1) *
    (‖b p + p.1 • db p‖^2 + ((k : ℝ)-1)*‖b p‖^2)
  let R (p : ℝ × EuclideanSpace ℝ (Fin n)) := p.1^(k+1) * ‖db p‖^2
  have hdb : Continuous db := (hb.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hL : Continuous L := (continuous_fst.pow _).mul <|
    ((hb.continuous.add (continuous_fst.smul hdb)).norm.pow 2).add (continuous_const.mul (hb.continuous.norm.pow 2))
  have hR : Continuous R := (continuous_fst.pow _).mul (hdb.norm.pow 2)
  have hd0 (p) (hp : p ∉ tsupport b) : db p = 0 := by
    change fderiv ℝ b p (1,0) = 0
    rw [fderiv_of_notMem_tsupport ℝ hp]
    rfl
  have hcL : HasCompactSupport L := by
    apply hc.mono'
    intro p hp
    by_contra hn
    exact hp (by simp [L, image_eq_zero_of_notMem_tsupport hn, hd0 p hn])
  have hcR : HasCompactSupport R := by
    apply hc.mono'
    intro p hp
    by_contra hn
    exact hp (by simp [R, hd0 p hn])
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin n))).restrict Ω
  have hLi : Integrable L (μ.prod ν) := by
    rw [show μ.prod ν = (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).restrict (Ioi 0 ×ˢ Ω) from
      Measure.prod_restrict ..]
    exact (hL.integrable_of_hasCompactSupport hcL).restrict
  have hRi : Integrable R (μ.prod ν) := by
    rw [show μ.prod ν = (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).restrict (Ioi 0 ×ˢ Ω) from
      Measure.prod_restrict ..]
    exact (hR.integrable_of_hasCompactSupport hcR).restrict
  change (∫ p in Ioi (0 : ℝ) ×ˢ Ω, L p) = ∫ p in Ioi (0 : ℝ) ×ˢ Ω, R p
  rw [show (volume : Measure (ℝ × EuclideanSpace ℝ (Fin n))).restrict (Ioi 0 ×ˢ Ω) = μ.prod ν from
    (Measure.prod_restrict ..).symm, integral_prod_symm L hLi, integral_prod_symm R hRi]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  let bySlice (r : ℝ) := b (r,y)
  have hy : ContDiff ℝ 1 bySlice := hb.comp (contDiff_id.prodMk contDiff_const)
  have hSlice (r) (hr : r ∈ tsupport bySlice) : (r,y) ∈ tsupport b :=
    tsupport_comp_subset_preimage b (f := fun s : ℝ => (s,y)) (continuous_id.prodMk continuous_const) hr
  have hyc : HasCompactSupport bySlice :=
    (hc.isCompact.image continuous_fst).of_isClosed_subset (isClosed_tsupport _) fun r hr =>
      ⟨(r,y), hSlice r hr,rfl⟩
  have hys : tsupport bySlice ⊆ Ioi 0 := fun r hr => hs _ (hSlice r hr)
  have hdy (r : ℝ) : deriv bySlice r = db (r,y) :=
    ((hb.differentiable one_ne_zero (r,y)).hasFDerivAt.comp_hasDerivAt r
      ((hasDerivAt_id r).prodMk (hasDerivAt_const r y))).deriv
  simpa only [L, R, ← hdy] using degreeOne_radial_energy_cancellation hk bySlice hy hyc hys

end Schauder.Analyticity
