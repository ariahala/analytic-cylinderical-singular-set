import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightOneData

/-! Reflection of the radial variable on the doubled cylinder. -/

namespace Schauder

open Filter MeasureTheory Set
open scoped ContDiff

/-- Reverse the radial coordinate while keeping the tangential coordinates fixed. -/
def reflectRadial (n : ℕ) : Point n ≃L[ℝ] Point n :=
  (ContinuousLinearEquiv.neg ℝ : ℝ ≃L[ℝ] ℝ).prodCongr
    (ContinuousLinearEquiv.refl ℝ (Vec n))

@[simp] theorem reflectRadial_apply (p : Point n) : reflectRadial n p = (-p.1, p.2) :=
  rfl

theorem reflectRadial_mem_doubledUnit {p : Point n}
    (hp : p ∈ (doubledUnit n : Set (Point n))) :
    reflectRadial n p ∈ (doubledUnit n : Set (Point n)) := by
  change p ∈ Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1 at hp
  change (-p.1, p.2) ∈ Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1
  exact ⟨⟨by linarith only [hp.1.2], by linarith only [hp.1.1]⟩, hp.2⟩

theorem ae_radial_ne_zero : ∀ᵐ p : Point n ∂volume, p.1 ≠ 0 := by
  apply ae_iff.2
  have he : {p : Point n | ¬ p.1 ≠ 0} = ({0} : Set ℝ) ×ˢ (univ : Set (Vec n)) := by
    ext p
    simp
  rw [he, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]

/-- Integrate over the positive half-cylinder after reflecting the negative half. -/
theorem integral_doubledUnit_eq_integral_reflect
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : Point n → E) (hG : IntegrableOn G (doubledUnit n : Set (Point n))) :
    (∫ p in (doubledUnit n : Set (Point n)), G p) =
      ∫ p in cylinder n 1, G p + G (reflectRadial n p) := by
  let R := reflectRadial n
  let P := cylinder n 1
  let N := R ⁻¹' P
  let D : Set (Point n) := doubledUnit n
  have hR : MeasurePreserving R (volume : Measure (Point n)) volume :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).prod (MeasurePreserving.id volume)
  have hEmb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding
  have hRR (p : Point n) : R (R p) = p := by simp [R]
  have hPm : MeasurableSet P := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hNm : MeasurableSet N := hPm.preimage R.continuous.measurable
  have hPD : P ⊆ D := by
    intro p hp
    exact ⟨⟨by linarith only [hp.1.1], hp.1.2⟩, hp.2⟩
  have hND : N ⊆ D := by
    intro p hp
    have h := reflectRadial_mem_doubledUnit (hPD hp)
    change R (R p) ∈ D at h
    rwa [hRR] at h
  have hd : Disjoint P N := Set.disjoint_left.mpr fun p hp hn => by
    have hpos : 0 < p.1 := hp.1.1
    have hneg : 0 < -p.1 := hn.1.1
    linarith only [hpos, hneg]
  have he : P ∪ N =ᵐ[(volume : Measure (Point n))] D := by
    filter_upwards [ae_radial_ne_zero (n := n)] with p hp
    constructor
    · exact fun hm => union_subset hPD hND hm
    · intro hD
      change p ∈ Ioo (-1 : ℝ) 1 ×ˢ Metric.ball 0 1 at hD
      rcases lt_or_gt_of_ne hp with hlt | hgt
      · exact Or.inr (show (-p.1, p.2) ∈ P from
          ⟨⟨by linarith only [hlt], by linarith only [hD.1.1]⟩, hD.2⟩)
      · exact Or.inl ⟨⟨hgt, hD.1.2⟩, hD.2⟩
  have hpre : R ⁻¹' N = P := by
    ext p
    change R (R p) ∈ P ↔ p ∈ P
    rw [hRR]
  have hRN : MeasurePreserving R (volume.restrict P) (volume.restrict N) := by
    simpa only [hpre] using hR.restrict_preimage hNm
  have hGP := hG.mono_set hPD
  have hGN := hG.mono_set hND
  calc
    (∫ p in D, G p) = ∫ p in P ∪ N, G p := by rw [Measure.restrict_congr_set he]
    _ = (∫ p in P, G p) + ∫ p in N, G p := setIntegral_union hd hNm hGP hGN
    _ = (∫ p in P, G p) + ∫ p in P, G (R p) := by
      rw [show (∫ p in P, G (R p)) = ∫ p in N, G p from
        hRN.integral_comp hEmb G]
    _ = ∫ p in P, G p + G (R p) := (integral_add hGP
      (hRN.integrable_comp_of_integrable hGN)).symm

end Schauder
