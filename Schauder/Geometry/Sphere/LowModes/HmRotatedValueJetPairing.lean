import Schauder.Geometry.Sphere.LowModes.HmRotationGram
import Schauder.Geometry.Link.Jets.LinkJetInnerProduct

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

theorem inner_hmRotatedValueJet_eq
    (P : LinkAtlas 2 hmSphere) {u v : hmSphere → Vec 3}
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hv : ∀ θ : hmSphere, ⟪v θ, θ.val⟫_ℝ = 0)
    {U V UR VR : LinkJetL2 P 0}
    (hU : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (U t) p = hmWeightedJet P u t p)
    (hV : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (V t) p = hmWeightedJet P v t p)
    (hUR : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (UR t) p = hmWeightedJet P (fun θ => hmRotationMode (u θ) θ) t p)
    (hVR : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (VR t) p = hmWeightedJet P (fun θ => hmRotationMode (v θ) θ) t p) :
    ⟪UR, VR⟫_ℝ = ⟪U, V⟫_ℝ := by
  have htuple : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
    ext I
    have hI : I = Fin.elim0 := funext fun k => Fin.elim0 k
    exact ⟨fun _ => Finset.mem_singleton.mpr hI, fun _ => Finset.mem_univ I⟩
  have hzero (w : hmSphere → Vec 3) (i : Fin P.count) (a : Fin 0 → Fin 3)
      (p : Vec 2) (hp : p ∈ P.integrationCell i) :
      hmWeightedJet P (s := 0) w ⟨0, (i, a)⟩ p =
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • w (P.param i p) := by
    change (P.integrationCell i).indicator (fun q =>
      Real.sqrt (Real.sqrt (linkChartMetric (P.param i) q).det) •
        (∑ I : Fin 0 → Fin 2,
          (∏ k : Fin 0, projectedChartCoeff (P.param i) q (I k) (a k)) •
            hmChartJet (P.param i) w 0 q I)) p = _
    simp only [Set.indicator_of_mem hp, htuple, Finset.sum_singleton,
      Fin.prod_univ_zero, one_smul, hmChartJet]
  have hpoint (t : LinkJetIndex P 0) (p : Vec 2) :
      ⟪hmWeightedJet P (fun θ => hmRotationMode (u θ) θ) t p,
        hmWeightedJet P (fun θ => hmRotationMode (v θ) θ) t p⟫_ℝ =
      ⟪hmWeightedJet P u t p, hmWeightedJet P v t p⟫_ℝ := by
    rcases t with ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    by_cases hp : p ∈ P.integrationCell i
    · simp only [hzero _ i a p hp, real_inner_smul_left, real_inner_smul_right,
        inner_hmRotationMode_eq, hu (P.param i p), hv (P.param i p), zero_mul, sub_zero]
    · simp [hmWeightedJet, hp]
  simp only [PiLp.inner_apply]
  refine Finset.sum_congr rfl ?_
  intro t _
  change (∫ p, ⟪(UR t) p, (VR t) p⟫_ℝ ∂(volume : Measure (Vec 2))) =
    (∫ p, ⟪(U t) p, (V t) p⟫_ℝ ∂(volume : Measure (Vec 2)))
  apply integral_congr_ae
  filter_upwards [hUR t, hVR t, hU t, hV t] with p hur hvr hu' hv'
  rw [hur, hvr, hu', hv']
  exact hpoint t p

end Schauder
