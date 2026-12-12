import Schauder.PDE.Heat.Divergence.HeatDivergencePotentialDerivative
import Schauder.PDE.Heat.ScalarCutoff.HeatScalarCutoffSquareTimeGradient

namespace Schauder

open MeasureTheory Set
open scoped NNReal

/-- Split the divergence term in the heat reconstruction into the square-time
Hölder-flux term and the ordinary-time sum used for the separated flux. -/
theorem heatReconstruction_flux_split {n m : ℕ}
    (F R : Fin n → Vec n → Vec m) (B D : ℝ≥0)
    (hF : ∀ i, AEStronglyMeasurable (F i) volume)
    (hR : ∀ i, AEStronglyMeasurable (R i) volume)
    (hB : ∀ i, ∀ᵐ y ∂volume, ‖F i y‖ ≤ (B : ℝ))
    (hD : ∀ i, ∀ᵐ y ∂volume, ‖R i y‖ ≤ (D : ℝ))
    (x : Vec n) (e : Fin n → Vec n) :
    let J (A : Fin n → Vec n → Vec m) (i : Fin n) (t : ℝ) :=
      ∫ y, fderiv ℝ (heatKernel t) (x - y) (e i) • A i y
    (∫ s in (0 : ℝ)..1, (2 * s) • ∑ i, J (fun j y => F j y + R j y) i (s ^ 2)) =
      (∫ s in Ioc (0 : ℝ) 1, (2 * s) • ∑ i, J F i (s ^ 2)) +
      ∑ i, ∫ t in Ioc (0 : ℝ) 1, J R i t := by
  intro J
  let Q (A : Fin n → Vec n → Vec m) (i : Fin n) (s : ℝ) :=
    (2 * s) • J A i (s ^ 2)
  have hQ (A : Fin n → Vec n → Vec m) (M : ℝ≥0)
      (hm : ∀ i, AEStronglyMeasurable (A i) volume)
      (hb : ∀ i, ∀ᵐ y ∂volume, ‖A i y‖ ≤ (M : ℝ)) (i : Fin n) :
      IntegrableOn (Q A i) (Ioc (0 : ℝ) 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).2
      (integrableOn_and_integral_norm_heatGradient_cutoffSource_squareTime
        (hm i) (hb i) x (e i)).1
  have hJ (s : ℝ) (hs : 0 < s) (i : Fin n) :
      J (fun j y => F j y + R j y) i (s ^ 2) = J F i (s ^ 2) + J R i (s ^ 2) := by
    dsimp only [J]
    simp only [smul_add]
    exact integral_add (integrable_heatGradient_cutoffSource_squareTime (hF i) (hB i) x (e i) hs)
      (integrable_heatGradient_cutoffSource_squareTime (hR i) (hD i) x (e i) hs)
  rw [intervalIntegral.integral_of_le zero_le_one]
  calc
    _ = ∫ s in Ioc (0 : ℝ) 1, ((∑ i, Q F i s) + ∑ i, Q R i s) := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
      simp only [hJ s hs.1, Finset.sum_add_distrib, smul_add, Finset.smul_sum, Q]
    _ = _ := by
      rw [integral_add (integrable_finsetSum _ fun i _ => hQ F B hF hB i)
        (integrable_finsetSum _ fun i _ => hQ R D hR hD i)]
      congr 1
      · simp only [Q, Finset.smul_sum]
      · rw [integral_finsetSum _ fun i _ => hQ R D hR hD i]
        exact Finset.sum_congr rfl fun i _ => (squareTime_integral_substitution (J R i)).symm

end Schauder
