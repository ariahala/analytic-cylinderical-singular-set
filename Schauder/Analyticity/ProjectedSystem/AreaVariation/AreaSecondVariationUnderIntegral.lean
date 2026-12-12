import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # A second variation under a finite sum of area integrals -/

namespace Schauder.Analyticity

open Set MeasureTheory Filter
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {ι : Type*} [Fintype ι]

/-- Local dominated differentiation data for a one-parameter area integrand.
All derivatives and bounds concern the scalar integrand at a single spatial point. -/
structure DominatedAreaVariation (μ : Measure X) (F : ℝ → X → ℝ) (I : Set ℝ) : Prop where
  integrable : ∀ t ∈ I, Integrable (F t) μ
  first_integrable : ∀ t ∈ I, Integrable (fun x => deriv (fun s => F s x) t) μ
  second_measurable : ∀ t ∈ I, AEStronglyMeasurable (fun x => deriv (deriv (fun s => F s x)) t) μ
  smooth : ∀ᵐ x ∂μ, ∀ t ∈ I, ContDiffAt ℝ 2 (fun s => F s x) t
  first_bound : ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, ∀ t ∈ I, ‖deriv (fun s => F s x) t‖ ≤ g x
  second_bound : ∃ g : X → ℝ, Integrable g μ ∧ ∀ᵐ x ∂μ, ∀ t ∈ I, ‖deriv (deriv (fun s => F s x)) t‖ ≤ g x

/-- The ordinary second derivative of the sum of chart areas is the integral
of the chartwise second derivative whenever the local derivatives are dominated. -/
theorem hasDerivAt_deriv_sum_integral_area (μ : ι → Measure X) (F : ι → ℝ → X → ℝ)
    {I : Set ℝ} (ho : IsOpen I) (hz : 0 ∈ I)
    (h : ∀ i, DominatedAreaVariation (μ i) (F i) I) :
    HasDerivAt (deriv (fun t => ∑ i, ∫ x, F i t x ∂μ i))
      (∑ i, ∫ x, deriv (deriv (fun t => F i t x)) 0 ∂μ i) 0 := by
  have nI {t : ℝ} (ht : t ∈ I) : ∀ᶠ s in 𝓝 t, s ∈ I := ho.mem_nhds ht
  let D i t x := deriv (fun s => F i s x) t
  let DD i t x := deriv (deriv (fun s => F i s x)) t
  have hd (i : ι) (t : ℝ) (ht : t ∈ I) :
      HasDerivAt (fun s => ∫ x, F i s x ∂μ i) (∫ x, D i t x ∂μ i) t := by
    obtain ⟨g,hg,hb⟩ := (h i).first_bound
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (ho.mem_nhds ht)
      ((nI ht).mono fun s hs => ((h i).integrable s hs).aestronglyMeasurable)
      ((h i).integrable t ht) ((h i).first_integrable t ht).aestronglyMeasurable
      hb hg ((h i).smooth.mono fun x hx s hs => ((hx s hs).differentiableAt (by norm_num)).hasDerivAt)).2
  have hdd (i : ι) : HasDerivAt (fun t => ∫ x, D i t x ∂μ i) (∫ x, DD i 0 x ∂μ i) 0 := by
    obtain ⟨g,hg,hb⟩ := (h i).second_bound
    apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := D i) (F' := DD i) (ho.mem_nhds hz)
      ((nI hz).mono fun s hs => ((h i).first_integrable s hs).aestronglyMeasurable)
      ((h i).first_integrable 0 hz) ((h i).second_measurable 0 hz) hb hg ?_).2
    exact (h i).smooth.mono fun x hx s hs => (((hx s hs).derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have he : (fun t => ∑ i, ∫ x, D i t x ∂μ i) =ᶠ[𝓝 0] deriv (fun t => ∑ i, ∫ x, F i t x ∂μ i) :=
    (nI hz).mono fun t ht => (HasDerivAt.fun_sum fun i _ => hd i t ht).deriv.symm
  exact (HasDerivAt.fun_sum fun i _ => hdd i).congr_of_eventuallyEq he.symm

end Schauder.Analyticity
