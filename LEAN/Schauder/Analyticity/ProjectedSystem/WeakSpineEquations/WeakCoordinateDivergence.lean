import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Classical divergence from compactly supported weak tests -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped Distributions ContDiff Topology

/-- A weak divergence identity with continuous source yields the same equation
pointwise throughout the open domain. -/
theorem sum_directionalDerivative_eq_of_weak_divergence
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)] [Fintype ι]
    {Ω : Set E} (direction : ι → E) (hΩ : IsOpen Ω)
    (G : ι → E → ℝ) (hG : ∀ i, ContDiffOn ℝ 1 (G i) Ω)
    (S : E → ℝ) (hS : ContinuousOn S Ω)
    (hweak : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, ∑ i, fderiv ℝ φ x (direction i) * G i x) = -(∫ x in Ω, φ x * S x)) :
    ∀ x ∈ Ω, ∑ i, fderiv ℝ (G i) x (direction i) = S x := by
  let U : TopologicalSpace.Opens (E) := ⟨Ω,hΩ⟩
  let div (x : E) := ∑ i, fderiv ℝ (G i) x (direction i)
  have hc (i) : ContinuousOn (fun x => fderiv ℝ (G i) x (direction i)) Ω :=
    ((hG i).continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hdiv : ContinuousOn div Ω := continuousOn_finsetSum _ fun i _ => hc i
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → div x - S x = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hdiv.sub hS).locallyIntegrableOn hΩ.measurableSet)
    intro φ hφ hφc hφs
    let ψ : 𝓓(U, ℝ) := ⟨φ,hφ,hφc,hφs⟩
    have hw (i) : TauCeti.HasWeakLineDerivOn volume U (G i)
        (fun x => fderiv ℝ (G i) x (direction i)) (direction i) :=
      TauCeti.hasWeakFDerivOn_iff.mp ((hG i).hasWeakFDerivOn_fderiv (μ := volume) (Ω := U)) (direction i)
    have hleft (i) : Integrable (fun x => fderiv ℝ φ x (direction i) * G i x) :=
      TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn (hw i).locallyIntegrableOn ψ (direction i)
    have hright (i) : Integrable (fun x => φ x * fderiv ℝ (G i) x (direction i)) :=
      ψ.integrable_smul (hw i).locallyIntegrableOn_deriv
    have hip (i) : (∫ x, fderiv ℝ φ x (direction i) * G i x) = -∫ x, φ x * fderiv ℝ (G i) x (direction i) := by
      have h := (hw i).integral_lineDeriv_smul_eq_neg_integral_smul ψ
      have hl (x) : lineDeriv ℝ φ x (direction i) = fderiv ℝ φ x (direction i) :=
        (hφ.differentiable (by simp) x).lineDeriv_eq_fderiv
      have hψ : (ψ : E → ℝ) = φ := TestFunction.coe_mk
      simpa only [hl, smul_eq_mul, hψ] using h
    have hw0 := hweak φ hφ hφc hφs
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      have hv := fderiv_of_notMem_tsupport (𝕜 := ℝ) (fun h => hx (hφs h))
      simp [hv])] at hw0
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      simp [image_eq_zero_of_notMem_tsupport (fun h => hx (hφs h))])] at hw0
    rw [integral_finsetSum _ (fun i _ => hleft i)] at hw0
    have hsum : (∫ x, φ x * div x) = ∫ x, φ x * S x := by
      simp_rw [div, Finset.mul_sum]
      rw [integral_finsetSum _ (fun i _ => hright i)]
      simpa only [hip, Finset.sum_neg_distrib, neg_inj] using hw0
    have hDint : Integrable (fun x => φ x * div x) :=
      ψ.integrable_smul (hdiv.locallyIntegrableOn hΩ.measurableSet)
    have hSint : Integrable (fun x => φ x * S x) :=
      ψ.integrable_smul (hS.locallyIntegrableOn hΩ.measurableSet)
    simp only [smul_eq_mul, Pi.sub_apply, mul_sub]
    rw [integral_sub hDint hSint, hsum, sub_self]
  have he : div =ᵐ[volume.restrict Ω] S :=
    (ae_restrict_iff' hΩ.measurableSet).mpr (hae.mono fun x h hx => sub_eq_zero.mp (h hx))
  exact Measure.eqOn_open_of_ae_eq he hΩ hdiv hS

end Schauder.Analyticity
