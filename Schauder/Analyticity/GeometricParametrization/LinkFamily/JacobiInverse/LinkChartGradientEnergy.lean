import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkChartGradientData
import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-! # The Sobolev energy equation for a differentiated chart equation -/

namespace Schauder.Analyticity

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Gradient InnerProductSpace
open TauCeti

noncomputable section

variable {l : ℕ}

private theorem chartPartial_eq_gradient_apply (f : Vec l → ℝ) (x : Vec l) (i : Fin l) :
    chartPartial i f x = (∇ f x) i := by
  rw [chartPartial, ← inner_gradient_left (𝕜 := ℝ), ← EuclideanSpace.basisFun_apply,
    EuclideanSpace.inner_basisFun_real]

/-- A Sobolev representative of a first chart derivative satisfies the
drift- and mass-free energy equation against the embedded test functions.
The forcing contributes a flux in the differentiation direction. -/
theorem energyFormH1_eq_of_integral_chart_differentiated
    {Ω : Opens (Vec l)} {a : Fin l → Fin l → Vec l → ℝ} {z F : Vec l → ℝ}
    {w : W1p volume Ω 2} (k : Fin l)
    (hw : W1p.gradient w =ᵐ[volume.restrict Ω] ∇ (chartPartial k z))
    (hF : ContinuousOn F Ω) (hS : ContinuousOn (chartDerivativeSource a z k) Ω)
    (heq : ∀ {φ : Vec l → ℝ}, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ x in Ω, ∑ i, ∑ j, a i j x * chartPartial j (chartPartial k z) x *
        chartPartial i φ x) =
      ∫ x in Ω, F x * chartPartial k φ x + chartDerivativeSource a z k x * φ x) :
    ∀ φ : 𝓓(Ω, ℝ),
      PDE.energyFormH1 (fun x => Matrix.of (fun i j => a i j x)) 0 0 w
          (W1p.ofTestFunctionₗ volume Ω 2 φ) =
        (∫ x in Ω, ⟪F x • EuclideanSpace.single k 1, ∇ (φ : Vec l → ℝ) x⟫_ℝ) +
          ∫ x in Ω, chartDerivativeSource a z k x * φ x := by
  intro φ
  have hφ : ContDiff ℝ 1 (φ : Vec l → ℝ) := φ.contDiff.of_le (by simp)
  have hprod {f g : Vec l → ℝ} (hf : ContinuousOn f Ω) (hg : Continuous g)
      (hzero : ∀ x ∉ tsupport φ, g x = 0) :
      IntegrableOn (fun x => f x * g x) Ω volume := by
    have hcompact : IntegrableOn (fun x => f x * g x) (tsupport φ) volume :=
      ((hf.mono φ.tsupport_subset).mul hg.continuousOn).integrableOn_compact φ.hasCompactSupport
    refine hcompact.of_forall_sdiff_eq_zero Ω.isOpen.measurableSet fun x hx => ?_
    change f x * g x = 0
    rw [hzero x hx.2, mul_zero]
  have hflux : IntegrableOn (fun x => F x * chartPartial k φ x) Ω volume :=
    hprod hF ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (fun x hx => by simp only [chartPartial, fderiv_of_notMem_tsupport ℝ hx,
        zero_apply])
  have hsource : IntegrableOn (fun x => chartDerivativeSource a z k x * φ x) Ω volume :=
    hprod hS φ.continuous (fun _ hx => image_eq_zero_of_notMem_tsupport hx)
  have hflux_eq (x : Vec l) :
      ⟪F x • EuclideanSpace.single k 1, ∇ (φ : Vec l → ℝ) x⟫_ℝ =
        F x * chartPartial k φ x := by
    rw [real_inner_smul_left, real_inner_comm (∇ (φ : Vec l → ℝ) x),
      inner_gradient_left, chartPartial]
  simp only [hflux_eq]
  rw [PDE.energyFormH1_zero_zero_eq_setIntegral, ← integral_add hflux hsource]
  calc
    _ = ∫ x in Ω, ∑ i, ∑ j, a i j x * chartPartial j (chartPartial k z) x *
          chartPartial i φ x := by
      apply integral_congr_ae
      rw [W1p.gradient_ofTestFunctionₗ]
      filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 φ, hw] with x hx hwx
      rw [hx, hwx]
      simp only [PDE.matrixBilinearForm_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Finset.mul_sum,
        ← chartPartial_eq_gradient_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ = _ := heq hφ φ.hasCompactSupport φ.tsupport_subset

end

end Schauder.Analyticity
