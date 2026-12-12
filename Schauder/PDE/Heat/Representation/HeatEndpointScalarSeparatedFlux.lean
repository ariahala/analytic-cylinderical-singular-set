import Schauder.PDE.Heat.Representation.HeatEndpointSubScalarPotential
import Schauder.PDE.Heat.SeparatedFlux.HeatSeparatedFluxSummedGradient

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ENNReal Interval NNReal

/-- The time-one endpoint minus the scalar and separated flux potentials has an
interior gradient bound independent of the target dimension. -/
theorem exists_heatEndpoint_sub_scalar_sub_separatedFlux_gradient_bound
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (w s : Vec n → Vec m) (W S : ℝ≥0)
      (F : Fin n → Vec n → Vec m) (Bsep : ℝ≥0),
      Integrable w volume → Integrable s volume →
      (∀ᵐ z ∂volume, ‖w z‖ ≤ (W : ℝ)) →
      (∀ᵐ z ∂volume, ‖s z‖ ≤ (S : ℝ)) →
      (∀ i, AEStronglyMeasurable (F i) volume) →
      (∀ i, HasCompactSupport (F i)) →
      (∀ i, ∀ᵐ y ∂volume, ‖F i y‖ ≤ (Bsep : ℝ)) →
      (∀ i, ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)),
        F i y = 0) →
      let Ω' := Metric.ball (0 : Vec n) (3 / 4 : ℝ)
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      let P₂ (x : Vec n) : Vec m :=
        (∫ z, heatKernel 1 (x - z) • w z) -
          ∫ t in (0 : ℝ)..1, (2 * t) • (∫ z, heatKernel (t ^ 2) (x - z) • s z)
      let Psep (x : Vec n) : Vec m :=
        ∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
          fderiv ℝ (heatKernel t) (x - y) (e i) • F i y
      let P (x : Vec n) : Vec m := P₂ x - Psep x
      let B : ℝ≥0 := W + S + Bsep
      ∃ G : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x ∈ Ω', HasFDerivAt P (G x) x) ∧
        (∀ x ∈ Ω', ‖G x‖ ≤ (↑(C * B) : ℝ)) ∧
        HolderOnWith (C * B) α G Ω' := by
  obtain ⟨Ce, Cs, h₂⟩ :=
    exists_heatEndpoint_sub_scalarPotential_gradient_bound n hn α hα₀ hα₁
  obtain ⟨Csep, hsep⟩ :=
    exists_heatSeparatedFlux_unitTime_summed_gradient_bound (n := n) α hα₀ hα₁ hδ
  let C : ℝ≥0 := Ce + Cs + Csep
  have hCe : Ce ≤ C :=
    (le_add_of_nonneg_right (zero_le : 0 ≤ Cs)).trans
      (le_add_of_nonneg_right (zero_le : 0 ≤ Csep))
  have hCs : Cs ≤ C :=
    (le_add_of_nonneg_left (zero_le : 0 ≤ Ce)).trans
      (le_add_of_nonneg_right (zero_le : 0 ≤ Csep))
  have hCsep : Csep ≤ C := le_add_of_nonneg_left zero_le
  refine ⟨C, ?_⟩
  intro m w s W S F Bsep hw hs hW hS hF hcompact hBsep hzero Ω' e P₂ Psep P B
  obtain ⟨D₂, hD₂, hsize₂, hholder₂⟩ := h₂ m w s W S hw hs hW hS
  obtain ⟨hDsep, hsizeSep, hholderSep⟩ := hsep m F Bsep hF hcompact hBsep hzero
  let Dsep := fderiv ℝ Psep
  have hcoeff : Ce * W + Cs * S + Csep * Bsep ≤ C * B := by
    change Ce * W + Cs * S + Csep * Bsep ≤ C * (W + S + Bsep)
    simp only [mul_add]
    exact add_le_add
      (add_le_add (mul_le_mul_of_nonneg_right hCe zero_le)
        (mul_le_mul_of_nonneg_right hCs zero_le))
      (mul_le_mul_of_nonneg_right hCsep zero_le)
  have hcoeffReal :
      (↑(Ce * W + Cs * S + Csep * Bsep) : ℝ) ≤ (↑(C * B) : ℝ) :=
    NNReal.coe_le_coe.mpr hcoeff
  refine ⟨fun x => D₂ x - Dsep x, ?_, ?_, ?_⟩
  · intro x hx
    have hsepAt : HasFDerivAt Psep (Dsep x) x :=
      (hDsep x hx).differentiableAt.hasFDerivAt
    exact (hD₂ x hx).sub hsepAt
  · intro x hx
    calc
      ‖D₂ x - Dsep x‖ ≤ ‖D₂ x‖ + ‖Dsep x‖ := norm_sub_le _ _
      _ ≤ (↑(Ce * W + Cs * S + Csep * Bsep) : ℝ) := by
        rw [NNReal.coe_add]
        exact add_le_add (hsize₂ x hx) (hsizeSep x hx)
      _ ≤ (↑(C * B) : ℝ) := hcoeffReal
  · intro x hx y hy
    have hinc (K : ℝ≥0) (D : Vec n → (Vec n →L[ℝ] Vec m))
        (hD : HolderOnWith K α D Ω') :
        ‖D x - D y‖ ≤ (K : ℝ) * dist x y ^ (α : ℝ) := by
      have h := hD x hx y hy
      simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
      have h' := NNReal.coe_le_coe.mpr h
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm] using h'
    have hdiff :
        ‖(D₂ x - Dsep x) - (D₂ y - Dsep y)‖ ≤
          (↑(C * B) : ℝ) * dist x y ^ (α : ℝ) := by
      have hrearrange :
          (D₂ x - Dsep x) - (D₂ y - Dsep y) = (D₂ x - D₂ y) - (Dsep x - Dsep y) := by
        abel
      rw [hrearrange]
      calc
        ‖(D₂ x - D₂ y) - (Dsep x - Dsep y)‖ ≤
            ‖D₂ x - D₂ y‖ + ‖Dsep x - Dsep y‖ := norm_sub_le _ _
        _ ≤ (↑(Ce * W + Cs * S + Csep * Bsep) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_add, add_mul]
          exact add_le_add
            (hinc (Ce * W + Cs * S) D₂ hholder₂)
            (hinc (Csep * Bsep) Dsep hholderSep)
        _ ≤ (↑(C * B) : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeffReal (Real.rpow_nonneg dist_nonneg _)
    simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm] using hdiff

end Schauder
