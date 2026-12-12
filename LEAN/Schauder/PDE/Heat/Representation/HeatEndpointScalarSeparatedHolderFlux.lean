import Schauder.PDE.Heat.Representation.HeatEndpointScalarSeparatedFlux
import Schauder.PDE.Heat.Divergence.HeatHolderFluxOperatorGradient

namespace Schauder

open MeasureTheory Set
open scoped BigOperators ENNReal Interval NNReal

/-- Subtracting the square-time Hölder flux potential preserves the interior
gradient bounds, with a constant independent of the target dimension. -/
theorem exists_heatEndpoint_sub_scalar_sub_separatedFlux_sub_holderFlux_gradient_bound
    (n : ℕ) (hn : 1 ≤ n) (α : ℝ≥0) (hα₀ : 0 < α) (hα₁ : α < 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ≥0, ∀ (m : ℕ) (w s : Vec n → Vec m) (W S : ℝ≥0)
      (Fsep : Fin n → Vec n → Vec m) (Bsep : ℝ≥0),
      Integrable w volume → Integrable s volume →
      (∀ᵐ z ∂volume, ‖w z‖ ≤ (W : ℝ)) →
      (∀ᵐ z ∂volume, ‖s z‖ ≤ (S : ℝ)) →
      (∀ i, AEStronglyMeasurable (Fsep i) volume) →
      (∀ i, HasCompactSupport (Fsep i)) →
      (∀ i, ∀ᵐ y ∂volume, ‖Fsep i y‖ ≤ (Bsep : ℝ)) →
      (∀ i, ∀ᵐ y ∂volume.restrict (Metric.ball (0 : Vec n) (3 / 4 + δ)),
        Fsep i y = 0) →
      ∀ (K B : ℝ≥0) (Fh : Fin n → Vec n → Vec m),
      (∀ i, HolderWith K α (Fh i)) →
      (∀ i z, ‖Fh i z‖ ≤ (B : ℝ)) →
      let Ω' := Metric.ball (0 : Vec n) (3 / 4 : ℝ)
      let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
      let P₂ (x : Vec n) : Vec m :=
        (∫ z, heatKernel 1 (x - z) • w z) -
          ∫ t in (0 : ℝ)..1, (2 * t) • (∫ z, heatKernel (t ^ 2) (x - z) • s z)
      let Psep (x : Vec n) : Vec m :=
        ∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1, ∫ y : Vec n,
          fderiv ℝ (heatKernel t) (x - y) (e i) • Fsep i y
      let P (x : Vec n) : Vec m := P₂ x - Psep x
      let H (x : Vec n) : Vec m :=
        ∫ t in Ioc (0 : ℝ) 1, (2 * t) • ∑ i : Fin n, ∫ z : Vec n,
          fderiv ℝ (heatKernel (t ^ 2)) (x - z) (e i) • Fh i z
      ∃ D : Vec n → (Vec n →L[ℝ] Vec m),
        (∀ x ∈ Ω', HasFDerivAt (fun p => P p - H p) (D x) x) ∧
        (∀ x ∈ Ω', ‖D x‖ ≤ (↑(C * ((W + S + Bsep) + K)) : ℝ)) ∧
        HolderOnWith (C * ((W + S + Bsep) + K)) α D Ω' := by
  obtain ⟨C₃, h₃⟩ :=
    exists_heatEndpoint_sub_scalar_sub_separatedFlux_gradient_bound n hn α hα₀ hα₁ hδ
  obtain ⟨Cₕ, hₕ⟩ :=
    exists_heatDivergence_squareTime_operator_gradient_bounds hn α hα₀ hα₁
  let C := C₃ + Cₕ
  have hC₃ : C₃ ≤ C := le_add_of_nonneg_right zero_le
  have hCₕ : Cₕ ≤ C := le_add_of_nonneg_left zero_le
  refine ⟨C, ?_⟩
  intro m w s W S Fsep Bsep hw hs hW hS hFsep hcompact hBsep hzero
    K B Fh hFh hB Ω' e P₂ Psep P H
  obtain ⟨D₃, hD₃, hsize₃, hholder₃⟩ :=
    h₃ m w s W S Fsep Bsep hw hs hW hS hFsep hcompact hBsep hzero
  obtain ⟨Dₕ, hDₕ, hsizeₕ, hholderₕ⟩ := hₕ K B Fh hFh hB
  have hcoeff : C₃ * (W + S + Bsep) + Cₕ * K ≤ C * ((W + S + Bsep) + K) := by
    rw [mul_add C (W + S + Bsep) K]
    exact add_le_add (mul_le_mul_of_nonneg_right hC₃ zero_le)
      (mul_le_mul_of_nonneg_right hCₕ zero_le)
  have hcoeffReal :
      (↑(C₃ * (W + S + Bsep) + Cₕ * K) : ℝ) ≤
        (↑(C * ((W + S + Bsep) + K)) : ℝ) :=
    NNReal.coe_le_coe.mpr hcoeff
  refine ⟨fun x => D₃ x - Dₕ x, ?_, ?_, ?_⟩
  · intro x hx
    exact (hD₃ x hx).sub (hDₕ x hx)
  · intro x hx
    calc
      ‖D₃ x - Dₕ x‖ ≤ ‖D₃ x‖ + ‖Dₕ x‖ := norm_sub_le _ _
      _ ≤ (↑(C₃ * (W + S + Bsep) + Cₕ * K) : ℝ) := by
        rw [NNReal.coe_add]
        exact add_le_add (hsize₃ x hx) (hsizeₕ x hx)
      _ ≤ (↑(C * ((W + S + Bsep) + K)) : ℝ) := hcoeffReal
  · intro x hx y hy
    have hinc (L : ℝ≥0) (G : Vec n → (Vec n →L[ℝ] Vec m))
        (hG : HolderOnWith L α G Ω') :
        ‖G x - G y‖ ≤ (L : ℝ) * dist x y ^ (α : ℝ) := by
      have h := hG x hx y hy
      simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
        ← ENNReal.coe_mul, ENNReal.coe_le_coe] at h
      have h' := NNReal.coe_le_coe.mpr h
      simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm] using h'
    have hdiff :
        ‖(D₃ x - Dₕ x) - (D₃ y - Dₕ y)‖ ≤
          (↑(C * ((W + S + Bsep) + K)) : ℝ) * dist x y ^ (α : ℝ) := by
      have hrearrange :
          (D₃ x - Dₕ x) - (D₃ y - Dₕ y) = (D₃ x - D₃ y) - (Dₕ x - Dₕ y) := by
        abel
      rw [hrearrange]
      calc
        ‖(D₃ x - D₃ y) - (Dₕ x - Dₕ y)‖ ≤
            ‖D₃ x - D₃ y‖ + ‖Dₕ x - Dₕ y‖ := norm_sub_le _ _
        _ ≤ (↑(C₃ * (W + S + Bsep) + Cₕ * K) : ℝ) * dist x y ^ (α : ℝ) := by
          rw [NNReal.coe_add, add_mul]
          exact add_le_add (hinc (C₃ * (W + S + Bsep)) D₃ hholder₃)
            (hinc (Cₕ * K) Dₕ hholderₕ)
        _ ≤ (↑(C * ((W + S + Bsep) + K)) : ℝ) * dist x y ^ (α : ℝ) :=
          mul_le_mul_of_nonneg_right hcoeffReal (Real.rpow_nonneg dist_nonneg _)
    simp only [edist_nndist, ← ENNReal.coe_rpow_of_nonneg _ α.coe_nonneg,
      ← ENNReal.coe_mul, ENNReal.coe_le_coe]
    apply NNReal.coe_le_coe.mp
    simpa only [NNReal.coe_mul, NNReal.coe_rpow, coe_nndist, dist_eq_norm] using hdiff

end Schauder
