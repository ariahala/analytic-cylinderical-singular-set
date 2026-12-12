import Schauder.Basic
import TauCeti.Analysis.InnerProductSpace.Trace.Basic

/-! Invariance of an inverse Gram contraction under a change of chart basis. -/

namespace Schauder.Analyticity

open scoped BigOperators InnerProductSpace Matrix

variable {d l : ℕ}

/-- Pulling a bilinear form and the ambient Gram matrix back by the same
coordinate equivalence leaves the metric trace unchanged. -/
theorem sum_inverseGram_chart_bilinForm_of_comp_linearEquiv
    (D : Vec l →L[ℝ] Vec d) (hD : Function.Injective D)
    (L : Vec l ≃ₗ[ℝ] Vec l) (B : LinearMap.BilinForm ℝ (Vec l)) :
    let e (a : Fin l) := EuclideanSpace.single a (1 : ℝ)
    (∑ a : Fin l, ∑ b : Fin l, (Matrix.gram ℝ (fun i => D (L (e i))))⁻¹ a b *
      B (L (e a)) (L (e b))) =
    ∑ a : Fin l, ∑ b : Fin l, (Matrix.gram ℝ (fun i => D (e i)))⁻¹ a b * B (e a) (e b) := by
  intro e
  let T := D.toLinearMap.range
  let E : Vec l ≃ₗ[ℝ] T := LinearEquiv.ofInjective D.toLinearMap hD
  let basis : Module.Basis (Fin l) ℝ (Vec l) := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
  let pairing : LinearMap.BilinForm ℝ T := B.compl₁₂ E.symm.toLinearMap E.symm.toLinearMap
  have he (a : Fin l) : basis a = e a := by
    simp only [basis, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, e]
  have hTrace (S : Vec l ≃ₗ[ℝ] Vec l) :
      TauCeti.bilinFormTrace pairing =
        ∑ a : Fin l, ∑ b : Fin l, (Matrix.gram ℝ (fun i => D (S (e i))))⁻¹ a b *
          B (S (e a)) (S (e b)) := by
    let c : Module.Basis (Fin l) ℝ T := basis.map (S.trans E)
    have hc (a : Fin l) : c a = E (S (e a)) := by
      simp only [c, Module.Basis.map_apply, LinearEquiv.trans_apply, he]
    have hGram : Matrix.gram ℝ (fun i => c i) = Matrix.gram ℝ (fun i => D (S (e i))) := by
      ext a b
      calc
        _ = ⟪E (S (e a)), E (S (e b))⟫_ℝ := congrArg₂ (inner ℝ) (hc a) (hc b)
        _ = _ := rfl
    have hPair (a b : Fin l) : pairing (c a) (c b) = B (S (e a)) (S (e b)) := by
      simp only [pairing, LinearMap.compl₁₂_apply, hc, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    rw [TauCeti.bilinFormTrace_eq_sum_inv_gram pairing c, hGram]
    simp only [hPair]
  calc
    _ = TauCeti.bilinFormTrace pairing := (hTrace L).symm
    _ = _ := by simpa only [LinearEquiv.refl_apply] using hTrace (LinearEquiv.refl ℝ (Vec l))

end Schauder.Analyticity
