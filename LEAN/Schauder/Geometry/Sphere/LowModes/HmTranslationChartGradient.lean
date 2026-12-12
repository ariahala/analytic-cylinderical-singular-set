import Schauder.HarmonicMapFixedEstimate
import Schauder.Geometry.Link.Charts.LinkMetricTrace
import Schauder.Geometry.Link.Charts.LinkTangentFiber
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open Matrix Module
open scoped BigOperators InnerProductSpace

noncomputable section

/-- Raising the differential of a restricted ambient linear function gives its tangent projection. -/
theorem LinkAtlas.hmTranslation_eq_chartGradient (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ (P.param i).source) (c : Vec 3) :
    hmTangentProjection ((P.param i) p) c =
      ∑ a : Fin 2,
        (∑ b : Fin 2, (linkChartMetric (P.param i) p)⁻¹ a b *
          ⟪linkChartVector (P.param i) b p, c⟫_ℝ) •
        linkChartVector (P.param i) a p := by
  classical
  have hsphere (θ : hmSphere) : ‖θ.val‖ = 1 := by
    have h := Metric.mem_sphere.mp θ.property
    rwa [dist_zero_right] at h
  let r := ((P.param i) p).val
  let x (a : Fin 2) := linkChartVector (P.param i) a p
  let g := linkChartMetric (P.param i) p
  let R : Submodule ℝ (Vec 3) := ℝ ∙ r
  let W := Rᗮ
  have hunit : ‖r‖ = 1 := hsphere ((P.param i) p)
  have hr : r ≠ 0 := by
    intro h
    rw [h, norm_zero] at hunit
    exact zero_ne_one hunit
  have hrad (a : Fin 2) : ⟪r, x a⟫_ℝ = 0 :=
    P.inner_chartDerivative_radial_eq_zero hsphere hp (EuclideanSpace.single a 1)
  have mem_plane (v : Vec 3) (hv : ⟪r, v⟫_ℝ = 0) : v ∈ W := by
    change v ∈ Rᗮ
    rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
    rw [real_inner_smul_left, hv, mul_zero]
  let y (a : Fin 2) : W := ⟨x a, mem_plane (x a) (hrad a)⟩
  have hyval (a : Fin 2) : W.subtype (y a) = x a := rfl
  have hG : g.PosDef := P.posDef_chartMetric hp
  have hy : LinearIndependent ℝ y := by
    apply Fintype.linearIndependent_iff.mpr
    intro f hf
    have hx : ∑ a, f a • x a = 0 := by
      simpa only [map_sum, map_smul, map_zero, hyval] using congrArg W.subtype hf
    have hgf : g *ᵥ f = 0 := by
      funext a
      change (∑ b, ⟪x a, x b⟫_ℝ * f b) = 0
      calc
        _ = ⟪x a, ∑ b, f b • x b⟫_ℝ := by
          simp only [inner_sum, real_inner_smul_right, mul_comm]
        _ = 0 := by rw [hx, inner_zero_right]
    have hf₀ : f = 0 := by
      calc
        f = g⁻¹ *ᵥ (g *ᵥ f) := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul g hG.det_pos.ne'.isUnit,
            Matrix.one_mulVec]
        _ = 0 := by rw [hgf, Matrix.mulVec_zero]
    intro a
    exact congrFun hf₀ a
  have hdimR : finrank ℝ R = 1 := finrank_span_singleton hr
  have hdimV : finrank ℝ (Vec 3) = 3 :=
    (Module.finrank_eq_card_basis (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).trans
      (Fintype.card_fin 3)
  have hdim : finrank ℝ W = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal R
    change finrank ℝ R + finrank ℝ W = finrank ℝ (Vec 3) at h
    omega
  have hcard : Fintype.card (Fin 2) = finrank ℝ W := (Fintype.card_fin 2).trans hdim.symm
  let B : Basis (Fin 2) ℝ W := basisOfLinearIndependentOfCardEqFinrank hy hcard
  have hB (a : Fin 2) : B a = y a := by
    simp [B, basisOfLinearIndependentOfCardEqFinrank]
  have hGram : Matrix.gram ℝ B = g := by
    ext a b
    calc
      ⟪B a, B b⟫_ℝ = ⟪y a, y b⟫_ℝ := by rw [hB a, hB b]
      _ = g a b := rfl
  let v := hmTangentProjection ((P.param i) p) c
  have hself : ⟪r, r⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have hv : ⟪r, v⟫_ℝ = 0 := by
    change ⟪r, c - ⟪c, r⟫_ℝ • r⟫_ℝ = 0
    rw [inner_sub_right, real_inner_smul_right, hself, mul_one,
      real_inner_comm r c, sub_self]
  let z : W := ⟨v, mem_plane v hv⟩
  have hpair : (fun a => ⟪B a, z⟫_ℝ) = fun a => ⟪x a, c⟫_ℝ := by
    funext a
    rw [hB a]
    change ⟪x a, c - ⟪c, r⟫_ℝ • r⟫_ℝ = ⟪x a, c⟫_ℝ
    have hxr : ⟪x a, r⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hrad a
    rw [inner_sub_right, real_inner_smul_right, hxr, mul_zero, sub_zero]
  have hrepr := basis_repr_eq_inverse_gram_mulVec B z
  rw [hGram, hpair] at hrepr
  have hcoeff (a : Fin 2) : B.repr z a = ∑ b : Fin 2, g⁻¹ a b * ⟪x b, c⟫_ℝ :=
    congrFun hrepr a
  have hzval : W.subtype z = v := rfl
  have hsum := congrArg W.subtype (B.sum_repr z)
  simpa only [map_sum, map_smul, hcoeff, hB, hyval, hzval] using hsum.symm

end

end Schauder
