import Schauder.HarmonicMapFixedEstimate
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open scoped InnerProductSpace

/-- The covariant derivative of a projected constant vector on the unit sphere. -/
theorem hmChartJet_one_translation (P : LinkAtlas 2 hmSphere) (i : Fin P.count)
    (p : Vec 2) (hp : p ∈ (P.param i).source) (c : Vec 3) (I : Fin 1 → Fin 2) :
    hmChartJet (P.param i) (fun θ => hmTangentProjection θ c) 1 p I =
      (-⟪c, ((P.param i) p).val⟫_ℝ) • linkChartVector (P.param i) (I 0) p := by
  let f (q : Vec 2) : Vec 3 := ((P.param i) q).val
  let J := fderiv ℝ f p
  let e := EuclideanSpace.single (I 0) (1 : ℝ)
  let r := f p
  let v := linkChartVector (P.param i) (I 0) p
  let a := ⟪c, r⟫_ℝ
  let b := ⟪c, v⟫_ℝ
  have hv : J e = v := rfl
  have hf : HasFDerivAt f J p :=
    ((P.smooth_param i 1).contDiffAt ((P.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ c
  have hL : HasFDerivAt (fun q => ⟪c, f q⟫_ℝ) (L.comp J) p := by
    change HasFDerivAt (L ∘ f) (L.comp J) p
    exact L.hasFDerivAt.comp p hf
  have hD : HasFDerivAt (fun q => c - ⟪c, f q⟫_ℝ • f q)
      (0 - (a • J + (L.comp J).smulRight r)) p :=
    (hasFDerivAt_const (x := p) c).sub (hL.smul hf)
  have hpartial :
      chartPartial (I 0) (fun q => hmTangentProjection ((P.param i) q) c) p =
        0 - (a • v + b • r) := by
    change fderiv ℝ (fun q => c - ⟪c, f q⟫_ℝ • f q) p e = _
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.zero_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply, hv, L,
      innerSL_apply_apply, b]
  have hsphere (θ : hmSphere) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hrr : ⟪r, r⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖r‖ = 1 from hsphere ((P.param i) p), one_pow]
  have hvr : ⟪v, r⟫_ℝ = 0 := by
    calc
      ⟪v, r⟫_ℝ = ⟪r, v⟫_ℝ := real_inner_comm _ _
      _ = 0 := by
        rw [← hv]
        exact P.inner_chartDerivative_radial_eq_zero hsphere hp e
  have hinner : ⟪(0 : Vec 3) - (a • v + b • r), r⟫_ℝ = -b := by
    rw [inner_sub_left, inner_zero_left, inner_add_left]
    simp only [real_inner_smul_left, hvr, hrr, mul_zero, mul_one, zero_add, zero_sub]
  simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [hpartial]
  change (0 - (a • v + b • r)) - ⟪(0 : Vec 3) - (a • v + b • r), r⟫_ℝ • r =
    (-a) • v
  simp only [hinner, neg_smul]
  abel

end Schauder
