import Schauder.Geometry.Sphere.LowModes.HmTranslationFirstChartJet
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open scoped InnerProductSpace

noncomputable section

theorem LinkAtlas.hmChartJet_one_projectedAmbientField
    (P : LinkAtlas 2 hmSphere) (i : Fin P.count) (F : Vec 3 → Vec 3)
    (p : Vec 2) (hp : p ∈ (P.param i).source)
    (hF : DifferentiableAt ℝ F (P.param i p).val) (a : Fin 2) :
    hmChartJet (P.param i) (fun θ : hmSphere => hmTangentProjection θ (F θ.val))
        1 p (fun _ => a) =
      hmTangentProjection (P.param i p)
        (fderiv ℝ F (P.param i p).val (linkChartVector (P.param i) a p)) -
      ⟪F (P.param i p).val, (P.param i p).val⟫_ℝ • linkChartVector (P.param i) a p := by
  let x (q : Vec 2) : Vec 3 := ((P.param i) q).val
  let r := x p
  let J := fderiv ℝ x p
  let e := EuclideanSpace.single a (1 : ℝ)
  let v := linkChartVector (P.param i) a p
  have hv : J e = v := rfl
  have hx : HasFDerivAt x J p :=
    ((P.smooth_param i 1).contDiffAt ((P.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  let g (q : Vec 2) := F (x q)
  let D := fderiv ℝ F r
  have hg : HasFDerivAt g (D.comp J) p := hF.hasFDerivAt.comp p hx
  let s (q : Vec 2) : ℝ := ⟪g q, x q⟫_ℝ
  have hs : DifferentiableAt ℝ s p := by
    change DifferentiableAt ℝ (fun q => ⟪g q, x q⟫_ℝ) p
    apply DifferentiableAt.inner
    · exact hg.differentiableAt
    · exact hx.differentiableAt
  let S := fderiv ℝ s p
  let w := D v
  let b := S e
  have hD : HasFDerivAt (fun q => g q - s q • x q)
      (D.comp J - (s p • J + S.smulRight r)) p :=
    hg.sub (hs.hasFDerivAt.smul hx)
  have hpartial :
      chartPartial a (fun q => hmTangentProjection ((P.param i) q) (F ((P.param i) q).val)) p =
        w - (s p • v + b • r) := by
    change fderiv ℝ (fun q => g q - s q • x q) p e = _
    rw [hD.fderiv]
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.smulRight_apply, hv, w, b]
  have hsphere (θ : hmSphere) : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  have hrr : ⟪r, r⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖r‖ = 1 from hsphere (P.param i p), one_pow]
  have hvr : ⟪v, r⟫_ℝ = 0 := by
    calc
      ⟪v, r⟫_ℝ = ⟪r, v⟫_ℝ := real_inner_comm _ _
      _ = 0 := by
        rw [← hv]
        exact P.inner_chartDerivative_radial_eq_zero hsphere hp e
  have hinner : ⟪w - (s p • v + b • r), r⟫_ℝ = ⟪w, r⟫_ℝ - b := by
    rw [inner_sub_left, inner_add_left]
    simp only [real_inner_smul_left, hvr, hrr, mul_zero, mul_one, zero_add]
  simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [hpartial]
  change (w - (s p • v + b • r)) - ⟪w - (s p • v + b • r), r⟫_ℝ • r =
    (w - ⟪w, r⟫_ℝ • r) - s p • v
  rw [hinner, sub_smul]
  abel

end

end Schauder
