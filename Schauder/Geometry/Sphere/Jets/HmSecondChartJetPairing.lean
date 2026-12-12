import Schauder.Geometry.Sphere.LowModes.HmRotationChartJet
import Schauder.Geometry.Link.Jacobi.LinkJacobiProjectionFormula
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open scoped BigOperators ContDiff InnerProductSpace Manifold

/-- Pairing the second tangent jet with a tangent vector leaves an ambient
second partial, the Christoffel correction, and the sphere projection term. -/
theorem LinkAtlas.inner_hmChartJet_two_eq (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ (P.param i).source)
    (u : hmSphere → Vec 3) (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ContDiffOn ℝ 2 (fun q => u ((P.param i) q)) (P.param i).source)
    (a b : Fin 2) (w : Vec 3) (hw : ⟪w, ((P.param i) p).val⟫_ℝ = 0) :
    let x : Vec 2 → hmSphere := P.param i
    let U : Vec 2 → Vec 3 := fun q => u (x q)
    ⟪hmChartJet x u 2 p ![a, b], w⟫_ℝ =
      ⟪chartPartial a (chartPartial b U) p, w⟫_ℝ -
        (∑ c : Fin 2, linkChristoffel x p a b c * ⟪chartPartial c U p, w⟫_ℝ) +
        ⟪U p, linkChartVector x b p⟫_ℝ * ⟪linkChartVector x a p, w⟫_ℝ := by
  intro x U
  let z (q : Vec 2) : Vec 3 := (x q).val
  let D (c : Fin 2) : Vec 2 → Vec 3 := chartPartial c U
  let dir (c : Fin 2) : Vec 2 := EuclideanSpace.single c 1
  let s (q : Vec 2) : ℝ := ⟪D b q, z q⟫_ℝ
  let L : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
  letI := P.chartedSpace
  letI := P.isManifold
  have hzM : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ z p :=
    (P.contMDiff_subtype_val (x p)).comp p (P.contMDiffAt_param hp)
  have hzSmooth : ContDiffAt ℝ ∞ z p := by
    have h := (contMDiffAt_iff.mp hzM).2
    change ContDiffWithinAt ℝ ∞ z (Set.range (𝓘(ℝ, Vec 2))) p at h
    exact h.contDiffAt (by simp)
  have hz : DifferentiableAt ℝ z p := hzSmooth.differentiableAt (by simp)
  have hU : ContDiffAt ℝ 2 U p :=
    hsmooth.contDiffAt ((P.param i).open_source.mem_nhds hp)
  have hUd : DifferentiableAt ℝ U p := hU.differentiableAt (by norm_num)
  have hDb : DifferentiableAt ℝ (D b) p :=
    ((hU.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hvec (c : Fin 2) : chartPartial c z p = linkChartVector x c p := rfl
  have hrad : s p = -⟪U p, linkChartVector x b p⟫_ℝ := by
    have hL : HasFDerivAt (fun q => L (U q)) (L.comp (fderiv ℝ U p)) p :=
      L.hasFDerivAt.comp p hUd.hasFDerivAt
    have h := congrArg (fun F : Vec 2 →L[ℝ] ℝ => F (dir b))
      (hL.clm_apply hz.hasFDerivAt).fderiv
    have hzero : (fun q => L (U q) (z q)) = fun _ => (0 : ℝ) :=
      funext fun q => hu (x q)
    have hconst : HasFDerivAt (fun _ : Vec 2 => (0 : ℝ)) (0 : Vec 2 →L[ℝ] ℝ) p :=
      hasFDerivAt_const _ _
    rw [hzero, hconst.fderiv] at h
    change (0 : ℝ) = ⟪U p, chartPartial b z p⟫_ℝ + s p at h
    rw [hvec b] at h
    linarith only [h]
  have hs : DifferentiableAt ℝ s p :=
    ((L.hasFDerivAt.comp p hDb.hasFDerivAt).clm_apply hz.hasFDerivAt).differentiableAt
  have hproj :
      chartPartial a (fun q => hmTangentProjection (x q) (D b q)) p =
        chartPartial a (D b) p -
          (s p • chartPartial a z p + chartPartial a s p • z p) := by
    have h := congrArg (fun F : Vec 2 →L[ℝ] Vec 3 => F (dir a))
      (hDb.hasFDerivAt.sub (hs.hasFDerivAt.smul hz.hasFDerivAt)).fderiv
    change chartPartial a (fun q => hmTangentProjection (x q) (D b q)) p = _ at h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] at h
    first
    | exact h
    | rw [add_comm (s p • chartPartial a z p) (chartPartial a s p • z p)]
      exact h
  have hOne (q : Vec 2) (J : Fin 1 → Fin 2) :
      hmChartJet x u 1 q J = hmTangentProjection (x q) (D (J 0) q) := by
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, D, U]
  have hTwo : hmChartJet x u 2 p ![a, b] =
      hmTangentProjection (x p)
        (chartPartial a (fun q => hmTangentProjection (x q) (D b q)) p) -
        ∑ c : Fin 2, linkChristoffel x p a b c • hmTangentProjection (x p) (D c p) := by
    have ha : (![a, b] : Fin 2 → Fin 2) 0 = a := rfl
    have hb : (![a, b] : Fin 2 → Fin 2) (Fin.succ (0 : Fin 1)) = b := rfl
    rw [hmChartJet]
    simp only [Fin.sum_univ_one, hOne, Function.update_self, ha, hb]
  have hwz : ⟪z p, w⟫_ℝ = 0 := (real_inner_comm _ _).trans hw
  have hPair (v : Vec 3) : ⟪hmTangentProjection (x p) v, w⟫_ℝ = ⟪v, w⟫_ℝ := by
    change ⟪v - ⟪v, z p⟫_ℝ • z p, w⟫_ℝ = _
    simp only [inner_sub_left, real_inner_smul_left, hwz, mul_zero, sub_zero]
  rw [hTwo, inner_sub_left, hPair, hproj]
  simp only [sum_inner, hPair, inner_sub_left, inner_add_left, real_inner_smul_left,
    hwz, mul_zero, add_zero, hrad, hvec a, neg_mul, sub_neg_eq_add]
  exact add_sub_right_comm _ _ _

end Schauder
