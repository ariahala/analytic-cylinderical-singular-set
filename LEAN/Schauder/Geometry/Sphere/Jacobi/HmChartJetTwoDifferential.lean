import Schauder.Geometry.Sphere.Sobolev.HmTangentProjectionCLM
import Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets

/-! The second tangent covariant jet has the ordinary chart Hessian as its principal part. -/

namespace Schauder

open Filter Set
open scoped ContDiff InnerProductSpace Topology

open private hmChartJet_cons hmTangentProjectionLM
  from Schauder.Geometry.Sphere.Sobolev.HmAllOrderTangentFrameJets

private theorem chartPartial_clm_apply {L : Vec 2 → Vec 3 →L[ℝ] Vec 3} {f : Vec 2 → Vec 3}
    {p : Vec 2} (hL : DifferentiableAt ℝ L p) (hf : DifferentiableAt ℝ f p) (a : Fin 2) :
    chartPartial a (fun q => L q (f q)) p =
      (chartPartial a L p) (f p) + L p (chartPartial a f p) := by
  have h := congrArg (fun M : Vec 2 →L[ℝ] Vec 3 => M (EuclideanSpace.single a 1))
    (hL.hasFDerivAt.clm_apply hf.hasFDerivAt).fderiv
  simpa only [chartPartial, add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, add_comm] using h

private theorem chartPartial_proj_of_fixed {L : Vec 2 → Vec 3 →L[ℝ] Vec 3} {f : Vec 2 → Vec 3}
    {p : Vec 2} (hL : DifferentiableAt ℝ L p) (hf : DifferentiableAt ℝ f p)
    (hfix : (fun q => L q (f q)) =ᶠ[𝓝 p] f) (a : Fin 2) :
    L p (chartPartial a f p) = chartPartial a f p - (chartPartial a L p) (f p) := by
  have h := chartPartial_clm_apply hL hf a
  rw [show chartPartial a (fun q => L q (f q)) p = chartPartial a f p from
    congrArg (fun M : Vec 2 →L[ℝ] Vec 3 => M (EuclideanSpace.single a 1)) hfix.fderiv_eq] at h
  calc
    _ = (chartPartial a L p (f p) + L p (chartPartial a f p)) - (chartPartial a L p) (f p) := by abel
    _ = _ := by rw [← h]

private theorem chartPartial_differentiableAt {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : Vec 2 → V} {p : Vec 2} (hf : ContDiffAt ℝ 2 f p) (a : Fin 2) :
    DifferentiableAt ℝ (chartPartial a f) p :=
  ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt (by norm_num)

/-- Expanding the projection on tangent jets gives a full ambient Hessian
plus smooth first- and zero-order coefficients. -/
theorem LinkAtlas.hmChartJet_two_eq_differential (A : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (i : Fin A.count) {p : Vec 2} (hp : p ∈ (A.param i).source) (a b : Fin 2) :
    let x := A.param i
    let F (q : Vec 2) := u (x q)
    let P (q : Vec 2) := hmTangentProjectionCLM (x q)
    let B (c : Fin 2) := chartPartial c P
    hmChartJet x u 2 p (Fin.cons a (fun _ => b)) =
      chartPartial a (chartPartial b F) p - B b p (chartPartial a F p) - B a p (chartPartial b F p) -
      (∑ c : Fin 2, linkChristoffel x p a b c • chartPartial c F p) +
      (B a p (B b p (F p)) - (chartPartial a (B b) p) (F p) +
        ∑ c : Fin 2, linkChristoffel x p a b c • B c p (F p)) := by
  intro x F P B
  let W (c : Fin 2) (q : Vec 2) := hmChartJet x u 1 q (fun _ => c)
  have hFix (q : Vec 2) {v : Vec 3} (hv : ⟪v, (x q).val⟫_ℝ = 0) : P q v = v := by
    change hmTangentProjectionCLM (x q) v = v
    rw [hmTangentProjectionCLM_apply, hmTangentProjection, hv, zero_smul, sub_zero]
  have hPdiff (q : Vec 2) (hq : q ∈ x.source) (m : ℕ) : ContDiffAt ℝ m P q :=
    contDiffAt_hmTangentProjectionCLM A hq m
  have hFdiff (q : Vec 2) (hq : q ∈ x.source) (m : ℕ) : ContDiffAt ℝ m F q :=
    (hsmooth i m).contDiffAt (x.open_source.mem_nhds hq)
  have hW (q : Vec 2) (hq : q ∈ x.source) (c : Fin 2) : W c q = chartPartial c F q - B c q (F q) := by
    have he : W c q = P q (chartPartial c F q) := by
      simp only [W, hmChartJet, Fin.sum_univ_zero, sub_zero, P, hmTangentProjectionCLM_apply, F]
    rw [he]
    exact chartPartial_proj_of_fixed ((hPdiff q hq 1).differentiableAt one_ne_zero)
      ((hFdiff q hq 1).differentiableAt one_ne_zero)
      (Eventually.of_forall fun z => hFix z (htan (x z))) c
  have hP₁ : DifferentiableAt ℝ P p := (hPdiff p hp 1).differentiableAt one_ne_zero
  have hF₁ : DifferentiableAt ℝ F p := (hFdiff p hp 1).differentiableAt one_ne_zero
  have hB₁ : DifferentiableAt ℝ (B b) p := chartPartial_differentiableAt (hPdiff p hp 2) b
  have hFD : DifferentiableAt ℝ (chartPartial b F) p :=
    chartPartial_differentiableAt (hFdiff p hp 2) b
  have hWB : W b =ᶠ[𝓝 p] fun q => chartPartial b F q - B b q (F q) := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    exact hW q hq b
  have hdiffW : DifferentiableAt ℝ (W b) p :=
    (hFD.sub (hB₁.clm_apply hF₁)).congr_of_eventuallyEq hWB
  have hderivW : chartPartial a (W b) p =
      chartPartial a (chartPartial b F) p - ((chartPartial a (B b) p) (F p) + B b p (chartPartial a F p)) := by
    have hchange : chartPartial a (W b) p = chartPartial a
        (fun q => chartPartial b F q - B b q (F q)) p :=
      congrArg (fun M : Vec 2 →L[ℝ] Vec 3 => M (EuclideanSpace.single a 1)) hWB.fderiv_eq
    rw [hchange, ← chartPartial_clm_apply hB₁ hF₁ a]
    change fderiv ℝ (chartPartial b F - (fun q => B b q (F q))) p (EuclideanSpace.single a 1) = _
    rw [fderiv_sub hFD (hB₁.clm_apply hF₁), sub_apply]
    rfl
  have hPderivW : P p (chartPartial a (W b) p) = chartPartial a (W b) p - B a p (W b p) :=
    chartPartial_proj_of_fixed hP₁ hdiffW
      (Eventually.of_forall fun q => hFix q (hmChartJet_inner_radial x u htan 1 q _)) a
  have hslot (c : Fin 2) : Function.update (fun _ : Fin 1 => b) 0 c = fun _ => c := by
    funext j
    have h : j = 0 := Fin.eq_zero j
    rw [h, Function.update_self]
  have hsecond : hmChartJet x u 2 p (Fin.cons a (fun _ : Fin 1 => b)) =
      P p (chartPartial a (W b) p) - (∑ c : Fin 2, linkChristoffel x p a b c • W c p) := by
    rw [hmChartJet_cons]
    simp only [Fin.sum_univ_one, hslot]
    change hmTangentProjection (x p) (chartPartial a (W b) p) - _ = _
    simp only [P, W, hmTangentProjectionCLM_apply]
  rw [hsecond, hPderivW, hderivW, hW p hp b]
  simp only [hW p hp, map_sub, smul_sub, Finset.sum_sub_distrib]
  abel

end Schauder
