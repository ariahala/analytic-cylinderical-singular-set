import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

theorem LinkAtlas.linkChartJet_two_inner_product_rule
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u v : SmoothNormalSection A) (c : Fin A.count)
    (p : Vec l) (hp : p ∈ (A.param c).source) (i j : Fin l) :
    let x : Vec l → Γ := A.param c
    let e : Fin l → Vec l := fun a => EuclideanSpace.single a 1
    let f : Vec l → ℝ := fun q => ⟪u.val (x q), v.val (x q)⟫_ℝ
    fderiv ℝ (fun q => fderiv ℝ f q (e j)) p (e i) -
        ∑ b : Fin l, linkChristoffel x p i j b * fderiv ℝ f p (e b) =
      ⟪linkChartJet x u.val 2 p ![i, j], (v.val (x p)).val⟫_ℝ +
      ⟪linkChartJet x u.val 1 p (fun _ => j),
        linkChartJet x v.val 1 p (fun _ => i)⟫_ℝ +
      ⟪linkChartJet x u.val 1 p (fun _ => i),
        linkChartJet x v.val 1 p (fun _ => j)⟫_ℝ +
      ⟪(u.val (x p)).val, linkChartJet x v.val 2 p ![i, j]⟫_ℝ := by
  intro x e f
  let U (q : Vec l) : Vec d := (u.val (x q)).val
  let V (q : Vec l) : Vec d := (v.val (x q)).val
  let N (q : Vec l) := sphericalNormalFiber Γ (x q)
  let J (w : SmoothNormalSection A) (a : Fin l) (q : Vec l) :=
    linkChartJet x w.val 1 q (fun _ => a)
  have hf : f = (fun q => ⟪U q, V q⟫_ℝ) := rfl
  have hfirst (w : SmoothNormalSection A) (a : Fin l) (q : Vec l) :
      J w a q = (N q).starProjection (chartPartial a (fun r => (w.val (x r)).val) q) :=
    linkChartJet_one_eq x w.val q (fun _ => a)
  have hnormal (w : SmoothNormalSection A) (a : Fin l) (q : Vec l) :
      J w a q ∈ N q := by
    rw [hfirst, ← Submodule.coe_orthogonalProjectionOnto_apply]
    exact ((N q).orthogonalProjectionOnto _).property
  have hproj (q : Vec l) (w z : Vec d) (hw : w ∈ N q) :
      ⟪w, (N q).starProjection z⟫_ℝ = ⟪w, z⟫_ℝ := by
    have hz : z - (N q).starProjection z ∈ (N q)ᗮ := by
      first
      | exact (N q).sub_starProjection_mem_orthogonal z
      | exact (N q).sub_orthogonalProjectionOnto_mem_orthogonal z
    rw [Submodule.mem_orthogonal] at hz
    have hzero : ⟪w, z - (N q).starProjection z⟫_ℝ = 0 := by
      first
      | exact hz w hw
      | exact (real_inner_comm _ _).trans (hz w hw)
    rw [inner_sub_right] at hzero
    exact (sub_eq_zero.mp hzero).symm
  have hpair (q : Vec l) (a : Fin l) (W Z : Vec l → Vec d)
      (hW : DifferentiableAt ℝ W q) (hZ : DifferentiableAt ℝ Z q)
      (hWn : W q ∈ N q) (hZn : Z q ∈ N q) :
      chartPartial a (fun r => ⟪W r, Z r⟫_ℝ) q =
        ⟪(N q).starProjection (chartPartial a W q), Z q⟫_ℝ +
        ⟪W q, (N q).starProjection (chartPartial a Z q)⟫_ℝ := by
    have hleft :
        ⟪(N q).starProjection (chartPartial a W q), Z q⟫_ℝ =
          ⟪chartPartial a W q, Z q⟫_ℝ :=
      (real_inner_comm _ _).trans ((hproj q _ _ hZn).trans (real_inner_comm _ _))
    rw [hleft, hproj q _ _ hWn]
    have hD := (HasFDerivAt.inner ℝ hW.hasFDerivAt hZ.hasFDerivAt).fderiv
    have ha := congrArg (fun T : Vec l →L[ℝ] ℝ => T (EuclideanSpace.single a 1)) hD
    unfold chartPartial
    first
    | exact ha
    | exact ha.trans (add_comm _ _)
    | simpa only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, add_comm] using ha
  have hU (q : Vec l) (hq : q ∈ (A.param c).source) : DifferentiableAt ℝ U q :=
    ((u.property c 1).contDiffAt ((A.param c).open_source.mem_nhds hq)).differentiableAt
      (by decide)
  have hV (q : Vec l) (hq : q ∈ (A.param c).source) : DifferentiableAt ℝ V q :=
    ((v.property c 1).contDiffAt ((A.param c).open_source.mem_nhds hq)).differentiableAt
      (by decide)
  have hscalar (q : Vec l) (hq : q ∈ (A.param c).source) (a : Fin l) :
      chartPartial a f q = ⟪J u a q, V q⟫_ℝ + ⟪U q, J v a q⟫_ℝ := by
    rw [hf, hfirst u a q, hfirst v a q]
    exact hpair q a U V (hU q hq) (hV q hq) (u.val (x q)).property (v.val (x q)).property
  have hnear := (A.param c).open_source.mem_nhds hp
  have hJdiff (w : SmoothNormalSection A) (a : Fin l) : DifferentiableAt ℝ (J w a) p :=
    ((A.contDiffOn_linkChartJet hsphere w c 1 (fun _ => a) 1).contDiffAt hnear).differentiableAt
      (by decide)
  let L (q : Vec l) := ⟪J u j q, V q⟫_ℝ
  let R (q : Vec l) := ⟪U q, J v j q⟫_ℝ
  have hlocal : chartPartial j f =ᶠ[𝓝 p] (fun q => L q + R q) := by
    filter_upwards [hnear] with q hq
    exact hscalar q hq j
  have hL : DifferentiableAt ℝ L p :=
    (HasFDerivAt.inner ℝ (hJdiff u j).hasFDerivAt (hV p hp).hasFDerivAt).differentiableAt
  have hR : DifferentiableAt ℝ R p :=
    (HasFDerivAt.inner ℝ (hU p hp).hasFDerivAt (hJdiff v j).hasFDerivAt).differentiableAt
  have hsplit :
      chartPartial i (chartPartial j f) p = chartPartial i L p + chartPartial i R p := by
    have hD := (hL.hasFDerivAt.add hR.hasFDerivAt).congr_of_eventuallyEq hlocal
    change fderiv ℝ (chartPartial j f) p (e i) =
      fderiv ℝ L p (e i) + fderiv ℝ R p (e i)
    rw [hD.fderiv, ContinuousLinearMap.add_apply]
  let D (w : SmoothNormalSection A) :=
    (N p).starProjection (chartPartial i (J w j) p)
  have hleft : chartPartial i L p = ⟪D u, V p⟫_ℝ + ⟪J u j p, J v i p⟫_ℝ := by
    simpa only [D, hfirst v i p] using
      hpair p i (J u j) V (hJdiff u j) (hV p hp)
        (hnormal u j p) (v.val (x p)).property
  have hright : chartPartial i R p = ⟪J u i p, J v j p⟫_ℝ + ⟪U p, D v⟫_ℝ := by
    simpa only [D, hfirst u i p] using
      hpair p i U (J v j) (hU p hp) (hJdiff v j)
        (u.val (x p)).property (hnormal v j p)
  have hzero : (![i, j] : Fin 2 → Fin l) 0 = i := by
    first | rfl | simp
  have hone : (![i, j] : Fin 2 → Fin l) 1 = j := by
    first | rfl | simp
  have hsecond (w : SmoothNormalSection A) :
      linkChartJet x w.val 2 p ![i, j] =
        D w - ∑ b : Fin l, linkChristoffel x p i j b • J w b p := by
    have hj : J w j = (fun q =>
        (N q).starProjection (chartPartial j (fun r => (w.val (x r)).val) q)) :=
      funext (hfirst w j)
    simpa only [D, hj, hfirst, hzero, hone] using
      linkChartJet_two_eq x w.val p (![i, j] : Fin 2 → Fin l)
  have hcorrection :
      (∑ b : Fin l, linkChristoffel x p i j b * chartPartial b f p) =
        (∑ b : Fin l, linkChristoffel x p i j b * ⟪J u b p, V p⟫_ℝ) +
        (∑ b : Fin l, linkChristoffel x p i j b * ⟪U p, J v b p⟫_ℝ) := by
    simp only [hscalar p hp, mul_add, Finset.sum_add_distrib]
  change chartPartial i (chartPartial j f) p -
      (∑ b : Fin l, linkChristoffel x p i j b * chartPartial b f p) =
    ⟪linkChartJet x u.val 2 p ![i, j], V p⟫_ℝ +
    ⟪J u j p, J v i p⟫_ℝ + ⟪J u i p, J v j p⟫_ℝ +
    ⟪U p, linkChartJet x v.val 2 p ![i, j]⟫_ℝ
  rw [hsplit, hleft, hright, hcorrection, hsecond u, hsecond v]
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right]
  ring

end Schauder
