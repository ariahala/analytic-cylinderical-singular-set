import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace

namespace Schauder

open Filter
open scoped BigOperators ContDiff InnerProductSpace Manifold Topology

noncomputable section

/-- The scalar Hessian of the squared norm splits into the paired second normal jet and the product of first normal jets. -/
theorem LinkAtlas.chart_hessian_sq_norm_smoothNormalSection
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (c : Fin A.count) (p : Vec l) (hp : p ∈ (A.param c).source) (i j : Fin l) :
    let x : Vec l → Γ := A.param c
    let U : Vec l → Vec d := fun q => (u.val (x q)).val
    let F : Vec l → ℝ := fun q => ⟪U q, U q⟫_ℝ
    chartPartial i (chartPartial j F) p -
        (∑ b : Fin l, linkChristoffel x p i j b * chartPartial b F p) =
      2 * (⟪linkChartJet x u.val 2 p ![i, j], U p⟫_ℝ +
        ⟪linkChartJet x u.val 1 p (fun _ => i),
          linkChartJet x u.val 1 p (fun _ => j)⟫_ℝ) := by
  intro x U F
  let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
  let D (a : Fin l) (q : Vec l) := linkChartJet x u.val 1 q (fun _ => a)
  have hD (a : Fin l) (q : Vec l) : D a q = P q (chartPartial a U q) :=
    linkChartJet_one_eq x u.val q (fun _ => a)
  have hU_mem (q : Vec l) : U q ∈ sphericalNormalFiber Γ (x q) :=
    (u.val (x q)).property
  have hD_mem (a : Fin l) (q : Vec l) : D a q ∈ sphericalNormalFiber Γ (x q) := by
    rw [hD]
    exact ((sphericalNormalFiber Γ (x q)).orthogonalProjectionOnto
      (chartPartial a U q)).property
  -- In a pairing with a fixed normal vector, the projection can be inserted
  -- in the other slot: the discarded component belongs to the orthogonal complement.
  have hpair (q : Vec l) (w v : Vec d) (hw : w ∈ sphericalNormalFiber Γ (x q)) :
      ⟪w, v⟫_ℝ = ⟪w, P q v⟫_ℝ := by
    have hv := (sphericalNormalFiber Γ (x q)).sub_starProjection_mem_orthogonal v
    change ∀ z ∈ sphericalNormalFiber Γ (x q), ⟪z, v - P q v⟫_ℝ = 0 at hv
    exact sub_eq_zero.mp (by simpa only [inner_sub_right] using hv w hw)
  have hpair_left (q : Vec l) (w v : Vec d) (hw : w ∈ sphericalNormalFiber Γ (x q)) :
      ⟪v, w⟫_ℝ = ⟪P q v, w⟫_ℝ := by
    calc
      ⟪v, w⟫_ℝ = ⟪w, v⟫_ℝ := by apply real_inner_comm
      _ = ⟪w, P q v⟫_ℝ := hpair q w v hw
      _ = ⟪P q v, w⟫_ℝ := by apply real_inner_comm
  have hpartial_inner (f g : Vec l → Vec d) (q : Vec l) (a : Fin l)
      (hf : DifferentiableAt ℝ f q) (hg : DifferentiableAt ℝ g q) :
      chartPartial a (fun t => ⟪f t, g t⟫_ℝ) q =
        ⟪chartPartial a f q, g q⟫_ℝ + ⟪f q, chartPartial a g q⟫_ℝ := by
    have h := HasFDerivAt.inner ℝ hf.hasFDerivAt hg.hasFDerivAt
    unfold chartPartial
    rw [h.fderiv]
    simp [real_inner_comm (g q), add_comm]
  have hfirst (a : Fin l) (q : Vec l) (hq : q ∈ (A.param c).source) :
      chartPartial a F q = 2 * ⟪D a q, U q⟫_ℝ := by
    have hu : DifferentiableAt ℝ U q :=
      ((u.property c 1).contDiffAt ((A.param c).open_source.mem_nhds hq)).differentiableAt
        (by norm_num)
    change chartPartial a (fun t => ⟪U t, U t⟫_ℝ) q = _
    rw [hpartial_inner U U q a hu hu,
      hpair_left q (U q) (chartPartial a U q) (hU_mem q),
      hpair q (U q) (chartPartial a U q) (hU_mem q), ← hD a q, two_mul]
    have hcomm : ⟪U q, D a q⟫_ℝ = ⟪D a q, U q⟫_ℝ := by
      apply real_inner_comm
    rw [hcomm]
  -- The manifold smoothness theorem gives differentiability in the chart
  -- chosen at x p. Recover those coordinates locally from the given chart.
  have hu : DifferentiableAt ℝ U p := by
    let _ := A.chartedSpace
    let θ := x p
    let k := (A.covers θ).choose
    let X := A.param k
    have hθ : θ ∈ X.target := (A.covers θ).choose_spec
    let r := X.symm θ
    have hr : r ∈ X.source := X.map_target hθ
    let W (t : Vec l) := (u.val (X t)).val
    have hm : ContMDiff (𝓘(ℝ, Vec l)) (𝓘(ℝ, Vec d)) ∞
        (fun a : Γ => (u.val a).val) :=
      SmoothNormalSection.contMDiff_ambient A u
    have hW := (contMDiffAt_iff.mp (hm θ)).2
    change ContDiffWithinAt ℝ ∞ W (Set.range (𝓘(ℝ, Vec l))) r at hW
    have hmodel : Set.range (𝓘(ℝ, Vec l)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro t
      exact ⟨t, rfl⟩
    rw [hmodel, contDiffWithinAt_univ] at hW
    let f (t : Vec l) := (X t).val
    let J := fderiv ℝ f r
    let L := J.toLinearMap.leftInverse.toContinuousLinearMap
    have hL (v : Vec l) : L (J v) = v :=
      LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (A.regular_param k r hr)) v
    have hf : ContDiffAt ℝ 2 f r :=
      (A.smooth_param k 2).contDiffAt (X.open_source.mem_nhds hr)
    let g := L ∘ f
    have hg : ContDiffAt ℝ 2 g r := L.contDiff.contDiffAt.comp r hf
    let idE := ContinuousLinearEquiv.refl ℝ (Vec l)
    have hgD : HasFDerivAt g idE.toContinuousLinearMap r := by
      convert L.hasFDerivAt.comp r (hf.differentiableAt (by norm_num)).hasFDerivAt using 1
      apply ContinuousLinearMap.ext
      intro v
      exact (hL v).symm
    have h₂ : (2 : WithTop ℕ∞) ≠ 0 := by norm_num
    let e := hg.toOpenPartialHomeomorph g hgD h₂
    have he : r ∈ e.source := hg.mem_toOpenPartialHomeomorph_source hgD h₂
    let z (t : Vec l) := L (x t).val
    have hz₀ : z p = g r :=
      congrArg (fun a : Γ => L a.val) (X.right_inv hθ).symm
    have hz : DifferentiableAt ℝ z p :=
      L.hasFDerivAt.differentiableAt.comp p
        (((A.smooth_param c 1).contDiffAt ((A.param c).open_source.mem_nhds hp)).differentiableAt
          (by norm_num))
    have heInv : DifferentiableAt ℝ e.symm (z p) := by
      rw [hz₀]
      exact (hg.to_localInverse hgD h₂).differentiableAt (by norm_num)
    have hcoord₀ : (e.symm ∘ z) p = r := by
      change e.symm (z p) = r
      rw [hz₀]
      exact e.left_inv he
    have hWd : DifferentiableAt ℝ W ((e.symm ∘ z) p) := by
      rw [hcoord₀]
      exact hW.differentiableAt (by simp)
    have hx : ContinuousAt x p := (A.param c).continuousAt hp
    have hη : ContinuousAt (fun t => X.symm (x t)) p :=
      (X.continuousAt_symm hθ).comp hx
    have hsource : ∀ᶠ t in 𝓝 p, X.symm (x t) ∈ e.source :=
      hη (e.open_source.mem_nhds he)
    have htarget : ∀ᶠ t in 𝓝 p, x t ∈ X.target :=
      hx (X.open_target.mem_nhds hθ)
    have hEq : U =ᶠ[𝓝 p] (W ∘ (e.symm ∘ z)) := by
      filter_upwards [hsource, htarget] with t ht htX
      have hz_eq : e (X.symm (x t)) = z t :=
        congrArg (fun a : Γ => L a.val) (X.right_inv htX)
      change U t = W (e.symm (z t))
      rw [← hz_eq, e.left_inv ht]
      unfold W U
      rw [X.right_inv htX]
    exact (((hWd.comp p (heInv.comp p hz)).hasFDerivAt).congr_of_eventuallyEq hEq).differentiableAt
  have hDj : DifferentiableAt ℝ (D j) p :=
    ((A.contDiffOn_linkChartJet hsphere u c 1 (fun _ => j) 1).contDiffAt
      ((A.param c).open_source.mem_nhds hp)).differentiableAt (by norm_num)
  let G (q : Vec l) : ℝ := ⟪D j q, U q⟫_ℝ
  have hlocal : chartPartial j F =ᶠ[𝓝 p] (fun q => 2 * G q) := by
    filter_upwards [(A.param c).open_source.mem_nhds hp] with q hq
    exact hfirst j q hq
  have hG : HasFDerivAt G (fderiv ℝ G p) p :=
    (HasFDerivAt.inner ℝ hDj.hasFDerivAt hu.hasFDerivAt).differentiableAt.hasFDerivAt
  have hscalar : chartPartial i (chartPartial j F) p = 2 * chartPartial i G p := by
    have h := (hG.const_mul (2 : ℝ)).congr_of_eventuallyEq hlocal
    simp only [chartPartial, h.fderiv, ContinuousLinearMap.smul_apply, smul_eq_mul]
  have hdiff : chartPartial i (chartPartial j F) p =
      2 * (⟪P p (chartPartial i (D j) p), U p⟫_ℝ + ⟪D i p, D j p⟫_ℝ) := by
    rw [hscalar]
    change 2 * chartPartial i (fun q => ⟪D j q, U q⟫_ℝ) p = _
    rw [hpartial_inner (D j) U p i hDj hu,
      hpair_left p (U p) (chartPartial i (D j) p) (hU_mem p),
      hpair p (D j p) (chartPartial i U p) (hD_mem j p), ← hD i p]
    have hcomm : ⟪D j p, D i p⟫_ℝ = ⟪D i p, D j p⟫_ℝ := by
      apply real_inner_comm
    rw [hcomm]
  have htwo : linkChartJet x u.val 2 p ![i, j] =
      P p (chartPartial i (D j) p) -
        ∑ b : Fin l, linkChristoffel x p i j b • D b p := by
    have hzero : (![i, j] : Fin 2 → Fin l) 0 = i := rfl
    have hone : (![i, j] : Fin 2 → Fin l) 1 = j := rfl
    rw [linkChartJet_two_eq]
    simp only [hzero, hone]
    have hDj_fun : (fun q => P q (chartPartial j U q)) = D j :=
      (funext (hD j)).symm
    change P p (chartPartial i (fun q => P q (chartPartial j U q)) p) -
      (∑ b : Fin l, linkChristoffel x p i j b • P p (chartPartial b U p)) = _
    rw [hDj_fun]
    simp only [hD]
  have hcorr : (∑ b : Fin l, linkChristoffel x p i j b * chartPartial b F p) =
      2 * ⟪∑ b : Fin l, linkChristoffel x p i j b • D b p, U p⟫_ℝ := by
    rw [sum_inner, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hfirst b p hp, real_inner_smul_left]
    ring
  change chartPartial i (chartPartial j F) p -
      (∑ b : Fin l, linkChristoffel x p i j b * chartPartial b F p) =
    2 * (⟪linkChartJet x u.val 2 p ![i, j], U p⟫_ℝ + ⟪D i p, D j p⟫_ℝ)
  rw [hdiff, hcorr, htwo, inner_sub_left]
  ring

end

end Schauder
