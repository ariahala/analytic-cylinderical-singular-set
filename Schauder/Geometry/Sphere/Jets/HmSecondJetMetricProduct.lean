import Schauder.Geometry.Sphere.Jets.HmFirstJetMetricProduct
import Schauder.Geometry.Sphere.Jets.HmAllOrderTangentChartJetSmooth

namespace Schauder

open Filter Topology
open scoped BigOperators ContDiff InnerProductSpace Manifold

noncomputable section

theorem LinkAtlas.hmChartJet_two_inner_product_rule
    (P : LinkAtlas 2 hmSphere) (u v : hmSphere → Vec 3)
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (hv : ∀ θ : hmSphere, ⟪v θ, θ.val⟫_ℝ = 0)
    (i : Fin P.count)
    (hsu : ∀ m : ℕ, ContDiffOn ℝ m (fun p => u ((P.param i) p)) (P.param i).source)
    (hsv : ∀ m : ℕ, ContDiffOn ℝ m (fun p => v ((P.param i) p)) (P.param i).source)
    (p : Vec 2) (hp : p ∈ (P.param i).source) (a b : Fin 2) :
    let x : Vec 2 → hmSphere := P.param i
    let F : Vec 2 → ℝ := fun q => ⟪u (x q), v (x q)⟫_ℝ
    let I : Fin 2 → Fin 2 := Fin.cons a (fun _ : Fin 1 => b)
    chartPartial a (chartPartial b F) p -
        (∑ c : Fin 2, linkChristoffel x p a b c * chartPartial c F p) =
      ⟪hmChartJet x u 2 p I, v (x p)⟫_ℝ +
      ⟪u (x p), hmChartJet x v 2 p I⟫_ℝ +
      ⟪hmChartJet x u 1 p (fun _ => a), hmChartJet x v 1 p (fun _ => b)⟫_ℝ +
      ⟪hmChartJet x u 1 p (fun _ => b), hmChartJet x v 1 p (fun _ => a)⟫_ℝ := by
  intro x F I
  let J (w : hmSphere → Vec 3) (d : Fin 2) (q : Vec 2) :=
    hmChartJet x w 1 q (fun _ => d)
  have hnear := (P.param i).open_source.mem_nhds hp
  have hfirst (w : hmSphere → Vec 3) (d : Fin 2) (q : Vec 2) :
      J w d q =
        hmTangentProjection (x q) (chartPartial d (fun r => w (x r)) q) := by
    simp [J, hmChartJet]
  have hdiff (w : hmSphere → Vec 3)
      (hw : ContDiffOn ℝ 1 (fun q => w (x q)) (P.param i).source)
      (q : Vec 2) (hq : q ∈ (P.param i).source) :
      DifferentiableAt ℝ (fun r => w (x r)) q :=
    (hw.contDiffAt ((P.param i).open_source.mem_nhds hq)).differentiableAt (by decide)
  have hscalar (q : Vec 2) (hq : q ∈ (P.param i).source) (d : Fin 2) :
      chartPartial d F q =
        ⟪J u d q, v (x q)⟫_ℝ + ⟪u (x q), J v d q⟫_ℝ := by
    have hd : Fin.cons d Fin.elim0 = (fun _ : Fin 1 => d) := by
      funext k
      have hk : k = 0 := by
        apply Fin.ext
        have hlt : k.val < 1 := k.isLt
        change k.val = 0
        omega
      subst k
      simp
    simpa only [chartPartial, F, J, hd] using
      hmChartJet_one_inner_product_rule x u v q d
        (hdiff u (hsu 1) q hq) (hdiff v (hsv 1) q hq) (hu (x q)) (hv (x q))
  have hX : ContDiffAt ℝ 1 (fun q : Vec 2 => (x q).val) p := by
    letI := P.chartedSpace
    letI := P.isManifold
    have hXM : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞
        (fun q : Vec 2 => (x q).val) p :=
      (P.contMDiff_subtype_val (x p)).comp p (P.contMDiffAt_param hp)
    exact contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hXM) 1
  have hJdiff (w : hmSphere → Vec 3)
      (hw : ∀ m : ℕ, ContDiffOn ℝ m (fun q => w (x q)) (P.param i).source)
      (d : Fin 2) : DifferentiableAt ℝ (J w d) p := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ (fun q => w (x q))) p :=
      ((hw (1 + 1)).contDiffAt hnear).fderiv_right (by exact_mod_cast le_rfl)
    have hpartial : ContDiffAt ℝ 1 (chartPartial d (fun q => w (x q))) p :=
      hD.clm_apply contDiffAt_const
    have hinner : ContDiffAt ℝ 1
        (fun q => ⟪chartPartial d (fun r => w (x r)) q, (x q).val⟫_ℝ) p := by
      apply ContDiffAt.inner
      · exact hpartial
      · exact hX
    have hJ : ContDiffAt ℝ 1 (J w d) p := by
      rw [show J w d = (fun q =>
        hmTangentProjection (x q) (chartPartial d (fun r => w (x r)) q)) from
          funext (hfirst w d)]
      exact hpartial.sub (hinner.smul hX)
    exact hJ.differentiableAt (by decide)
  have hunit : ⟪(x p).val, (x p).val⟫_ℝ = 1 := by
    have hs : (x p).val ∈ Metric.sphere (0 : Vec 3) 1 := (x p).property
    have hn : ‖(x p).val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hs
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hJtan (w : hmSphere → Vec 3) (d : Fin 2) :
      ⟪J w d p, (x p).val⟫_ℝ = 0 := by
    rw [hfirst]
    simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
      hunit, mul_one, sub_self]
  have hprojLeft (z w : Vec 3) (ht : ⟪w, (x p).val⟫_ℝ = 0) :
      ⟪hmTangentProjection (x p) z, w⟫_ℝ = ⟪z, w⟫_ℝ := by
    have hr : ⟪(x p).val, w⟫_ℝ = 0 := (real_inner_comm _ _).trans ht
    simp only [hmTangentProjection, inner_sub_left, real_inner_smul_left,
      hr, mul_zero, sub_zero]
  have hprojRight (w z : Vec 3) (ht : ⟪w, (x p).val⟫_ℝ = 0) :
      ⟪w, hmTangentProjection (x p) z⟫_ℝ = ⟪w, z⟫_ℝ := by
    simp only [hmTangentProjection, inner_sub_right, inner_smul_right,
      ht, mul_zero, sub_zero]
  have hpair (A B : Vec 2 → Vec 3)
      (hA : DifferentiableAt ℝ A p) (hB : DifferentiableAt ℝ B p)
      (hAt : ⟪A p, (x p).val⟫_ℝ = 0) (hBt : ⟪B p, (x p).val⟫_ℝ = 0) :
      chartPartial a (fun q => ⟪A q, B q⟫_ℝ) p =
        ⟪hmTangentProjection (x p) (chartPartial a A p), B p⟫_ℝ +
        ⟪A p, hmTangentProjection (x p) (chartPartial a B p)⟫_ℝ := by
    rw [hprojLeft _ _ hBt, hprojRight _ _ hAt]
    unfold chartPartial
    rw [(HasFDerivAt.inner ℝ hA.hasFDerivAt hB.hasFDerivAt).fderiv]
    simp only [ContinuousLinearMap.comp_apply]
    first
    | rfl
    | exact add_comm _ _
  let L : Vec 2 → ℝ := fun q => ⟪J u b q, v (x q)⟫_ℝ
  let R : Vec 2 → ℝ := fun q => ⟪u (x q), J v b q⟫_ℝ
  have hnearF : chartPartial b F =ᶠ[𝓝 p] (fun q => L q + R q) := by
    filter_upwards [hnear] with q hq
    exact hscalar q hq b
  have hUp := hdiff u (hsu 1) p hp
  have hVp := hdiff v (hsv 1) p hp
  have hUj := hJdiff u hsu b
  have hVj := hJdiff v hsv b
  have hL : DifferentiableAt ℝ L p :=
    (HasFDerivAt.inner ℝ hUj.hasFDerivAt hVp.hasFDerivAt).differentiableAt
  have hR : DifferentiableAt ℝ R p :=
    (HasFDerivAt.inner ℝ hUp.hasFDerivAt hVj.hasFDerivAt).differentiableAt
  have hsplit : chartPartial a (chartPartial b F) p =
      chartPartial a L p + chartPartial a R p := by
    have hadd := hL.hasFDerivAt.add hR.hasFDerivAt
    have hFderiv := hadd.congr_of_eventuallyEq hnearF
    change (fderiv ℝ (chartPartial b F) p) (EuclideanSpace.single a 1) =
      (fderiv ℝ L p) (EuclideanSpace.single a 1) +
        (fderiv ℝ R p) (EuclideanSpace.single a 1)
    simp only [hFderiv.fderiv, ContinuousLinearMap.add_apply]
  let D (w : hmSphere → Vec 3) :=
    hmTangentProjection (x p) (chartPartial a (J w b) p)
  have hleft : chartPartial a L p =
      ⟪D u, v (x p)⟫_ℝ + ⟪J u b p, J v a p⟫_ℝ := by
    simpa only [D, hfirst v a p] using
      hpair (J u b) (fun q => v (x q)) hUj hVp (hJtan u b) (hv (x p))
  have hright : chartPartial a R p =
      ⟪J u a p, J v b p⟫_ℝ + ⟪u (x p), D v⟫_ℝ := by
    simpa only [D, hfirst u a p] using
      hpair (fun q => u (x q)) (J v b) hUp hVj (hu (x p)) (hJtan v b)
  have hIzero : I 0 = a := by simp [I]
  have htail : (fun k : Fin 1 => I k.succ) = (fun _ => b) := by
    funext k
    simp [I]
  have hupdate (c : Fin 2) :
      Function.update (fun _ : Fin 1 => b) 0 c = (fun _ => c) := by
    funext k
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    simp
  have hsecond (w : hmSphere → Vec 3) :
      hmChartJet x w 2 p I =
        D w - ∑ c : Fin 2, linkChristoffel x p a b c • J w c p := by
    change
      hmTangentProjection (x p)
          (chartPartial (I 0) (fun q => hmChartJet x w 1 q (fun k => I k.succ)) p) -
        (∑ k : Fin 1, ∑ c : Fin 2, linkChristoffel x p (I 0) (I k.succ) c •
          hmChartJet x w 1 p (Function.update (fun l => I l.succ) k c)) = _
    rw [hIzero, Fin.sum_univ_one]
    have hb : I (Fin.succ (0 : Fin 1)) = b := congrFun htail 0
    rw [hb, htail]
    simp only [hupdate, D, J]
  have hcorrection :
      (∑ c : Fin 2, linkChristoffel x p a b c * chartPartial c F p) =
        (∑ c : Fin 2, linkChristoffel x p a b c * ⟪J u c p, v (x p)⟫_ℝ) +
        (∑ c : Fin 2, linkChristoffel x p a b c * ⟪u (x p), J v c p⟫_ℝ) := by
    simp only [hscalar p hp, mul_add, Finset.sum_add_distrib]
  rw [hsplit, hleft, hright, hcorrection, hsecond u, hsecond v]
  change _ =
    ⟪D u - (∑ c : Fin 2, linkChristoffel x p a b c • J u c p), v (x p)⟫_ℝ +
    ⟪u (x p), D v - (∑ c : Fin 2, linkChristoffel x p a b c • J v c p)⟫_ℝ +
    ⟪J u a p, J v b p⟫_ℝ + ⟪J u b p, J v a p⟫_ℝ
  simp only [inner_sub_left, inner_sub_right, sum_inner, inner_sum,
    real_inner_smul_left, inner_smul_right]
  ring

end

end Schauder
