import Schauder.Geometry.Sphere.Jets.HmProjectedAmbientFieldFirstJet
import Schauder.Geometry.Sphere.Jets.HmAmbientTangentSecondChartJet
import Schauder.Geometry.Link.Charts.LinkCoordinateHessian

namespace Schauder

open Bundle Filter Manifold Module TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

set_option maxHeartbeats 2000000 in
theorem LinkAtlas.hmChartJet_two_projectedAmbientField
    (P : LinkAtlas 2 hmSphere) (G : Vec 3 → Vec 3) (hG : ContDiff ℝ 2 G)
    (i : Fin P.count) (p : Vec 2) (hp : p ∈ (P.param i).source)
    (a b : Fin 2) :
    let x := P.param i
    let θ := x p
    let v := linkChartVector x a p
    let w := linkChartVector x b p
    let D := fderiv ℝ G θ.val
    hmChartJet x (fun η => hmTangentProjection η (G η.val)) 2 p ![a, b] =
      hmTangentProjection θ ((fderiv ℝ (fderiv ℝ G) θ.val) v w) -
        ⟪v, w⟫_ℝ • hmTangentProjection θ (D θ.val) -
        ⟪D w, θ.val⟫_ℝ • v -
        (⟪D v, θ.val⟫_ℝ + ⟪G θ.val, v⟫_ℝ) • w := by
  intro x θ v w
  dsimp only
  let D : Vec 3 → Vec 3 →L[ℝ] Vec 3 := fderiv ℝ G
  let z (q : Vec 2) : Vec 3 := (x q).val
  let dir (j : Fin 2) : Vec 2 := EuclideanSpace.single j 1
  let E (j : Fin 2) (q : Vec 2) : Vec 3 := linkChartVector x j q
  let A := chartPartial a (E b) p
  let C := ∑ j : Fin 2, linkChristoffel x p a b j • E j p
  have hz₂ {q : Vec 2} (hq : q ∈ x.source) : ContDiffAt ℝ 2 z q :=
    (P.smooth_param i 2).contDiffAt (x.open_source.mem_nhds hq)
  have hz {q : Vec 2} (hq : q ∈ x.source) : DifferentiableAt ℝ z q :=
    (hz₂ hq).differentiableAt (by norm_num)
  have hE (j : Fin 2) : DifferentiableAt ℝ (E j) p :=
    (((hz₂ hp).fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hsphere (η : hmSphere) : ‖η.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp η.property
  have hunit : ⟪z p, z p⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, show ‖z p‖ = 1 from hsphere θ, one_pow]
  have hrad {q : Vec 2} (hq : q ∈ x.source) (j : Fin 2) :
      ⟪z q, E j q⟫_ℝ = 0 :=
    P.inner_chartDerivative_radial_eq_zero hsphere hq (dir j)

  let L : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
  have hInnerDiff {f g : Vec 2 → Vec 3}
      (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
      DifferentiableAt ℝ (fun q => ⟪f q, g q⟫_ℝ) p :=
    ((L.hasFDerivAt.comp p hf.hasFDerivAt).clm_apply hg.hasFDerivAt).differentiableAt
  have hInnerPartial {f g : Vec 2 → Vec 3}
      (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
      chartPartial a (fun q => ⟪f q, g q⟫_ℝ) p =
        ⟪f p, chartPartial a g p⟫_ℝ + ⟪chartPartial a f p, g p⟫_ℝ := by
    have hL : HasFDerivAt (fun q => L (f q)) (L.comp (fderiv ℝ f p)) p :=
      L.hasFDerivAt.comp p hf.hasFDerivAt
    exact congrArg (fun M : Vec 2 →L[ℝ] ℝ => M (dir a))
      (hL.clm_apply hg.hasFDerivAt).fderiv
  have hSubSmul {f g : Vec 2 → Vec 3} {s : Vec 2 → ℝ}
      (hf : DifferentiableAt ℝ f p) (hs : DifferentiableAt ℝ s p)
      (hg : DifferentiableAt ℝ g p) :
      chartPartial a (fun q => f q - s q • g q) p =
        chartPartial a f p - (s p • chartPartial a g p + chartPartial a s p • g p) := by
    have hF : HasFDerivAt (fun q => f q - s q • g q)
        (fderiv ℝ f p - (s p • fderiv ℝ g p + (fderiv ℝ s p).smulRight (g p))) p :=
      hf.hasFDerivAt.sub (hs.hasFDerivAt.smul hg.hasFDerivAt)
    change fderiv ℝ (fun q => f q - s q • g q) p (dir a) = _
    rw [hF.fderiv]
    rfl

  -- Differentiate radial orthogonality on the open chart source.
  have hArad : ⟪A, z p⟫_ℝ = -⟪v, w⟫_ℝ := by
    have heq : (fun q => ⟪z q, E b q⟫_ℝ) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact hrad hq b
    have hzero : chartPartial a (fun q => ⟪z q, E b q⟫_ℝ) p = 0 := by
      have hc : HasFDerivAt (fun _ : Vec 2 => (0 : ℝ)) (0 : Vec 2 →L[ℝ] ℝ) p :=
        hasFDerivAt_const _ _
      change fderiv ℝ (fun q => ⟪z q, E b q⟫_ℝ) p (dir a) = 0
      rw [heq.fderiv_eq, hc.fderiv, ContinuousLinearMap.zero_apply]
    have h := hInnerPartial (hz hp) (hE b)
    rw [hzero] at h
    change (0 : ℝ) = ⟪z p, A⟫_ℝ + ⟪v, w⟫_ℝ at h
    calc
      ⟪A, z p⟫_ℝ = ⟪z p, A⟫_ℝ := real_inner_comm (z p) A
      _ = -⟪v, w⟫_ℝ := by linarith only [h]

  -- Split the acceleration into radial and chart directions.
  let J := fderiv ℝ z p
  let K := fderiv ℝ (fun q : ℝ × Vec 2 => q.1 • z q.2) (1, p)
  have hKinj : Function.Injective K := P.injective_fderiv_coneChart hsphere hp
  have hdim : Module.finrank ℝ (ℝ × Vec 2) = Module.finrank ℝ (Vec 3) := by
    norm_num [Vec, Module.finrank_prod]
  have hKsurj : Function.Surjective K := by
    change Function.Surjective K.toLinearMap
    first
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hKinj
    | exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := K.toLinearMap) hdim).mp hKinj
    | apply LinearMap.surjective_of_injective_of_finrank_le <;>
        first | exact hKinj | exact hdim.ge
    | have hrange : K.toLinearMap.range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hKinj, hdim]
      exact LinearMap.range_eq_top.mp hrange
  obtain ⟨⟨r, t⟩, ht⟩ := hKsurj A
  have hAccel : A = r • z p + J t := by
    calc
      A = K (r, t) := ht.symm
      _ = _ := P.fderiv_coneChart_apply hp r t
  have hr : r = -⟪v, w⟫_ℝ := by
    have hj : ⟪J t, z p⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (P.inner_chartDerivative_radial_eq_zero hsphere hp t)
    have h := hArad
    rw [hAccel, inner_add_left, real_inner_smul_left, hunit, mul_one, hj, add_zero] at h
    exact h

  have hTangential : J t = C := by
    -- The induced Gram matrix gives the Christoffel coefficients of the
    -- tangential part by the inverse-Gram formula.
    letI := P.chartedSpace
    letI := P.isManifold
    let I := 𝓘(ℝ, Vec 2)
    letI : RiemannianBundle (fun η : hmSphere => TangentSpace I η) :=
      ⟨P.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
    let incl : hmSphere → Vec 3 := Subtype.val
    let B := ((P.mdifferentiable_param i).mfderiv hp).toLinearEquiv
    let e : Basis (Fin 2) ℝ (TangentSpace I θ) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map B
    let ξ : TangentSpace I θ := B t
    have he (j : Fin 2) : e j = P.coordinateField i j θ := by
      change mfderiv I I x p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j) =
        P.coordinateField i j (x p)
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (P.coordinateField_param hp j).symm
    have hGram : Matrix.gram ℝ e = linkChartMetric x p := by
      ext j k
      change ⟪e j, e k⟫_ℝ = _
      rw [he j, he k]
      change ⟪P.coordinateField i j ((P.param i) p),
        P.coordinateField i k ((P.param i) p)⟫_ℝ = _
      rw [P.coordinateField_param hp j, P.coordinateField_param hp k]
      exact P.inducedMetric_chart hp j k
    let M : TangentSpace I θ →ₗ[ℝ] Vec 3 := J.toLinearMap.comp B.symm.toLinearMap
    have hMe (j : Fin 2) : M (e j) = E j p := by
      let u := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j
      change J (B.symm (B u)) = E j p
      calc
        _ = J u := congrArg (fun y : Vec 2 => J y) (B.symm_apply_apply u)
        _ = E j p := by
          dsimp only [u]
          rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
    have hMξ : M ξ = J t :=
      congrArg (fun y : Vec 2 => J y) (B.symm_apply_apply t)
    have hExpand : (∑ j : Fin 2, e.repr ξ j • E j p) = J t := by
      have h := congrArg M (e.sum_repr ξ)
      change M (∑ j : Fin 2, e.repr ξ j • e j) = M ξ at h
      simpa only [map_sum, map_smul, hMe, hMξ] using h
    have hIncl (j : Fin 2) : mvfderiv I incl θ (e j) = E j p := by
      rw [he j]
      exact P.mvfderiv_coordinateField_param hp j (hz hp)
    have hInclξ : mvfderiv I incl θ ξ = J t := by
      have h := congrArg (fun y : TangentSpace I θ => mvfderiv I incl θ y) (e.sum_repr ξ)
      change mvfderiv I incl θ (∑ j : Fin 2, e.repr ξ j • e j) = mvfderiv I incl θ ξ at h
      rw [map_sum] at h
      simp only [map_smul, hIncl] at h
      exact h.symm.trans hExpand
    have hPair (j : Fin 2) : ⟪e j, ξ⟫_ℝ = ⟪A, E j p⟫_ℝ := by
      change ⟪mvfderiv I incl θ (e j), mvfderiv I incl θ ξ⟫_ℝ = _
      rw [hIncl j, hInclξ, hAccel, inner_add_left, real_inner_smul_left,
        hrad hp j, mul_zero, zero_add]
      exact real_inner_comm _ _
    have hCoeff (j : Fin 2) : e.repr ξ j = linkChristoffel x p a b j := by
      have h := congrFun (basis_repr_eq_inverse_gram_mulVec e ξ) j
      rw [hGram] at h
      change _ = ∑ k, (linkChartMetric x p)⁻¹ j k * ⟪e k, ξ⟫_ℝ at h
      rw [h]
      exact Finset.sum_congr rfl (fun k _ => congrArg (_ * ·) (hPair k))
    calc
      J t = ∑ j : Fin 2, e.repr ξ j • E j p := hExpand.symm
      _ = C := Finset.sum_congr rfl (fun j _ => by rw [hCoeff j])
  have hAcc : A = -(⟪v, w⟫_ℝ • z p) + C := by
    rw [hAccel, hr, hTangential, neg_smul]

  let proj (η : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection η
      map_add' := by
        intro u₁ u₂
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c u
        change hmTangentProjection η (c • u) = c • hmTangentProjection η u
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  let Q := proj θ
  have hQz : Q (z p) = 0 := by
    change z p - ⟪z p, z p⟫_ℝ • z p = 0
    rw [hunit, one_smul, sub_self]
  have hQE (j : Fin 2) : Q (E j p) = E j p := by
    have htj : ⟪E j p, z p⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (hrad hp j)
    change E j p - ⟪E j p, z p⟫_ℝ • z p = E j p
    rw [htj, zero_smul, sub_zero]
  have hQw : Q w = w := hQE b
  have hQA : Q A = C := by
    have hQC : Q C = C := by simp only [C, map_sum, map_smul, hQE]
    rw [hAcc]
    simp only [map_add, map_neg, map_smul, hQz, smul_zero, neg_zero, zero_add, hQC]
  have hDA : Q (D (z p) A) =
      -(⟪v, w⟫_ℝ • Q (D (z p) (z p))) + Q (D (z p) C) := by
    rw [hAcc]
    simp only [map_add, map_neg, map_smul]

  let U (η : hmSphere) := hmTangentProjection η (G η.val)
  let S (q : Vec 2) : ℝ := ⟪G (z q), z q⟫_ℝ
  let H := (fderiv ℝ D (z p)) v w
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hD : DifferentiableAt ℝ D (z p) :=
    ((hG.contDiffAt (x := z p)).fderiv_right (m := 1) (by norm_num)).differentiableAt
      (by norm_num)
  have hGz : DifferentiableAt ℝ (fun q => G (z q)) p :=
    (hGd (z p)).comp p (hz hp)
  have hGpartial : chartPartial a (fun q => G (z q)) p = D (z p) v :=
    congrArg (fun M : Vec 2 →L[ℝ] Vec 3 => M (dir a))
      ((hGd (z p)).hasFDerivAt.comp p (hz hp).hasFDerivAt).fderiv
  have hSd : DifferentiableAt ℝ S p := hInnerDiff hGz (hz hp)
  have hSa : chartPartial a S p = ⟪D (z p) v, z p⟫_ℝ + ⟪G (z p), v⟫_ℝ := by
    calc
      _ = ⟪G (z p), v⟫_ℝ + ⟪chartPartial a (fun q => G (z q)) p, z p⟫_ℝ :=
        hInnerPartial hGz (hz hp)
      _ = _ := by rw [hGpartial, add_comm]

  -- Freeze the second slot at p to apply the projected-field first-jet
  -- formula again. The remaining moving-slot term vanishes at p.
  let F (y : Vec 3) : Vec 3 := D y w
  let M (q : Vec 2) : Vec 3 := D (z q) (E b q - w)
  let B (q : Vec 2) := hmTangentProjection (x q) (F (z q))
  let R (q : Vec 2) := hmTangentProjection (x q) (M q)
  have hFd₀ : HasFDerivAt F
      ((ContinuousLinearMap.apply ℝ (Vec 3) w).comp (fderiv ℝ D (z p))) (z p) :=
    (ContinuousLinearMap.apply ℝ (Vec 3) w).hasFDerivAt.comp (z p) hD.hasFDerivAt
  have hBpartial : Q (chartPartial a B p) = Q H - ⟪D (z p) w, z p⟫_ℝ • v := by
    have h := P.hmChartJet_one_projectedAmbientField i F p hp hFd₀.differentiableAt a
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero] at h
    change Q (chartPartial a B p) =
      Q (fderiv ℝ F (z p) v) - ⟪D (z p) w, z p⟫_ℝ • v at h
    rw [hFd₀.fderiv] at h
    exact h
  have heSub : HasFDerivAt (fun q => E b q - w) (fderiv ℝ (E b) p) p := by
    have hc : HasFDerivAt (fun _ : Vec 2 => w) (0 : Vec 2 →L[ℝ] Vec 3) p :=
      hasFDerivAt_const _ _
    have hEq : E b - (fun _ : Vec 2 => w) = (fun q => E b q - w) :=
      funext fun q => Pi.sub_apply (E b) (fun _ => w) q
    rw [← hEq]
    simpa only [sub_zero] using (hE b).hasFDerivAt.sub hc
  have hM₀ := (hD.hasFDerivAt.comp p (hz hp).hasFDerivAt).clm_apply heSub
  have hMd : DifferentiableAt ℝ M p := hM₀.differentiableAt
  have hMp : M p = 0 := by
    change D (z p) (w - w) = 0
    rw [sub_self, map_zero]
  have hMa : chartPartial a M p = D (z p) A := by
    have h := congrArg (fun N : Vec 2 →L[ℝ] Vec 3 => N (dir a)) hM₀.fderiv
    change chartPartial a M p = D (z p) A + (fderiv ℝ D (z p) v) (w - w) at h
    simpa only [sub_self, map_zero, add_zero] using h
  have hProjDiff {f : Vec 2 → Vec 3} (hf : DifferentiableAt ℝ f p) :
      DifferentiableAt ℝ (fun q => hmTangentProjection (x q) (f q)) p :=
    hf.sub ((hInnerDiff hf (hz hp)).smul (hz hp))
  have hBd : DifferentiableAt ℝ B p :=
    hProjDiff (hFd₀.differentiableAt.comp p (hz hp))
  have hRd : DifferentiableAt ℝ R p := hProjDiff hMd
  have hRpartial : Q (chartPartial a R p) = Q (D (z p) A) := by
    let N (q : Vec 2) : ℝ := ⟪M q, z q⟫_ℝ
    have hNp : N p = 0 := by
      change ⟪M p, z p⟫_ℝ = 0
      rw [hMp, inner_zero_left]
    change Q (chartPartial a (fun q => M q - N q • z q) p) = _
    rw [hSubSmul hMd (hInnerDiff hMd (hz hp)) (hz hp), hMa]
    change Q (D (z p) A - (N p • v + chartPartial a N p • z p)) = _
    simp only [hNp, zero_smul, zero_add, map_sub, map_smul, hQz, smul_zero, sub_zero]

  let Jb (q : Vec 2) := hmChartJet x U 1 q (fun _ => b)
  have hLocal : Jb =ᶠ[𝓝 p] (fun q => B q + R q - S q • E b q) := by
    filter_upwards [x.open_source.mem_nhds hp] with q hq
    have h := P.hmChartJet_one_projectedAmbientField i G q hq (hGd (z q)) b
    change Jb q = proj (x q) (D (z q) (E b q)) - S q • E b q at h
    have hAdd : F (z q) + M q = D (z q) (E b q) := by
      change D (z q) w + D (z q) (E b q - w) = _
      rw [map_sub]
      abel
    change Jb q = proj (x q) (F (z q)) + proj (x q) (M q) - S q • E b q
    rw [h, ← hAdd, map_add]
  have hJetPartial : Q (chartPartial a Jb p) =
      (Q H - ⟪D (z p) w, z p⟫_ℝ • v) + Q (D (z p) A) -
        (S p • C + (⟪D (z p) v, z p⟫_ℝ + ⟪G (z p), v⟫_ℝ) • w) := by
    have hEq := congrArg (fun N : Vec 2 →L[ℝ] Vec 3 => N (dir a)) hLocal.fderiv_eq
    change chartPartial a Jb p = chartPartial a (fun q => B q + R q - S q • E b q) p at hEq
    have hBREq : B + R = (fun q => B q + R q) :=
      funext fun q => Pi.add_apply B R q
    have hBR : DifferentiableAt ℝ (fun q => B q + R q) p := by
      rw [← hBREq]
      exact hBd.add hRd
    have hAdd : chartPartial a (fun q => B q + R q) p =
        chartPartial a B p + chartPartial a R p := by
      have h := (hBd.hasFDerivAt.add hRd.hasFDerivAt).fderiv
      rw [hBREq] at h
      change fderiv ℝ (fun q => B q + R q) p (dir a) =
        fderiv ℝ B p (dir a) + fderiv ℝ R p (dir a)
      rw [h, ContinuousLinearMap.add_apply]
    rw [hEq, hSubSmul hBR hSd (hE b), hAdd]
    change Q (chartPartial a B p + chartPartial a R p -
      (S p • A + chartPartial a S p • w)) = _
    simp only [map_sub, map_add, map_smul, hBpartial, hRpartial, hQA, hSa, hQw]

  -- The Christoffel combination from the moving frame is exactly the
  -- covariant-slot correction.
  have hSlot :
      (∑ j : Fin 2, linkChristoffel x p a b j • hmChartJet x U 1 p (fun _ => j)) =
        Q (D (z p) C) - S p • C := by
    have hFirst (j : Fin 2) : hmChartJet x U 1 p (fun _ => j) =
        Q (D (z p) (E j p)) - S p • E j p :=
      P.hmChartJet_one_projectedAmbientField i G p hp (hGd (z p)) j
    calc
      _ = ∑ j : Fin 2, (linkChristoffel x p a b j • Q (D (z p) (E j p)) -
          S p • (linkChristoffel x p a b j • E j p)) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hFirst j, smul_sub, smul_comm (linkChristoffel x p a b j) (S p)]
      _ = _ := by
        simp only [C, map_sum, map_smul, Finset.sum_sub_distrib, Finset.smul_sum]
  have hTwo : hmChartJet x U 2 p (Fin.cases a (fun _ => b)) =
      Q (chartPartial a Jb p) -
        ∑ j : Fin 2, linkChristoffel x p a b j • hmChartJet x U 1 p (fun _ => j) := by
    let J₁ : Fin 1 → Fin 2 := fun _ => b
    have hUpdate (j : Fin 2) : Function.update J₁ 0 j = fun _ => j := by
      funext k
      have hk : k = 0 := Subsingleton.elim _ _
      subst k
      exact Function.update_self 0 j J₁
    change Q (chartPartial a (fun q => hmChartJet x U 1 q J₁) p) -
      (∑ k : Fin 1, ∑ j : Fin 2, linkChristoffel x p a (J₁ k) j •
        hmChartJet x U 1 p (Function.update J₁ k j)) = _
    simp only [Fin.sum_univ_one, hUpdate] <;> rfl
  have hSlots : (![a, b] : Fin 2 → Fin 2) = Fin.cases a (fun _ => b) := by
    funext j
    fin_cases j <;> rfl
  change hmChartJet x U 2 p ![a, b] =
    Q H - ⟪v, w⟫_ℝ • Q (D (z p) (z p)) - ⟪D (z p) w, z p⟫_ℝ • v -
      (⟪D (z p) v, z p⟫_ℝ + ⟪G (z p), v⟫_ℝ) • w
  rw [hSlots, hTwo, hJetPartial, hSlot, hDA]
  abel

end

end Schauder
