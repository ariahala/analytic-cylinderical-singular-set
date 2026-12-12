import Schauder.Geometry.Sphere.Jets.HmSecondChartJetPairing
import Schauder.Geometry.Link.Charts.LinkCoordinateHessian
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

open Bundle Filter Manifold Module TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

set_option maxHeartbeats 1000000 in

/-- The second covariant jet of an ambient extension tangent along the unit sphere. -/
theorem LinkAtlas.hmChartJet_two_ambient_tangent
    (P : LinkAtlas 2 hmSphere) (i : Fin P.count) {p : Vec 2}
    (hp : p ∈ (P.param i).source) (U : Vec 3 → Vec 3)
    (htan : ∀ θ : hmSphere, ⟪U θ.val, θ.val⟫_ℝ = 0)
    (hU : ContDiffAt ℝ 2 U ((P.param i) p).val) (a b : Fin 2) :
    let θ := (P.param i) p
    let V := fun j : Fin 2 => linkChartVector (P.param i) j p
    hmChartJet (P.param i) (fun η => U η.val) 2 p (Fin.cases a (fun _ => b)) =
      hmTangentProjection θ
        (fderiv ℝ (fun z => fderiv ℝ U z (V b)) θ.val (V a)) -
      ⟪V a, V b⟫_ℝ • hmTangentProjection θ (fderiv ℝ U θ.val θ.val) +
      ⟪U θ.val, V b⟫_ℝ • V a := by
  intro θ V
  let x := P.param i
  let z (q : Vec 2) : Vec 3 := (x q).val
  let F (q : Vec 2) : Vec 3 := U (z q)
  let dir (j : Fin 2) : Vec 2 := EuclideanSpace.single j 1
  let E (j : Fin 2) (q : Vec 2) : Vec 3 := linkChartVector x j q
  let A := chartPartial a (E b) p
  let D := fderiv ℝ U
  let H := fderiv ℝ (fun y => D y (V b)) (z p) (V a)
  let C := ∑ j : Fin 2, linkChristoffel x p a b j • V j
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

  have hInnerPartial {f g : Vec 2 → Vec 3}
      (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (j : Fin 2) :
      chartPartial j (fun q => ⟪f q, g q⟫_ℝ) p =
        ⟪f p, chartPartial j g p⟫_ℝ + ⟪chartPartial j f p, g p⟫_ℝ := by
    let L : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
    have hL : HasFDerivAt (fun q => L (f q)) (L.comp (fderiv ℝ f p)) p :=
      L.hasFDerivAt.comp p hf.hasFDerivAt
    have h := congrArg (fun M : Vec 2 →L[ℝ] ℝ => M (dir j))
      (hL.clm_apply hg.hasFDerivAt).fderiv
    exact h
  have hZeroPartial {s : Vec 2 → ℝ} (j : Fin 2)
      (hs : s =ᶠ[𝓝 p] (fun _ => (0 : ℝ))) : chartPartial j s p = 0 := by
    have h₀ : HasFDerivAt (fun _ : Vec 2 => (0 : ℝ)) (0 : Vec 2 →L[ℝ] ℝ) p :=
      hasFDerivAt_const _ _
    change fderiv ℝ s p (dir j) = 0
    rw [hs.fderiv_eq, h₀.fderiv, ContinuousLinearMap.zero_apply]

  -- Differentiate the radial orthogonality of the chart frame.
  have hArad : ⟪A, z p⟫_ℝ = -⟪V a, V b⟫_ℝ := by
    have heq : (fun q => ⟪z q, E b q⟫_ℝ) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact hrad hq b
    have h := hInnerPartial (hz hp) (hE b) a
    rw [hZeroPartial a heq] at h
    change (0 : ℝ) = ⟪z p, A⟫_ℝ + ⟪V a, V b⟫_ℝ at h
    calc
      ⟪A, z p⟫_ℝ = ⟪z p, A⟫_ℝ := real_inner_comm (z p) A
      _ = -⟪V a, V b⟫_ℝ := by linarith only [h]

  -- The cone chart splits the acceleration into radial and chart directions.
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
  obtain ⟨⟨r, v⟩, hv⟩ := hKsurj A
  have hAccel : A = r • z p + J v := by
    calc
      A = K (r, v) := hv.symm
      _ = _ := P.fderiv_coneChart_apply hp r v
  have hr : r = -⟪V a, V b⟫_ℝ := by
    have hj : ⟪J v, z p⟫_ℝ = 0 :=
      (real_inner_comm _ _).trans (P.inner_chartDerivative_radial_eq_zero hsphere hp v)
    rw [hAccel, inner_add_left, real_inner_smul_left, hunit, mul_one, hj, add_zero] at hArad
    exact hArad

  -- Recover the tangential coefficients using the coordinate Hessian's
  -- inverse Gram formula for the induced metric.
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
  let w : TangentSpace I θ := B v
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
  have hB (t : Vec 2) : B.symm (B t) = t :=
    LinearEquiv.symm_apply_apply B t
  have hMe (j : Fin 2) : M (e j) = V j := by
    let t := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j
    change J (B.symm (B t)) = V j
    calc
      _ = J t := congrArg (fun y : Vec 2 => J y) (hB t)
      _ = V j := by
        dsimp only [t]
        rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
  have hMw : M w = J v :=
    congrArg (fun y : Vec 2 => J y) (hB v)
  have hExpand : (∑ j : Fin 2, e.repr w j • V j) = J v := by
    have h := congrArg M (e.sum_repr w)
    change M (∑ j : Fin 2, e.repr w j • e j) = M w at h
    simpa only [map_sum, map_smul, hMe, hMw] using h
  have hIncl (j : Fin 2) : mvfderiv I incl θ (e j) = V j := by
    rw [he j]
    exact P.mvfderiv_coordinateField_param hp j (hz hp)
  have hInclW : mvfderiv I incl θ w = J v := by
    have h := congrArg (fun y : TangentSpace I θ => mvfderiv I incl θ y) (e.sum_repr w)
    change mvfderiv I incl θ (∑ j : Fin 2, e.repr w j • e j) = mvfderiv I incl θ w at h
    rw [map_sum] at h
    simp only [map_smul, hIncl] at h
    exact h.symm.trans hExpand
  have hPair (j : Fin 2) : ⟪e j, w⟫_ℝ = ⟪A, V j⟫_ℝ := by
    change ⟪mvfderiv I incl θ (e j), mvfderiv I incl θ w⟫_ℝ = _
    rw [hIncl j, hInclW, hAccel, inner_add_left, real_inner_smul_left,
      show ⟪z p, V j⟫_ℝ = 0 from hrad hp j, mul_zero, zero_add]
    exact real_inner_comm _ _
  have hCoeff (j : Fin 2) : e.repr w j = linkChristoffel x p a b j := by
    have h := congrFun (basis_repr_eq_inverse_gram_mulVec e w) j
    rw [hGram] at h
    change _ = ∑ k, (linkChartMetric x p)⁻¹ j k * ⟪e k, w⟫_ℝ at h
    rw [h]
    exact Finset.sum_congr rfl (fun k _ => congrArg (_ * ·) (hPair k))
  have hTangential : J v = C := by
    calc
      J v = ∑ j : Fin 2, e.repr w j • V j := hExpand.symm
      _ = C := Finset.sum_congr rfl (fun j _ => by rw [hCoeff j])
  have hAccSub : A - C = -(⟪V a, V b⟫_ℝ • z p) := by
    rw [hAccel, hr, hTangential, neg_smul, add_sub_cancel_right]

  have hUd : DifferentiableAt ℝ U (z p) := hU.differentiableAt (by norm_num)
  have hD : DifferentiableAt ℝ D (z p) :=
    (hU.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hF : ContDiffAt ℝ 2 F p := hU.comp p (hz₂ hp)
  have hUn : ∀ᶠ y in 𝓝 (z p), DifferentiableAt ℝ U y := by
    first
    | exact hU.eventually_differentiableAt (by norm_num)
    | exact hU.eventually_differentiableAt
    | have h : ∀ᶠ y in 𝓝 (z p), ContDiffAt ℝ 2 U y := by
        first
        | exact hU.eventually (by simp)
        | exact hU.eventually
        | exact hU.eventually_contDiffAt (by simp)
        | exact hU.eventually_contDiffAt
      exact h.mono (fun _ hy => hy.differentiableAt (by norm_num))
    | have h : ∃ t ∈ 𝓝 (z p), ContDiffOn ℝ 2 U t := by
        first
        | exact (contDiffAt_iff_contDiffOn (by simp)).mp hU
        | exact contDiffAt_iff_contDiffOn.mp hU
      obtain ⟨t, ht, hUt⟩ := h
      obtain ⟨o, hot, ho, hpo⟩ := mem_nhds_iff.mp ht
      filter_upwards [ho.mem_nhds hpo] with y hy
      exact ((hUt.mono hot).contDiffAt (ho.mem_nhds hy)).differentiableAt (by norm_num)
  have hFirst {q : Vec 2} (hq : q ∈ x.source) (hqU : DifferentiableAt ℝ U (z q))
      (j : Fin 2) : chartPartial j F q = D (z q) (E j q) :=
    congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (dir j))
      (hqU.hasFDerivAt.comp q (hz hq).hasFDerivAt).fderiv
  have hFirstP (j : Fin 2) : chartPartial j F p = D (z p) (V j) :=
    hFirst hp hUd j
  have hFixed :
      H = fderiv ℝ D (z p) (V a) (V b) :=
    congrArg (fun L : Vec 3 →L[ℝ] Vec 3 => L (V a))
      ((ContinuousLinearMap.apply ℝ (Vec 3) (V b)).hasFDerivAt.comp (z p)
        hD.hasFDerivAt).fderiv
  have hApplied : chartPartial a (fun q => D (z q) (E b q)) p = H + D (z p) A := by
    have h := congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (dir a))
      ((hD.hasFDerivAt.comp p (hz hp).hasFDerivAt).clm_apply (hE b).hasFDerivAt).fderiv
    change chartPartial a (fun q => D (z q) (E b q)) p =
      D (z p) A + fderiv ℝ D (z p) (V a) (V b) at h
    calc
      _ = D (z p) A + fderiv ℝ D (z p) (V a) (V b) := h
      _ = H + D (z p) A := by rw [hFixed, add_comm]
  have hSecond : chartPartial a (chartPartial b F) p = H + D (z p) A := by
    have hnear : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ U (z q) :=
      (hz hp).continuousAt hUn
    have heq : chartPartial b F =ᶠ[𝓝 p] (fun q => D (z q) (E b q)) := by
      filter_upwards [x.open_source.mem_nhds hp, hnear] with q hq hqU
      exact hFirst hq hqU b
    calc
      chartPartial a (chartPartial b F) p =
          chartPartial a (fun q => D (z q) (E b q)) p :=
        congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (dir a)) heq.fderiv_eq
      _ = H + D (z p) A := hApplied

  -- As in the second-jet pairing, the derivative of the first projection
  -- contributes a tangential term and a radial term killed by the next projection.
  let s (q : Vec 2) : ℝ := ⟪chartPartial b F q, z q⟫_ℝ
  have hFdiff : DifferentiableAt ℝ F p := hF.differentiableAt (by norm_num)
  have hDb : DifferentiableAt ℝ (chartPartial b F) p :=
    ((hF.fderiv_right (m := 1) (by norm_num)).clm_apply
      contDiffAt_const).differentiableAt (by norm_num)
  have hsFirst : s p = ⟪D (z p) (V b), z p⟫_ℝ := by
    change ⟪chartPartial b F p, z p⟫_ℝ = _
    rw [hFirstP b]
  have hRadialFirst : ⟪D (z p) (V b), z p⟫_ℝ = -⟪U (z p), V b⟫_ℝ := by
    have heq : (fun q => ⟪F q, z q⟫_ℝ) =ᶠ[𝓝 p] (fun _ => (0 : ℝ)) :=
      Eventually.of_forall (fun q => htan (x q))
    have h := hInnerPartial hFdiff (hz hp) b
    rw [hZeroPartial b heq] at h
    change (0 : ℝ) = ⟪U (z p), V b⟫_ℝ + s p at h
    rw [hsFirst] at h
    linarith only [h]
  have hsd : DifferentiableAt ℝ s p := by
    let L : Vec 3 →L[ℝ] Vec 3 →L[ℝ] ℝ := innerSL ℝ
    exact ((L.hasFDerivAt.comp p hDb.hasFDerivAt).clm_apply
      (hz hp).hasFDerivAt).differentiableAt
  have hProj :
      chartPartial a (fun q => hmTangentProjection (x q) (chartPartial b F q)) p =
        chartPartial a (chartPartial b F) p -
          (s p • V a + chartPartial a s p • z p) := by
    have h := congrArg (fun L : Vec 2 →L[ℝ] Vec 3 => L (dir a))
      (hDb.hasFDerivAt.sub (hsd.hasFDerivAt.smul (hz hp).hasFDerivAt)).fderiv
    change chartPartial a (fun q => hmTangentProjection (x q) (chartPartial b F q)) p = _ at h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.smulRight_apply] at h
    first
    | exact h
    | rw [add_comm (s p • V a) (chartPartial a s p • z p)]
      exact h
  have hOne (q : Vec 2) (T : Fin 1 → Fin 2) :
      hmChartJet x (fun η => U η.val) 1 q T =
        hmTangentProjection (x q) (chartPartial (T 0) F q) := by
    simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero, F, z]
  let T : Fin 2 → Fin 2 := Fin.cases a (fun _ => b)
  have hTwo :
      hmChartJet x (fun η => U η.val) 2 p T =
        hmTangentProjection θ
          (chartPartial a (fun q => hmTangentProjection (x q) (chartPartial b F q)) p) -
        ∑ j : Fin 2, linkChristoffel x p a b j •
          hmTangentProjection θ (chartPartial j F p) := by
    let J₁ : Fin 1 → Fin 2 := fun _ => b
    change
      hmTangentProjection θ
          (chartPartial a (fun q => hmChartJet x (fun η => U η.val) 1 q J₁) p) -
        (∑ k : Fin 1, ∑ j : Fin 2, linkChristoffel x p a (J₁ k) j •
          hmChartJet x (fun η => U η.val) 1 p (Function.update J₁ k j)) = _
    simp only [Fin.sum_univ_one, hOne, Function.update_self] <;> rfl
  let Q : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro u v
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c u
        change hmTangentProjection θ (c • u) = c • hmTangentProjection θ u
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hQz : Q (z p) = 0 := by
    change z p - ⟪z p, z p⟫_ℝ • z p = 0
    rw [hunit, one_smul, sub_self]
  have hQV (j : Fin 2) : Q (V j) = V j := by
    have ht : ⟪V j, z p⟫_ℝ = 0 :=
      (real_inner_comm (z p) (V j)).trans (hrad hp j)
    change V j - ⟪V j, z p⟫_ℝ • z p = V j
    rw [ht, zero_smul, sub_zero]
  have hSum : (∑ j : Fin 2, linkChristoffel x p a b j • Q (chartPartial j F p)) =
      Q (D (z p) C) := by
    simp only [C, map_sum, map_smul, hFirstP]
  have hSlot :
      Q (D (z p) A) - Q (D (z p) C) =
        -(⟪V a, V b⟫_ℝ • Q (D (z p) (z p))) := by
    calc
      _ = Q (D (z p) (A - C)) := by simp only [map_sub]
      _ = _ := by rw [hAccSub]; simp only [map_neg, map_smul]
  have hProjectedPartial :
      Q (chartPartial a (fun q => hmTangentProjection (x q) (chartPartial b F q)) p) =
        Q H + Q (D (z p) A) + ⟪U (z p), V b⟫_ℝ • V a := by
    rw [hProj, hSecond]
    simp only [map_sub, map_add, map_smul, hQz, hQV, smul_zero, add_zero]
    rw [hsFirst, hRadialFirst, neg_smul, sub_neg_eq_add]
  change hmChartJet x (fun η => U η.val) 2 p T =
    Q H - ⟪V a, V b⟫_ℝ • Q (D (z p) (z p)) + ⟪U (z p), V b⟫_ℝ • V a
  rw [hTwo]
  change Q (chartPartial a (fun q => hmTangentProjection (x q) (chartPartial b F q)) p) -
      (∑ j : Fin 2, linkChristoffel x p a b j • Q (chartPartial j F p)) = _
  rw [hProjectedPartial, hSum]
  calc
    _ = Q H + (Q (D (z p) A) - Q (D (z p) C)) + ⟪U (z p), V b⟫_ℝ • V a := by
      abel
    _ = _ := by rw [hSlot, ← sub_eq_add_neg]

end Schauder
