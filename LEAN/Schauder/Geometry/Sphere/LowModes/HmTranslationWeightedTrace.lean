import Schauder.Geometry.Sphere.LowModes.HmTranslationFirstChartJet
import Schauder.Geometry.Sphere.Jacobi.HmAngularChartTrace
import Schauder.Geometry.Sphere.Jets.HmProjectedFrameReconstruction
import Schauder.Geometry.Sphere.Jets.HmAmbientTangentSecondChartJet

namespace Schauder

open Bundle Filter Manifold Module TauCeti.Manifold
open scoped BigOperators ContDiff InnerProductSpace Manifold Matrix Topology

noncomputable section

set_option maxHeartbeats 1500000 in
/-- The weighted rough trace of a translation mode is minus its weighted
value, so the shifted angular expression vanishes on translations. -/
theorem LinkAtlas.sum_hmWeightedJet_two_translation
    (P : LinkAtlas 2 hmSphere) (c : Vec 3) (i : Fin P.count) (p : Vec 2) :
    (∑ a : Fin 3, hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c)
      ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) =
      -hmWeightedJet P (s := 2) (fun θ => hmTangentProjection θ c)
        ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p := by
  by_cases hp : p ∈ P.integrationCell i
  · let x := P.param i
    let θ := x p
    let z (q : Vec 2) : Vec 3 := (x q).val
    let V (j : Fin 2) := linkChartVector x j p
    let G := linkChartMetric x p
    let u (η : hmSphere) := hmTangentProjection η c
    let L : Vec 3 →L[ℝ] ℝ := innerSL ℝ c
    let Q : Vec 3 →ₗ[ℝ] Vec 3 :=
      { toFun := hmTangentProjection θ
        map_add' := by
          intro v w
          simp only [hmTangentProjection, inner_add_left, add_smul]
          abel
        map_smul' := by
          intro t v
          change hmTangentProjection θ (t • v) = t • hmTangentProjection θ v
          simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
    have hsphere (η : hmSphere) : ‖η.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp η.property
    have hunit (η : hmSphere) : ⟪η.val, η.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hsphere η, one_pow]
    have hrad (j : Fin 2) : ⟪z p, V j⟫_ℝ = 0 :=
      P.inner_chartDerivative_radial_eq_zero hsphere hp.1 (EuclideanSpace.single j 1)
    have hQV (j : Fin 2) : Q (V j) = V j := by
      have h : ⟪V j, z p⟫_ℝ = 0 := (real_inner_comm (z p) (V j)).trans (hrad j)
      change V j - ⟪V j, z p⟫_ℝ • z p = V j
      rw [h, zero_smul, sub_zero]
    have hprojPair (y : Vec 3) (j : Fin 2) : ⟪Q y, V j⟫_ℝ = ⟪y, V j⟫_ℝ := by
      change ⟪y - ⟪y, z p⟫_ℝ • z p, V j⟫_ℝ = _
      rw [inner_sub_left, real_inner_smul_left, hrad j, mul_zero, sub_zero]

    -- The cone derivative spans the radial and chart directions.
    let J := fderiv ℝ z p
    let K := fderiv ℝ (fun q : ℝ × Vec 2 => q.1 • z q.2) (1, p)
    have hKinj : Function.Injective K := P.injective_fderiv_coneChart hsphere hp.1
    have hdim : Module.finrank ℝ (ℝ × Vec 2) = Module.finrank ℝ (Vec 3) := by
      norm_num [Vec, Module.finrank_prod]
    have hKsurj : Function.Surjective K := by
      change Function.Surjective K.toLinearMap
      have hrange : K.toLinearMap.range = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hKinj, hdim]
      exact LinearMap.range_eq_top.mp hrange
    have hJ (y : Vec 3) : ∃ v : Vec 2, J v = Q y := by
      obtain ⟨⟨r, v⟩, hv⟩ := hKsurj (Q y)
      have hsplit : Q y = r • z p + J v :=
        hv.symm.trans (P.fderiv_coneChart_apply hp.1 r v)
      have hQrad : ⟪Q y, z p⟫_ℝ = 0 := by
        change ⟪y - ⟪y, z p⟫_ℝ • z p, z p⟫_ℝ = 0
        rw [inner_sub_left, real_inner_smul_left,
          show ⟪z p, z p⟫_ℝ = 1 from hunit θ, mul_one, sub_self]
      have hJrad : ⟪J v, z p⟫_ℝ = 0 :=
        (real_inner_comm _ _).trans (P.inner_chartDerivative_radial_eq_zero hsphere hp.1 v)
      have hr : r = 0 := by
        rw [hsplit, inner_add_left, real_inner_smul_left,
          show ⟪z p, z p⟫_ℝ = 1 from hunit θ, mul_one, hJrad, add_zero] at hQrad
        exact hQrad
      refine ⟨v, ?_⟩
      rw [hsplit, hr, zero_smul, zero_add]

    letI := P.chartedSpace
    letI := P.isManifold
    let I := 𝓘(ℝ, Vec 2)
    letI : RiemannianBundle (fun η : hmSphere => TangentSpace I η) :=
      ⟨P.inducedMetric.toRiemannianMetric⟩
    letI := Bundle.instIsContMDiffRiemannianBundle P.inducedMetric
    let incl : hmSphere → Vec 3 := Subtype.val
    let B := ((P.mdifferentiable_param i).mfderiv hp.1).toLinearEquiv
    let e : Basis (Fin 2) ℝ (TangentSpace I θ) :=
      (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.map B
    have he (j : Fin 2) : e j = P.coordinateField i j θ := by
      change mfderiv I I x p ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j) =
        P.coordinateField i j (x p)
      rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
      exact (P.coordinateField_param hp.1 j).symm
    have hGram : Matrix.gram ℝ e = G := by
      ext j k
      change ⟪e j, e k⟫_ℝ = _
      rw [he j, he k]
      change ⟪P.coordinateField i j ((P.param i) p),
        P.coordinateField i k ((P.param i) p)⟫_ℝ = _
      rw [P.coordinateField_param hp.1 j, P.coordinateField_param hp.1 k]
      exact P.inducedMetric_chart hp.1 j k
    let M : TangentSpace I θ →ₗ[ℝ] Vec 3 := J.toLinearMap.comp B.symm.toLinearMap
    have hB (t : Vec 2) : B.symm (B t) = t :=
      LinearEquiv.symm_apply_apply B t
    have hMe (j : Fin 2) : M (e j) = V j := by
      let t := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis j
      change J (B.symm (B t)) = V j
      calc
        _ = J t := congrArg (fun v : Vec 2 => J v) (hB t)
        _ = V j := by
          dsimp only [t]
          rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] <;> rfl
    have hz₂ : ContDiffAt ℝ 2 z p :=
      (P.smooth_param i 2).contDiffAt (x.open_source.mem_nhds hp.1)
    have hz : DifferentiableAt ℝ z p := hz₂.differentiableAt (by norm_num)
    have hIncl (j : Fin 2) : mvfderiv I incl θ (e j) = V j := by
      rw [he j]
      exact P.mvfderiv_coordinateField_param hp.1 j hz
    -- Recover the chart coefficients of a projected ambient vector.
    have hrec (y : Vec 3) :
        (∑ j : Fin 2, (∑ k : Fin 2, G⁻¹ j k * ⟪y, V k⟫_ℝ) • V j) = Q y := by
      obtain ⟨v, hv⟩ := hJ y
      let w : TangentSpace I θ := B v
      have hMw : M w = J v := congrArg (fun t : Vec 2 => J t) (hB v)
      have hExpand : (∑ j : Fin 2, e.repr w j • V j) = Q y := by
        have h := congrArg M (e.sum_repr w)
        change M (∑ j : Fin 2, e.repr w j • e j) = M w at h
        simpa only [map_sum, map_smul, hMe, hMw, hv] using h
      have hInclW : mvfderiv I incl θ w = Q y := by
        have h := congrArg (fun t : TangentSpace I θ => mvfderiv I incl θ t)
          (e.sum_repr w)
        change mvfderiv I incl θ (∑ j : Fin 2, e.repr w j • e j) =
          mvfderiv I incl θ w at h
        rw [map_sum] at h
        simp only [map_smul, hIncl] at h
        exact h.symm.trans hExpand
      have hPair (j : Fin 2) : ⟪e j, w⟫_ℝ = ⟪y, V j⟫_ℝ := by
        change ⟪mvfderiv I incl θ (e j), mvfderiv I incl θ w⟫_ℝ = _
        rw [hIncl j, hInclW]
        exact (real_inner_comm (Q y) (V j)).trans (hprojPair y j)
      have hCoeff (j : Fin 2) :
          e.repr w j = ∑ k : Fin 2, G⁻¹ j k * ⟪y, V k⟫_ℝ := by
        have h := congrFun (basis_repr_eq_inverse_gram_mulVec e w) j
        rw [hGram] at h
        change e.repr w j = ∑ k : Fin 2, G⁻¹ j k * ⟪e k, w⟫_ℝ at h
        simpa only [hPair] using h
      simpa only [hCoeff] using hExpand

    -- Differentiate the first jet on the open source. The projection of
    -- the differentiated chart vector is exactly the Christoffel term.
    have hjet (a b : Fin 2) :
        hmChartJet x u 2 p (Fin.cases a (fun _ => b)) = -(L (V a) • V b) := by
      let T₁ : Fin 1 → Fin 2 := fun _ => b
      let E (q : Vec 2) : Vec 3 := linkChartVector x b q
      let d : Vec 2 := EuclideanSpace.single a 1
      let A := chartPartial a E p
      have hnear : (fun q => hmChartJet x u 1 q T₁) =ᶠ[𝓝 p]
          (fun q => (-L (z q)) • E q) := by
        filter_upwards [x.open_source.mem_nhds hp.1] with q hq
        exact hmChartJet_one_translation P i q hq c T₁
      have hE : DifferentiableAt ℝ E p :=
        ((hz₂.fderiv_right (m := 1) (by norm_num)).clm_apply
          contDiffAt_const).differentiableAt (by norm_num)
      have hscalar : HasFDerivAt (fun q => -L (z q)) (-(L.comp J)) p :=
        (L.hasFDerivAt.comp p hz.hasFDerivAt).neg
      have hderiv : chartPartial a (fun q => hmChartJet x u 1 q T₁) p =
          (-L (z p)) • A + (-L (V a)) • V b := by
        calc
          _ = chartPartial a (fun q => (-L (z q)) • E q) p :=
            congrArg (fun D : Vec 2 →L[ℝ] Vec 3 => D d) hnear.fderiv_eq
          _ = _ := by
            have h := congrArg (fun D : Vec 2 →L[ℝ] Vec 3 => D d)
              (hscalar.smul hE.hasFDerivAt).fderiv
            refine h.trans ?_
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
              ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply,
              ContinuousLinearMap.comp_apply] <;> rfl
      have hcancel : Q A = ∑ j : Fin 2, linkChristoffel x p a b j • V j :=
        (hrec A).symm
      have hcorr :
          (∑ j : Fin 2, linkChristoffel x p a b j • ((-L (z p)) • V j)) =
            (-L (z p)) • Q A := by
        rw [hcancel, Finset.smul_sum]
        exact Finset.sum_congr rfl (fun j _ => smul_comm _ _ _)
      have hfirst (T : Fin 1 → Fin 2) :
          hmChartJet x u 1 p T = (-L (z p)) • V (T 0) :=
        hmChartJet_one_translation P i p hp.1 c T
      change Q (chartPartial a (fun q => hmChartJet x u 1 q T₁) p) -
          (∑ k : Fin 1, ∑ j : Fin 2, linkChristoffel x p a (T₁ k) j •
            hmChartJet x u 1 p (Function.update T₁ k j)) = _
      rw [hderiv]
      simp only [Fin.sum_univ_one, hfirst, Function.update_self]
      change Q ((-L (z p)) • A + (-L (V a)) • V b) -
          (∑ j : Fin 2, linkChristoffel x p a b j • ((-L (z p)) • V j)) = _
      rw [hcorr]
      calc
        _ = (-L (V a)) • V b := by
          simp only [map_add, map_smul, hQV, add_sub_cancel_left]
        _ = -(L (V a) • V b) := neg_smul _ _

    let R : Vec 3 →ₗ[ℝ] Vec 3 :=
      { toFun := fun y => ∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * ⟪y, V a⟫_ℝ) • V b
        map_add' := by
          intro y t
          simp only [inner_add_left, mul_add, Finset.sum_add_distrib, add_smul]
        map_smul' := by
          intro t y
          change (∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * ⟪t • y, V a⟫_ℝ) • V b) =
            t • (∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * ⟪y, V a⟫_ℝ) • V b)
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [smul_smul, Finset.mul_sum]
          apply congrArg (fun r : ℝ => r • V b)
          exact Finset.sum_congr rfl (fun a _ => by rw [real_inner_smul_left, mul_left_comm]) }
    have hRQ (y : Vec 3) : R (Q y) = R y := by
      change (∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * ⟪Q y, V a⟫_ℝ) • V b) =
        ∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * ⟪y, V a⟫_ℝ) • V b
      simp only [hprojPair]
    have hframe : R c = Q c := by
      let W (a : Fin 3) := hmTangentProjection θ (EuclideanSpace.single a 1)
      have hW : (∑ a : Fin 3, ⟪W a, c⟫_ℝ • W a) = Q c :=
        sum_inner_hmTangentProjection_single_smul θ c
      have hRW (a : Fin 3) : R (W a) = W a :=
        (hRQ (EuclideanSpace.single a 1)).trans (hrec (EuclideanSpace.single a 1))
      calc
        R c = R (Q c) := (hRQ c).symm
        _ = R (∑ a : Fin 3, ⟪W a, c⟫_ℝ • W a) :=
          congrArg (fun y : Vec 3 => R y) hW.symm
        _ = Q c := by
          simp only [map_sum, map_smul, hRW]
          exact hW
    have hSym (a b : Fin 2) : G⁻¹ a b = G⁻¹ b a := by
      change (linkChartMetric (P.param i) p)⁻¹ a b =
        (linkChartMetric (P.param i) p)⁻¹ b a
      rw [← P.sum_projectedChartCoeff_mul hp.1 a b, ← P.sum_projectedChartCoeff_mul hp.1 b a]
      exact Finset.sum_congr rfl (fun k _ => mul_comm _ _)

    let slots : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun T => (T 0, T 1)
        invFun := fun q => Fin.cases q.1 (fun _ => q.2)
        left_inv := by
          intro T
          funext j
          fin_cases j <;> rfl
        right_inv := by
          rintro ⟨a, b⟩
          rfl }
    have htrace :
        (∑ T : Fin 2 → Fin 2, G⁻¹ (T 0) (T 1) • hmChartJet x u 2 p T) = -Q c := by
      calc
        _ = ∑ q : Fin 2 × Fin 2, G⁻¹ q.1 q.2 • (-(L (V q.1) • V q.2)) := by
          refine Fintype.sum_equiv slots _ _ ?_
          intro T
          exact congrArg (fun y : Vec 3 => G⁻¹ (T 0) (T 1) • y)
            ((congrArg (hmChartJet x u 2 p) (slots.left_inv T).symm).trans
              (hjet (T 0) (T 1)))
        _ = -R c := by
          rw [Fintype.sum_prod_type]
          simp only [smul_neg, smul_smul, Finset.sum_neg_distrib]
          change -(∑ a : Fin 2, ∑ b : Fin 2, (G⁻¹ a b * L (V a)) • V b) =
            -(∑ b : Fin 2, (∑ a : Fin 2, G⁻¹ b a * L (V a)) • V b)
          apply congrArg (fun y : Vec 3 => -y)
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_smul]
          exact Finset.sum_congr rfl (fun a _ => by rw [hSym a b])
        _ = -Q c := congrArg (fun y : Vec 3 => -y) hframe

    let weight := Real.sqrt (Real.sqrt G.det)
    have hzero : hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p =
        weight • Q c := by
      have hsum (f : (Fin 0 → Fin 2) → Vec 3) : (∑ T, f T) = f Fin.elim0 := by
        apply Finset.sum_eq_single Fin.elim0
        · intro T _ hT
          exact (hT (funext fun j => Fin.elim0 j)).elim
        · intro h
          exact (h (Finset.mem_univ _)).elim
      change hmWeightedJet P (s := 2) u ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p =
        Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) • u ((P.param i) p)
      dsimp only [hmWeightedJet]
      simp only [Set.indicator_of_mem hp, hsum, Finset.univ_eq_empty,
        Finset.prod_empty, one_smul, hmChartJet]
    change (∑ a : Fin 3, hmWeightedJet P (s := 2) u
      ⟨⟨2, by decide⟩, (i, fun _ => a)⟩ p) = -hmWeightedJet P (s := 2) u
        ⟨⟨0, by decide⟩, (i, Fin.elim0)⟩ p
    rw [P.sum_hmWeightedJet_two (s := 2) (by decide) u hp, hzero]
    change weight • (∑ T : Fin 2 → Fin 2, G⁻¹ (T 0) (T 1) • hmChartJet x u 2 p T) =
      -(weight • Q c)
    rw [htrace, smul_neg]
  · simp [hmWeightedJet, hp]

end

end Schauder
