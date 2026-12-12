import Schauder.Geometry.Sphere.Sobolev.HmAmbientTangentFirstJetMemLp
import Schauder.Geometry.Sphere.Jets.HmAmbientTangentSecondChartJet
import Schauder.Geometry.Sphere.Jets.HmSecondFrameJetAmbientBound

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

set_option maxHeartbeats 2000000 in
/-- The second covariant jet of the sphere restriction of an ambient
smooth tangent field is square integrable after chart weighting. -/
theorem LinkAtlas.memLp_hmWeightedJet_two_of_ambient
    (P : LinkAtlas 2 hmSphere) (U : Vec 3 → Vec 3)
    (hU : ContDiff ℝ 3 U)
    (htan : ∀ θ : hmSphere, ⟪U θ.val, θ.val⟫_ℝ = 0)
    (i : Fin P.count) (a : Fin 2 → Fin 3) :
    MemLp (hmWeightedJet P (s := 2) (fun θ => U θ.val)
      ⟨⟨2, by decide⟩, (i, a)⟩) 2 (volume : Measure (Vec 2)) := by
  let x := P.param i
  let D := fderiv ℝ U
  let L := fderiv ℝ D
  have hU₂ : ContDiff ℝ 2 U := hU.of_le (by norm_num)
  have hD : Continuous D := hU₂.continuous_fderiv (by norm_num)
  have hL : Continuous L := by
    refine continuous_iff_continuousAt.mpr (fun z => ?_)
    have hz : ContDiffAt ℝ 3 U z := hU.contDiffAt
    have hzD : ContDiffAt ℝ 2 D z := hz.fderiv_right (m := 2) (by norm_num)
    exact (hzD.fderiv_right (m := 1) (by norm_num)).continuousAt

  let g (z : Vec 3) : ℝ := ‖L z‖ + 2 * ‖D z‖
  have hg : Continuous g := by
    change Continuous (fun z : Vec 3 => ‖L z‖ + (2 : ℝ) * ‖D z‖)
    have htwo : Continuous (fun _ : Vec 3 => (2 : ℝ)) := continuous_const
    have hLtyped : Continuous (L : Vec 3 → (Vec 3 →L[ℝ] (Vec 3 →L[ℝ] Vec 3))) := hL
    have hLn : Continuous (fun z : Vec 3 => ‖L z‖) :=
      Continuous.norm (f := L) hLtyped
    have hDn : Continuous (fun z : Vec 3 => ‖D z‖) := continuous_norm.comp hD
    exact hLn.add (htwo.mul hDn)
  have hcompact : IsCompact (Metric.sphere (0 : Vec 3) 1) := isCompact_sphere _ _
  have himage : IsCompact (g '' Metric.sphere (0 : Vec 3) 1) := hcompact.image hg
  obtain ⟨M, hM⟩ := himage.bddAbove
  let C : ℝ := max 0 M
  have hC : 0 ≤ C := le_max_left _ _
  have hgC (θ : hmSphere) : g θ.val ≤ C := by
    have hmem : g θ.val ∈ g '' Metric.sphere (0 : Vec 3) 1 :=
      ⟨θ.val, θ.property, rfl⟩
    have hle : g θ.val ≤ M := hM hmem
    exact hle.trans (le_max_right 0 M)

  let Q (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro v w
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro s v
        change hmTangentProjection θ (s • v) = s • hmTangentProjection θ v
        simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul] }
  have hproj {F : hmSphere → Vec 3} (hF : Continuous F) :
      Continuous (fun θ => Q θ (F θ)) := by
    have hinner : Continuous (fun θ : hmSphere => ⟪F θ, θ.val⟫_ℝ) :=
      hF.inner continuous_subtype_val
    have hnormal : Continuous (fun θ : hmSphere => ⟪F θ, θ.val⟫_ℝ • θ.val) :=
      hinner.smul continuous_subtype_val
    change Continuous (F - (fun θ : hmSphere => ⟪F θ, θ.val⟫_ℝ • θ.val))
    exact hF.sub hnormal
  let Y (b : Fin 2) (θ : hmSphere) : Vec 3 :=
    Q θ (EuclideanSpace.single (a b) 1)
  have hY (b : Fin 2) : Continuous (Y b) :=
    hproj (F := fun _ => EuclideanSpace.single (a b) 1) continuous_const
  let B (θ : hmSphere) (v w : Vec 3) : Vec 3 :=
    Q θ (L θ.val v w) - ⟪v, w⟫_ℝ • Q θ (D θ.val θ.val) + ⟪U θ.val, w⟫_ℝ • v
  let W (θ : hmSphere) : Vec 3 := B θ (Y 0 θ) (Y 1 θ)
  have hW : Continuous W := by
    have hprincipal : Continuous (fun θ : hmSphere => Q θ (L θ.val (Y 0 θ) (Y 1 θ))) :=
      hproj (((hL.comp continuous_subtype_val).clm_apply (hY 0)).clm_apply (hY 1))
    have hnormal : Continuous (fun θ : hmSphere => Q θ (D θ.val θ.val)) :=
      hproj ((hD.comp continuous_subtype_val).clm_apply continuous_subtype_val)
    have hmetricInner : Continuous (fun θ : hmSphere => ⟪Y 0 θ, Y 1 θ⟫_ℝ) :=
      (hY 0).inner (hY 1)
    have hUrestrict : Continuous (fun θ : hmSphere => U θ.val) :=
      hU.continuous.comp continuous_subtype_val
    have hcorrectionInner : Continuous (fun θ : hmSphere => ⟪U θ.val, Y 1 θ⟫_ℝ) :=
      hUrestrict.inner (hY 1)
    exact (hprincipal.sub (hmetricInner.smul hnormal)).add
      (hcorrectionInner.smul (hY 0))

  let frame (p : Vec 2) : Vec 3 :=
    ∑ I : Fin 2 → Fin 2, (∏ b : Fin 2, projectedChartCoeff x p (I b) (a b)) •
      hmChartJet x (fun θ => U θ.val) 2 p I
  -- Reconstruct the two slots before extending the component off the chart.
  have hframe (p : Vec 2) (hp : p ∈ x.source) : frame p = W (x p) := by
    let θ := x p
    let V (j : Fin 2) := linkChartVector x j p
    let c (j b : Fin 2) := projectedChartCoeff x p j (a b)
    have hdir (b : Fin 2) : (∑ j : Fin 2, c j b • V j) = Y b θ :=
      P.sum_projectedChartCoeff_smul_chartVector_eq_hmTangentProjection hp (a b)
    have hDL : HasFDerivAt D (L θ.val) θ.val := by
      have hz : ContDiffAt ℝ 2 U θ.val := hU₂.contDiffAt
      exact ((hz.fderiv_right (m := 1) (by norm_num)).differentiableAt
        (by norm_num)).hasFDerivAt
    have hfixed (v w : Vec 3) :
        fderiv ℝ (fun z => D z w) θ.val v = L θ.val v w :=
      congrArg (fun T : Vec 3 →L[ℝ] Vec 3 => T v)
        ((ContinuousLinearMap.apply ℝ (Vec 3) w).hasFDerivAt.comp θ.val hDL).fderiv
    have hjet (I : Fin 2 → Fin 2) :
        hmChartJet x (fun η => U η.val) 2 p I = B θ (V (I 0)) (V (I 1)) := by
      have hI : I = Fin.cases (I 0) (fun _ => I 1) := by
        funext j
        fin_cases j <;> rfl
      have h := P.hmChartJet_two_ambient_tangent i hp U htan
        hU₂.contDiffAt (I 0) (I 1)
      rw [← hI] at h
      change hmChartJet x (fun η => U η.val) 2 p I =
        Q θ (fderiv ℝ (fun z => D z (V (I 1))) θ.val (V (I 0))) -
          ⟪V (I 0), V (I 1)⟫_ℝ • Q θ (D θ.val θ.val) +
          ⟪U θ.val, V (I 1)⟫_ℝ • V (I 0) at h
      rw [hfixed] at h
      exact h
    let B₀ (w : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
      { toFun := fun v => B θ v w
        map_add' := by
          intro v v'
          change B θ (v + v') w = B θ v w + B θ v' w
          simp only [B, map_add, ContinuousLinearMap.add_apply, inner_add_left,
            add_smul, smul_add]
          abel
        map_smul' := by
          intro s v
          change B θ (s • v) w = s • B θ v w
          simp only [B, map_smul, ContinuousLinearMap.smul_apply, real_inner_smul_left,
            smul_sub, smul_add, smul_smul, mul_comm] }
    let B₁ (v : Vec 3) : Vec 3 →ₗ[ℝ] Vec 3 :=
      { toFun := B θ v
        map_add' := by
          intro w w'
          change B θ v (w + w') = B θ v w + B θ v w'
          simp only [B, map_add, inner_add_right, add_smul]
          abel
        map_smul' := by
          intro s w
          change B θ v (s • w) = s • B θ v w
          simp only [B, map_smul, real_inner_smul_right, smul_sub, smul_add, smul_smul] }
    let slots : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      { toFun := fun I => (I 0, I 1)
        invFun := fun jk => Fin.cases jk.1 (fun _ => jk.2)
        left_inv := by
          intro I
          funext j
          fin_cases j <;> rfl
        right_inv := by
          rintro ⟨j, k⟩
          rfl }
    change (∑ I : Fin 2 → Fin 2, (∏ b : Fin 2, c (I b) b) •
      hmChartJet x (fun η => U η.val) 2 p I) = B θ (Y 0 θ) (Y 1 θ)
    simp only [hjet, Fin.prod_univ_two]
    calc
      _ = ∑ jk : Fin 2 × Fin 2, (c jk.1 0 * c jk.2 1) • B θ (V jk.1) (V jk.2) :=
        Fintype.sum_equiv slots _ _ (fun _ => rfl)
      _ = ∑ j : Fin 2, c j 0 • (∑ k : Fin 2, c k 1 • B₁ (V j) (V k)) := by
        change (∑ jk : Fin 2 × Fin 2, (c jk.1 0 * c jk.2 1) • B θ (V jk.1) (V jk.2)) =
          ∑ j : Fin 2, c j 0 • (∑ k : Fin 2, c k 1 • B θ (V j) (V k))
        rw [Fintype.sum_prod_type]
        simp only [Finset.smul_sum, smul_smul]
      _ = ∑ j : Fin 2, c j 0 • B₀ (Y 1 θ) (V j) := by
        refine Finset.sum_congr rfl (fun j _ => ?_)
        apply congrArg (fun u : Vec 3 => c j 0 • u)
        change (∑ k : Fin 2, c k 1 • B₁ (V j) (V k)) = B₁ (V j) (Y 1 θ)
        rw [← hdir 1, map_sum]
        simp only [map_smul]
      _ = B θ (Y 0 θ) (Y 1 θ) := by
        change (∑ j : Fin 2, c j 0 • B₀ (Y 1 θ) (V j)) = B₀ (Y 1 θ) (Y 0 θ)
        rw [← hdir 0, map_sum]
        simp only [map_smul]

  have ht (θ : hmSphere) : hmTangentProjection θ (U θ.val) = U θ.val := by
    simp only [hmTangentProjection, htan θ, zero_smul, sub_zero]
  have hbound (p : Vec 2) (hp : p ∈ x.source) : ‖frame p‖ ≤ C := by
    have h := P.norm_hmFrameJet_two_le_ambient U hU₂ ht i hp a
    change ‖frame p‖ ≤ g (x p).val at h
    exact h.trans (hgC (x p))

  let f := hmWeightedJet P (s := 2) (fun θ => U θ.val) ⟨⟨2, by decide⟩, (i, a)⟩
  let weight (p : Vec 2) := Real.sqrt (Real.sqrt (linkChartMetric x p).det)
  let zeroJet (Z : hmSphere → Vec 3) :=
    hmWeightedJet P (s := 0) Z ⟨0, (i, Fin.elim0)⟩
  have hfcell (p : Vec 2) (hp : p ∈ P.integrationCell i) :
      f p = weight p • frame p := by
    simp only [f, hmWeightedJet, Set.indicator_of_mem hp]
    rfl
  have hzeroCell (Z : hmSphere → Vec 3) (p : Vec 2) (hp : p ∈ P.integrationCell i) :
      zeroJet Z p = weight p • Z (x p) := by
    simp only [zeroJet, hmWeightedJet, Set.indicator_of_mem hp]
    change weight p •
      (∑ I : Fin 0 → Fin 2,
        (∏ k : Fin 0, projectedChartCoeff x p (I k) (Fin.elim0 k)) •
          hmChartJet x Z 0 p I) = _
    simp [hmChartJet]
  have hweighted : f = zeroJet W := by
    funext p
    by_cases hp : p ∈ P.integrationCell i
    · rw [hfcell p hp, hzeroCell W p hp, hframe p hp.1]
    · simp only [f, zeroJet, hmWeightedJet, Set.indicator_of_notMem hp]
  have hmeas : AEStronglyMeasurable f (volume : Measure (Vec 2)) := by
    rw [hweighted]
    have hWlp : MemLp (zeroJet W) 2 (volume : Measure (Vec 2)) :=
      P.memLp_hmWeightedJet_zero_of_continuous W hW ⟨0, (i, Fin.elim0)⟩
    exact hWlp.aestronglyMeasurable

  -- The squared chart weight is the volume density used by the order-zero estimate.
  let Z (θ : hmSphere) : Vec 3 := C • θ.val
  have hZ : Continuous Z := by
    change Continuous (fun θ : hmSphere => C • θ.val)
    exact (continuous_const : Continuous (fun _ : hmSphere => C)).smul continuous_subtype_val
  have hmajor : MemLp (zeroJet Z) 2 (volume : Measure (Vec 2)) :=
    P.memLp_hmWeightedJet_zero_of_continuous Z hZ ⟨0, (i, Fin.elim0)⟩
  change MemLp f 2 (volume : Measure (Vec 2))
  apply hmajor.mono hmeas
  refine Filter.Eventually.of_forall (fun p => ?_)
  by_cases hp : p ∈ P.integrationCell i
  · have hunit : ‖(x p).val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp (x p).property
    rw [hfcell p hp, hzeroCell Z p hp]
    simp only [Z, norm_smul, Real.norm_eq_abs C, abs_of_nonneg hC, hunit, mul_one]
    exact mul_le_mul_of_nonneg_left (hbound p hp.1) (norm_nonneg _)
  · simp only [f, zeroJet, hmWeightedJet, Set.indicator_of_notMem hp, le_refl]

end Schauder
