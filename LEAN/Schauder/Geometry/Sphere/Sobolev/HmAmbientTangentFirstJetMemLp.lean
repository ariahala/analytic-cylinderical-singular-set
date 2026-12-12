import Schauder.Geometry.Sphere.Jets.HmFrameDirectionReconstruction
import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace ENNReal

theorem LinkAtlas.memLp_hmWeightedJet_one_of_ambient
    (P : LinkAtlas 2 hmSphere) (F : Vec 3 → Vec 3)
    (hF : ContDiff ℝ 1 F) (hT : ∀ θ : hmSphere, ⟪F θ.val, θ.val⟫_ℝ = 0)
    (i : Fin P.count) (a : Fin 1 → Fin 3) :
    MemLp (hmWeightedJet P (s := 1) (fun θ => F θ.val)
      ⟨⟨1, by decide⟩, (i, a)⟩) 2 (volume : Measure (Vec 2)) := by
  let v : Vec 3 := EuclideanSpace.single (a 0) 1
  let W (θ : hmSphere) : Vec 3 :=
    hmTangentProjection θ (fderiv ℝ F θ.val (hmTangentProjection θ v))
  have hproj {g : hmSphere → Vec 3} (hg : Continuous g) :
      Continuous (fun θ => hmTangentProjection θ (g θ)) := by
    have hinner : Continuous (fun θ : hmSphere => ⟪g θ, θ.val⟫_ℝ) :=
      hg.inner continuous_subtype_val
    have hnormal : Continuous (fun θ : hmSphere => ⟪g θ, θ.val⟫_ℝ • θ.val) :=
      hinner.smul continuous_subtype_val
    change Continuous (g - (fun θ : hmSphere => ⟪g θ, θ.val⟫_ℝ • θ.val))
    exact hg.sub hnormal
  have hDF : Continuous (fun θ : hmSphere => fderiv ℝ F θ.val) :=
    (hF.continuous_fderiv (by norm_num)).comp continuous_subtype_val
  have hW : Continuous W :=
    hproj (hDF.clm_apply (hproj (g := fun _ => v) continuous_const))

  let projection (θ : hmSphere) : Vec 3 →ₗ[ℝ] Vec 3 :=
    { toFun := hmTangentProjection θ
      map_add' := by
        intro u w
        simp only [hmTangentProjection, inner_add_left, add_smul]
        abel
      map_smul' := by
        intro c u
        change hmTangentProjection θ (c • u) = c • hmTangentProjection θ u
        simp only [hmTangentProjection, real_inner_smul_left, mul_smul, smul_sub] }
  let x := P.param i
  let z (p : Vec 2) : Vec 3 := (x p).val
  let e : (Fin 1 → Fin 2) ≃ Fin 2 :=
    { toFun := fun I => I 0
      invFun := fun b _ => b
      left_inv := by
        intro I
        funext k
        exact congrArg I (Fin.eq_zero k).symm
      right_inv := fun _ => rfl }
  have hcomponent (p : Vec 2) (hp : p ∈ x.source) :
      (∑ I : Fin 1 → Fin 2,
        (∏ k : Fin 1, projectedChartCoeff x p (I k) (a k)) •
          hmChartJet x (fun θ => F θ.val) 1 p I) = W (x p) := by
    have hz : DifferentiableAt ℝ z p :=
      ((P.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).differentiableAt
        (by norm_num)
    have hchain :=
      ((hF.differentiable (by norm_num)) (z p)).hasFDerivAt.comp p hz.hasFDerivAt
    have hpartial (b : Fin 2) :
        chartPartial b (fun q => F (x q).val) p =
          fderiv ℝ F (z p) (linkChartVector x b p) :=
      congrArg (fun D : Vec 2 →L[ℝ] Vec 3 => D (EuclideanSpace.single b 1)) hchain.fderiv
    let L : Vec 3 →ₗ[ℝ] Vec 3 := (projection (x p)).comp (fderiv ℝ F (z p)).toLinearMap
    have hzero : (Finset.univ : Finset (Fin 0)) = ∅ := by decide
    have hjet (I : Fin 1 → Fin 2) :
        hmChartJet x (fun θ => F θ.val) 1 p I = L (linkChartVector x (I 0) p) := by
      change hmChartJet x (fun θ => F θ.val) 1 p I =
        hmTangentProjection (x p) (fderiv ℝ F (z p) (linkChartVector x (I 0) p))
      simp only [hmChartJet, hzero, Finset.sum_empty, sub_zero, hpartial]
    calc
      _ = ∑ b : Fin 2, projectedChartCoeff x p b (a 0) • L (linkChartVector x b p) := by
        refine Fintype.sum_equiv e _ _ ?_
        intro I
        rw [Fin.prod_univ_one, hjet I, show e I = I 0 from rfl]
      _ = L (∑ b : Fin 2, projectedChartCoeff x p b (a 0) • linkChartVector x b p) := by
        simp only [map_sum, map_smul]
      _ = W (x p) :=
        congrArg L
          (P.sum_projectedChartCoeff_smul_chartVector_eq_hmTangentProjection hp (a 0))

  have hweighted :
      hmWeightedJet P (s := 1) (fun θ => F θ.val) ⟨⟨1, by decide⟩, (i, a)⟩ =
        hmWeightedJet P (s := 0) W ⟨0, (i, Fin.elim0)⟩ := by
    funext p
    by_cases hp : p ∈ P.integrationCell i
    · unfold hmWeightedJet
      simp only [Set.indicator_of_mem hp]
      change Real.sqrt (Real.sqrt (linkChartMetric x p).det) •
          (∑ I : Fin 1 → Fin 2,
            (∏ k : Fin 1, projectedChartCoeff x p (I k) (a k)) •
              hmChartJet x (fun θ => F θ.val) 1 p I) =
        Real.sqrt (Real.sqrt (linkChartMetric x p).det) •
          (∑ I : Fin 0 → Fin 2,
            (∏ k : Fin 0, projectedChartCoeff x p (I k) (Fin.elim0 k)) •
              hmChartJet x W 0 p I)
      rw [hcomponent p hp.1]
      simp [hmChartJet]
    · unfold hmWeightedJet
      simp only [Set.indicator_of_notMem hp]
  rw [hweighted]
  exact P.memLp_hmWeightedJet_zero_of_continuous W hW ⟨0, (i, Fin.elim0)⟩

end Schauder
