import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyHolderInverseMetric
import TauCeti.Analysis.Holder.Bilinear

/-! Analytic dependence of the normal projection on a Hölder frame. -/

namespace Schauder.Analyticity

open TauCeti ContinuousLinearMap
open scoped BigOperators InnerProductSpace Matrix NNReal

noncomputable section

variable {X : Type*} [MetricSpace X] {α : ℝ≥0} {l d : ℕ}

/-- The normal projector coefficient field obtained from the inverse Gram matrix
of a Hölder frame, including an augmented spherical frame. -/
def holderChartNormalProjection (V : Fin l → HolderSpace α X (Vec d)) :
    HolderSpace α X (Vec d →L[ℝ] Vec d) :=
  let rankOneField := (InnerProductSpace.rankOne ℝ : Vec d →L[ℝ] Vec d →L[ℝ]
    (Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  let smulField := (lsmul ℝ ℝ (E := Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  HolderSpace.const (ContinuousLinearMap.id ℝ (Vec d)) -
    ∑ a : Fin l, ∑ b : Fin l, smulField ((holderChartGram V)⁻¹ a b) (rankOneField (V a) (V b))

/-- Evaluation of the Hölder projector gives the inverse Gram contraction
of the pointwise rank-one operators. -/
theorem holderChartNormalProjection_apply (V : Fin l → HolderSpace α X (Vec d)) (x : X) :
    holderChartNormalProjection V x = ContinuousLinearMap.id ℝ (Vec d) -
      ∑ a : Fin l, ∑ b : Fin l, ((holderChartGram V)⁻¹ a b) x •
        InnerProductSpace.rankOne ℝ (V a x) (V b x) := by
  simp [holderChartNormalProjection]

/-- The Hölder projector depends analytically on the frame near a regular
frame on a nonempty compact chart. -/
theorem analyticAt_holderChartNormalProjection [CompactSpace X] [Nonempty X]
    (hα : 0 < α) (V : Fin l → HolderSpace α X (Vec d))
    (hV : ∀ x : X, (Matrix.gram ℝ (fun a => V a x)).det ≠ 0) :
    AnalyticAt ℝ holderChartNormalProjection V := by
  let rankOneField := (InnerProductSpace.rankOne ℝ : Vec d →L[ℝ] Vec d →L[ℝ]
    (Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  let smulField := (lsmul ℝ ℝ (E := Vec d →L[ℝ] Vec d)).compHolder₂ (α := α) (X := X)
  let e (a : Fin l) : (Fin l → HolderSpace α X (Vec d)) →L[ℝ] HolderSpace α X (Vec d) :=
    ContinuousLinearMap.proj (R := ℝ) a
  let S (W : Fin l → HolderSpace α X (Vec d)) :=
    ∑ a : Fin l, ∑ b : Fin l, smulField ((holderChartGram W)⁻¹ a b) (rankOneField (W a) (W b))
  have hS : AnalyticAt ℝ S V := by
    refine Finset.analyticAt_fun_sum _ fun a _ => Finset.analyticAt_fun_sum _ fun b _ => ?_
    have hRank : AnalyticAt ℝ (fun W => rankOneField (W a) (W b)) V :=
      (rankOneField.analyticAt_bilinear (V a, V b)).comp₂ ((e a).analyticAt V) ((e b).analyticAt V)
    exact (smulField.analyticAt_bilinear ((holderChartGram V)⁻¹ a b, rankOneField (V a) (V b))).comp₂
      (analyticAt_inverseHolderChartGram_apply hα V hV a b) hRank
  exact analyticAt_const.sub hS

private theorem inverseGram_rankOne_eq_starProjection_orthogonal (v : Fin l → Vec d)
    (hdet : (Matrix.gram ℝ v).det ≠ 0) :
    ContinuousLinearMap.id ℝ (Vec d) - ∑ a : Fin l, ∑ b : Fin l,
        (Matrix.gram ℝ v)⁻¹ a b • InnerProductSpace.rankOne ℝ (v a) (v b) =
      (Submodule.span ℝ (Set.range v))ᗮ.starProjection := by
  let K := Submodule.span ℝ (Set.range v)
  let G := Matrix.gram ℝ v
  let T := ∑ a : Fin l, ∑ b : Fin l, G⁻¹ a b • InnerProductSpace.rankOne ℝ (v a) (v b)
  let c (w : Vec d) : Fin l → ℝ := G⁻¹ *ᵥ fun b => ⟪v b, w⟫_ℝ
  have hT (w : Vec d) : T w = ∑ a : Fin l, c w a • v a := by
    simp only [T, sum_apply, smul_apply, InnerProductSpace.rankOne_apply, smul_smul,
      c, Matrix.mulVec, dotProduct, Finset.sum_smul]
  have hPair (w : Vec d) (k : Fin l) : ⟪v k, T w⟫_ℝ = ⟪v k, w⟫_ℝ := by
    have hInv : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hdet.isUnit
    calc
      _ = (G *ᵥ c w) k := by
        rw [hT, inner_sum]
        simp only [real_inner_smul_right, Matrix.mulVec, dotProduct, G, Matrix.gram_apply]
        exact Finset.sum_congr rfl fun a _ => mul_comm _ _
      _ = _ := by simp only [c, Matrix.mulVec_mulVec, hInv, Matrix.one_mulVec]
  apply ContinuousLinearMap.ext
  intro w
  have hMem : T w ∈ K := by
    rw [hT]
    exact K.sum_mem fun a _ => K.smul_mem _ (Submodule.subset_span (Set.mem_range_self a))
  have hSpan : K ≤ (innerSL ℝ (w - T w)).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    change ⟪w - T w, v k⟫_ℝ = 0
    rw [real_inner_comm (v k) (w - T w), inner_sub_right, hPair, sub_self]
  have hOrth : w - T w ∈ Kᗮ := (K.mem_orthogonal' _).mpr fun q hq => hSpan hq
  have hProjection : K.starProjection w = T w := K.eq_starProjection_of_mem_orthogonal hMem hOrth
  change w - T w = Kᗮ.starProjection w
  rw [K.starProjection_orthogonal_val, hProjection]

/-- At a regular frame, evaluation of the Hölder projection is the geometric
orthogonal projection onto the complement of the pointwise span. -/
theorem holderChartNormalProjection_apply_eq_starProjection [CompactSpace X] [Nonempty X]
    (hα : 0 < α) (V : Fin l → HolderSpace α X (Vec d))
    (hV : ∀ x : X, (Matrix.gram ℝ (fun a => V a x)).det ≠ 0) (x : X) :
    holderChartNormalProjection V x =
      (Submodule.span ℝ (Set.range (fun a => V a x)))ᗮ.starProjection := by
  have hdet (y : X) : (holderChartGram V).det y ≠ 0 := by
    have h := (HolderSpace.evalA (α := α) (A := ℝ) y).toRingHom.map_det (holderChartGram V)
    change (holderChartGram V).det y = ((holderChartGram V).map (HolderSpace.evalA y)).det at h
    rw [h, holderChartGram_map_eval]
    exact hV y
  have hCont : Continuous (fun y => ‖(holderChartGram V).det y‖) := (holderChartGram V).det.continuous.norm
  obtain ⟨y, _, hy⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  have hpos : 0 < ‖(holderChartGram V).det y‖₊ := NNReal.coe_pos.mp (norm_pos_iff.mpr (hdet y))
  have hUnit := isUnit_holderCoefficient_of_uniform_lower_bound hα (holderChartGram V).det hpos
    (fun z => hy (Set.mem_univ z))
  simp only [holderChartNormalProjection_apply, inverseHolderMatrix_apply_eq (holderChartGram V) hUnit,
    holderChartGram_map_eval]
  exact inverseGram_rankOne_eq_starProjection_orthogonal (fun a => V a x) (hV x)

private theorem span_range_radialColumns (θ : Vec d) (D : Vec l →L[ℝ] Vec d) :
    Submodule.span ℝ (Set.range (Fin.cons θ (fun a : Fin l => D (EuclideanSpace.single a 1)))) =
      (sphericalChartRadialDifferential l d (θ, D)).range := by
  let b := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
  have hColumns : (D.toLinearMap ∘ b) = fun a : Fin l => D (EuclideanSpace.single a 1) := by
    funext a
    change D ((EuclideanSpace.basisFun (Fin l) ℝ) a) = D (EuclideanSpace.single a 1)
    rw [EuclideanSpace.basisFun_apply]
  have hSpan : Submodule.span ℝ (Set.range (fun a : Fin l => D (EuclideanSpace.single a 1))) = D.range := by
    rw [← hColumns, Set.range_comp, ← Submodule.map_span, b.span_eq, LinearMap.range_eq_map]
  rw [range_sphericalChartRadialDifferential, Fin.range_cons, Submodule.span_insert, hSpan]

/-- For the augmented spherical frame, the Hölder formula evaluates to the
normal projection of the augmented chart differential. -/
theorem holderChartNormalProjection_augmented_apply_eq [CompactSpace X] [Nonempty X]
    (hα : 0 < α) (θ : HolderSpace α X (Vec d)) (V : Fin l → HolderSpace α X (Vec d))
    (hReg : ∀ x : X, (Matrix.gram ℝ
      (fun a => (Fin.cons θ V : Fin (l + 1) → HolderSpace α X (Vec d)) a x)).det ≠ 0)
    (x : X) (D : Vec l →L[ℝ] Vec d) (hD : ∀ a, V a x = D (EuclideanSpace.single a 1)) :
    holderChartNormalProjection (Fin.cons θ V) x =
      (sphericalChartRadialDifferential l d (θ x, D)).rangeᗮ.starProjection := by
  rw [holderChartNormalProjection_apply_eq_starProjection hα (Fin.cons θ V) hReg]
  have h : (fun a => (Fin.cons θ V : Fin (l + 1) → HolderSpace α X (Vec d)) a x) =
      Fin.cons (θ x) (fun a : Fin l => D (EuclideanSpace.single a 1)) := by
    funext a
    refine Fin.cases ?_ (fun j => ?_) a
    · simp only [Fin.cons_zero]
    · simpa only [Fin.cons_succ] using hD j
  rw [h, span_range_radialColumns]

end

end Schauder.Analyticity
