import Schauder.Geometry.Link.Jets.LinkFirstFrameJetOverlap

namespace Schauder

open scoped BigOperators InnerProductSpace

/-- The projected chart coefficients reconstruct the tangent projection of an
ambient coordinate vector. -/
theorem LinkAtlas.sum_projectedChartCoeff_smul_chartVector_eq_starProjection
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (a : Fin d) :
    (∑ b : Fin l, projectedChartCoeff (A.param i) p b a • linkChartVector (A.param i) b p) =
      (linkTangentFiber Γ ((A.param i) p)).starProjection
        (EuclideanSpace.single a 1 : Vec d) := by
  classical
  let E : Vec d := EuclideanSpace.single a 1
  let C (m : Fin A.count) (r : Vec l) : Vec l :=
    ∑ b : Fin l, projectedChartCoeff (A.param m) r b a • EuclideanSpace.single b 1
  have hproject (m : Fin A.count) {r : Vec l} (hr : r ∈ (A.param m).source) :
      fderiv ℝ (fun t : Vec l => ((A.param m) t).val) r (C m r) =
        (linkTangentFiber Γ ((A.param m) r)).starProjection E := by
    let x := A.param m
    let D := fderiv ℝ (fun t : Vec l => (x t).val) r
    let X (b : Fin l) := linkChartVector x b r
    let g := linkChartMetric x r
    let B (b : Fin l) := ⟪X b, E⟫_ℝ
    let W := linkTangentFiber Γ (x r)
    have hW : W = D.toLinearMap.range :=
      A.linkTangentFiber_eq_range_chartDerivative hr
    have hmem : D (C m r) ∈ W := by
      rw [hW]
      exact ⟨C m r, rfl⟩
    have hvec (b : Fin l) : D (EuclideanSpace.single b 1) = X b := rfl
    have hgram (b c : Fin l) : ⟪X b, X c⟫_ℝ = g b c := rfl
    have hcoeff (c : Fin l) :
        projectedChartCoeff x r c a = ∑ t : Fin l, g⁻¹ c t * B t := rfl
    have hinv : g * g⁻¹ = 1 :=
      Matrix.mul_nonsing_inv g (ne_of_gt (A.posDef_chartMetric hr).det_pos).isUnit
    have hpair (b : Fin l) : ⟪X b, D (C m r)⟫_ℝ = B b := calc
      _ = ∑ c : Fin l, g b c * (∑ t : Fin l, g⁻¹ c t * B t) := by
        change ⟪X b, D (∑ c : Fin l,
          projectedChartCoeff x r c a • EuclideanSpace.single c 1)⟫_ℝ = _
        simp only [map_sum, map_smul, inner_sum, real_inner_smul_right, hvec, hgram, hcoeff]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      _ = ∑ t : Fin l, (g * g⁻¹) b t * B t := by
        change (∑ c : Fin l, g b c * (∑ t : Fin l, g⁻¹ c t * B t)) =
          ∑ t : Fin l, (∑ c : Fin l, g b c * g⁻¹ c t) * B t
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      _ = B b := by
        rw [hinv]
        simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
          Finset.mem_univ, ite_true]
    have horth : E - D (C m r) ∈ Wᗮ := by
      change ∀ w ∈ W, ⟪w, E - D (C m r)⟫_ℝ = 0
      intro w hw
      rw [hW] at hw
      obtain ⟨v, rfl⟩ := hw
      let b := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
      have hv : (∑ c : Fin l, b.repr v c • EuclideanSpace.single c 1) = v := by
        simpa only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, b]
          using b.sum_repr v
      change ⟪D v, E - D (C m r)⟫_ℝ = 0
      rw [← hv, map_sum, sum_inner]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [map_smul, hvec, real_inner_smul_left, inner_sub_right, hpair]
      change b.repr v c * (B c - B c) = 0
      rw [sub_self, mul_zero]
    have hproj_mem : W.starProjection E ∈ W := by
      rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      exact (W.orthogonalProjectionOnto E).property
    have hproj_orth : E - W.starProjection E ∈ Wᗮ := by
      first
      | exact W.sub_starProjection_mem_orthogonal E
      | simpa only [Submodule.coe_orthogonalProjectionOnto_apply] using
          W.sub_orthogonalProjectionOnto_mem_orthogonal E
    have hdiff_mem : D (C m r) - W.starProjection E ∈ W :=
      W.sub_mem hmem hproj_mem
    have hdiff_orth : D (C m r) - W.starProjection E ∈ Wᗮ := by
      rw [show D (C m r) - W.starProjection E =
        (E - W.starProjection E) - (E - D (C m r)) by abel]
      exact Wᗮ.sub_mem hproj_orth horth
    change ∀ w ∈ W, ⟪w, D (C m r) - W.starProjection E⟫_ℝ = 0 at hdiff_orth
    have hsq : ‖D (C m r) - W.starProjection E‖ ^ 2 = 0 := by
      simpa only [real_inner_self_eq_norm_sq] using hdiff_orth _ hdiff_mem
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (mul_self_eq_zero.mp (by simpa only [pow_two] using hsq)))
  have h := hproject i hp
  simp only [C, E, map_sum, map_smul] at h
  exact h

end Schauder
