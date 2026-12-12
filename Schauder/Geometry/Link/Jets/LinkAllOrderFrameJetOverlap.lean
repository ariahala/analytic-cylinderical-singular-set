import Schauder.Geometry.Link.Jets.LinkAllOrderChartJetTransition
import Schauder.Geometry.Link.Jets.LinkFirstFrameJetOverlap

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

set_option maxHeartbeats 800000 in
/-- The transition differential carries the chart coefficients of a projected ambient
basis vector to its coefficients in the other chart. -/
private theorem projectedChartCoeff_transition {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (a : Fin d) (s : Fin l) :
    let τ : Vec l → Vec l := fun z => (A.param j).symm ((A.param i) z)
    (∑ b : Fin l, projectedChartCoeff (A.param i) p b a * (chartPartial b τ p) s) =
      projectedChartCoeff (A.param j) q s a := by
  classical
  intro τ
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
  have htgt : (A.param i) p ∈ (A.param j).target := by
    rw [h]
    exact (A.param j).map_source hq
  have hτ : τ p = q := by
    change (A.param j).symm ((A.param i) p) = q
    rw [h, (A.param j).left_inv hq]
  have hτd : DifferentiableAt ℝ τ p :=
    (A.contDiffAt_transition hp htgt 1).differentiableAt (by norm_num)
  have hover : ∀ᶠ r in 𝓝 p, (A.param j) (τ r) = (A.param i) r := by
    have hnear : ∀ᶠ r in 𝓝 p, (A.param i) r ∈ (A.param j).target :=
      (A.param i).continuousAt hp ((A.param j).open_target.mem_nhds htgt)
    exact hnear.mono fun _ hr => (A.param j).right_inv hr
  let x (r : Vec l) : Vec d := ((A.param i) r).val
  let y (r : Vec l) : Vec d := ((A.param j) r).val
  have hyd : DifferentiableAt ℝ y q :=
    ((A.smooth_param j 1).contDiffAt
      ((A.param j).open_source.mem_nhds hq)).differentiableAt (by norm_num)
  have hdy : HasFDerivAt y (fderiv ℝ y q) (τ p) := by
    rw [hτ]
    exact hyd.hasFDerivAt
  have hgerm : x =ᶠ[𝓝 p] fun r => y (τ r) :=
    hover.mono fun _ hr => congrArg (Subtype.val : Γ → Vec d) hr.symm
  have hchart : fderiv ℝ x p = (fderiv ℝ y q).comp (fderiv ℝ τ p) :=
    ((hdy.comp p hτd.hasFDerivAt).congr_of_eventuallyEq hgerm).fderiv
  have hdir : fderiv ℝ τ p (C i p) = C j q := by
    apply A.regular_param j q hq
    change fderiv ℝ y q (fderiv ℝ τ p (C i p)) = fderiv ℝ y q (C j q)
    rw [← ContinuousLinearMap.comp_apply, ← hchart]
    change fderiv ℝ (fun t : Vec l => ((A.param i) t).val) p (C i p) =
      fderiv ℝ (fun t : Vec l => ((A.param j) t).val) q (C j q)
    rw [hproject i hp, hproject j hq, h]
  let L : Vec l →ₗ[ℝ] ℝ :=
    { toFun := fun v => v s
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hleft : L (fderiv ℝ τ p (C i p)) =
      ∑ b : Fin l, projectedChartCoeff (A.param i) p b a * (chartPartial b τ p) s := by
    change L (fderiv ℝ τ p (∑ b : Fin l,
      projectedChartCoeff (A.param i) p b a • EuclideanSpace.single b 1)) = _
    simp only [map_sum, map_smul, smul_eq_mul] <;> rfl
  have hsingle (b : Fin l) :
      (EuclideanSpace.single b (1 : ℝ)) s = if b = s then 1 else 0 := by
    by_cases hb : b = s
    · subst b
      first
      | simp [EuclideanSpace.single_apply]
      | simp [EuclideanSpace.single, PiLp.single_apply]
      | simp
    · have hs := Ne.symm hb
      first
      | simp [EuclideanSpace.single_apply, hb, hs]
      | simp [EuclideanSpace.single, PiLp.single_apply, hb, hs]
      | simp [hb, hs]
  have hright : L (C j q) = projectedChartCoeff (A.param j) q s a := by
    change L (∑ b : Fin l,
      projectedChartCoeff (A.param j) q b a • EuclideanSpace.single b 1) = _
    simp only [map_sum, map_smul, smul_eq_mul]
    change (∑ b : Fin l, projectedChartCoeff (A.param j) q b a *
      (EuclideanSpace.single b (1 : ℝ)) s) = _
    calc
      _ = projectedChartCoeff (A.param j) q s a *
          (EuclideanSpace.single s (1 : ℝ)) s := by
        refine Finset.sum_eq_single_of_mem s (Finset.mem_univ s) ?_
        intro b _ hb
        rw [hsingle b, if_neg hb, mul_zero]
      _ = _ := by rw [hsingle s, if_pos rfl, mul_one]
  rw [← hleft, hdir, hright]

theorem LinkAtlas.linkFrameJet_eq_on_overlap {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (k : ℕ) (a : Fin k → Fin d) :
    linkFrameJet (A.param i) u.val k a p = linkFrameJet (A.param j) u.val k a q := by
  classical
  let τ : Vec l → Vec l := fun z => (A.param j).symm ((A.param i) z)
  let C (b : Fin k) (r : Fin l) := projectedChartCoeff (A.param i) p r (a b)
  let B (b : Fin k) (s : Fin l) := projectedChartCoeff (A.param j) q s (a b)
  let M (r s : Fin l) := (chartPartial r τ p) s
  let G (J : Fin k → Fin l) := linkChartJet (A.param j) u.val k q J
  have htransition (I : Fin k → Fin l) :
      linkChartJet (A.param i) u.val k p I =
        ∑ J : Fin k → Fin l, (∏ b : Fin k, M (I b) (J b)) • G J :=
    A.linkChartJet_transition hsphere u i j hp hq h k I
  have hslot (b : Fin k) (s : Fin l) : (∑ r : Fin l, C b r * M r s) = B b s :=
    projectedChartCoeff_transition A i j hp hq h (a b) s
  have hweights (J : Fin k → Fin l) :
      (∑ I : Fin k → Fin l, ∏ b : Fin k, C b (I b) * M (I b) (J b)) =
        ∏ b : Fin k, B b (J b) := calc
    _ = ∏ b : Fin k, ∑ r : Fin l, C b r * M r (J b) := by
      let f (b : Fin k) (r : Fin l) := C b r * M r (J b)
      change (∑ I : Fin k → Fin l, ∏ b : Fin k, f b (I b)) =
        ∏ b : Fin k, ∑ r : Fin l, f b r
      first
      | exact (Fintype.prod_sum f).symm
      | rw [Fintype.prod_sum]
      | simpa using (Finset.prod_univ_sum (fun _ : Fin k => (Finset.univ : Finset (Fin l))) f).symm
    _ = _ := Finset.prod_congr rfl fun b _ => hslot b (J b)
  change (∑ I : Fin k → Fin l, (∏ b : Fin k, C b (I b)) •
    linkChartJet (A.param i) u.val k p I) =
      ∑ J : Fin k → Fin l, (∏ b : Fin k, B b (J b)) • G J
  calc
    _ = ∑ I : Fin k → Fin l, ∑ J : Fin k → Fin l,
        (∏ b : Fin k, C b (I b) * M (I b) (J b)) • G J := by
      simp only [htransition, Finset.smul_sum, smul_smul, Finset.prod_mul_distrib]
    _ = ∑ J : Fin k → Fin l, ∑ I : Fin k → Fin l,
        (∏ b : Fin k, C b (I b) * M (I b) (J b)) • G J := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [← Finset.sum_smul, hweights]

end Schauder
