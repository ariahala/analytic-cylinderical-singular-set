import Schauder.Geometry.Link.Jets.LinkChartJetSmooth
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open Filter
open scoped BigOperators InnerProductSpace Topology

theorem LinkAtlas.linkFrameJet_one_eq_on_overlap {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i j : Fin A.count) {p q : Vec l}
    (hp : p ∈ (A.param i).source) (hq : q ∈ (A.param j).source)
    (h : (A.param i) p = (A.param j) q) (a : Fin 1 → Fin d) :
    linkFrameJet (A.param i) u.val 1 a p =
      linkFrameJet (A.param j) u.val 1 a q := by
  classical
  let E : Vec d := EuclideanSpace.single (a 0) 1
  let C (m : Fin A.count) (r : Vec l) : Vec l :=
    ∑ b : Fin l, projectedChartCoeff (A.param m) r b (a 0) • EuclideanSpace.single b 1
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
        projectedChartCoeff x r c (a 0) = ∑ t : Fin l, g⁻¹ c t * B t := rfl
    have hinv : g * g⁻¹ = 1 :=
      Matrix.mul_nonsing_inv g (ne_of_gt (A.posDef_chartMetric hr).det_pos).isUnit
    have hpair (b : Fin l) : ⟪X b, D (C m r)⟫_ℝ = B b := calc
      _ = ∑ c : Fin l, g b c * (∑ t : Fin l, g⁻¹ c t * B t) := by
        change ⟪X b, D (∑ c : Fin l,
          projectedChartCoeff x r c (a 0) • EuclideanSpace.single c 1)⟫_ℝ = _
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
  have hframe (m : Fin A.count) (r : Vec l) :
      linkFrameJet (A.param m) u.val 1 a r =
        (sphericalNormalFiber Γ ((A.param m) r)).starProjection
          (fderiv ℝ (fun t : Vec l => (u.val ((A.param m) t)).val) r (C m r)) := by
    let e : (Fin 1 → Fin l) ≃ Fin l :=
      { toFun := fun I => I 0
        invFun := fun b _ => b
        left_inv := fun I => funext fun t => congrArg I (Fin.eq_zero t).symm
        right_inv := fun _ => rfl }
    simp only [linkFrameJet, Fin.prod_univ_one, linkChartJet_one_eq, chartPartial, C,
      map_sum, map_smul]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  let τ (r : Vec l) := (A.param j).symm ((A.param i) r)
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
  have hchain (F : Γ → Vec d)
      (hF : DifferentiableAt ℝ (fun t : Vec l => F ((A.param j) t)) q) :
      fderiv ℝ (fun t : Vec l => F ((A.param i) t)) p =
        (fderiv ℝ (fun t : Vec l => F ((A.param j) t)) q).comp (fderiv ℝ τ p) := by
    have hD : HasFDerivAt (fun t : Vec l => F ((A.param j) t))
        (fderiv ℝ (fun t : Vec l => F ((A.param j) t)) q) (τ p) := by
      rw [hτ]
      exact hF.hasFDerivAt
    exact ((hD.comp p hτd.hasFDerivAt).congr_of_eventuallyEq
      (hover.mono fun _ hr => congrArg F hr.symm)).fderiv
  have hchart := hchain (Subtype.val : Γ → Vec d)
    (((A.smooth_param j 1).contDiffAt ((A.param j).open_source.mem_nhds hq)).differentiableAt
      (by norm_num))
  have hdir : fderiv ℝ τ p (C i p) = C j q := by
    apply A.regular_param j q hq
    rw [← ContinuousLinearMap.comp_apply, ← hchart, hproject i hp, hproject j hq, h]
  have hvalue := hchain (fun θ : Γ => (u.val θ).val)
    (((u.property j 1).contDiffAt ((A.param j).open_source.mem_nhds hq)).differentiableAt
      (by norm_num))
  rw [hframe i p, hframe j q, hvalue, ContinuousLinearMap.comp_apply, hdir, h]

end Schauder
