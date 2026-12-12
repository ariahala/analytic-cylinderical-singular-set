import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Charts.LinkTangentFiber

namespace Schauder

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The chart Jacobi operator preserves real linear combinations of smooth
normal sections. -/
theorem LinkAtlas.linkJacobiAt_linear_combination (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (u v w : SmoothNormalSection A)
    (s t : ℝ) (hw : ∀ θ : Γ, (w.val θ).val = s • (u.val θ).val + t • (v.val θ).val)
    (i : Fin A.count) (p : (A.param i).source) :
    linkJacobiAt A w i p = s • linkJacobiAt A u i p + t • linkJacobiAt A v i p := by
  let x := A.param i
  let P (q : Vec l) := (sphericalNormalFiber Γ (x q)).starProjection
  let f (a : SmoothNormalSection A) (q : Vec l) := (a.val (x q)).val
  let D (a : SmoothNormalSection A) (j : Fin l) (q : Vec l) :=
    P q (chartPartial j (f a) q)
  have hp : (p : Vec l) ∈ x.source := p.property
  have hf : f w = fun q => s • f u q + t • f v q :=
    funext fun q => hw (x q)
  have hSmooth (a : SmoothNormalSection A) {q : Vec l} (hq : q ∈ x.source) :
      ContDiffAt ℝ 2 (f a) q :=
    (a.property i 2).contDiffAt (x.open_source.mem_nhds hq)
  have hpartial {q : Vec l} {a b c : Vec l → Vec d}
      (ha : DifferentiableAt ℝ a q) (hb : DifferentiableAt ℝ b q)
      (hc : Filter.EventuallyEq (nhds q) c (fun r => s • a r + t • b r))
      (j : Fin l) :
      chartPartial j c q = s • chartPartial j a q + t • chartPartial j b q := by
    have hderiv :
        fderiv ℝ (fun r => s • a r + t • b r) q =
          s • fderiv ℝ a q + t • fderiv ℝ b q :=
      ((ha.hasFDerivAt.const_smul s).add (hb.hasFDerivAt.const_smul t)).fderiv
    simp only [chartPartial, hc.fderiv_eq, hderiv, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply]
  have hD (j : Fin l) {q : Vec l} (hq : q ∈ x.source) :
      D w j q = s • D u j q + t • D v j q := by
    have he : Filter.EventuallyEq (nhds q) (f w) (fun r => s • f u r + t • f v r) :=
      Filter.Eventually.of_forall (fun r => congrFun hf r)
    have h := hpartial ((hSmooth u hq).differentiableAt (by norm_num))
      ((hSmooth v hq).differentiableAt (by norm_num)) he j
    simp only [D, h, map_add, map_smul]
  have hP : ContDiffAt ℝ 1 P (p : Vec l) :=
    A.contDiffAt_sphericalNormalProjection hsphere hp 1
  have hDiffD (a : SmoothNormalSection A) (j : Fin l) :
      DifferentiableAt ℝ (D a j) (p : Vec l) := by
    have hj : ContDiffAt ℝ 1 (chartPartial j (f a)) (p : Vec l) :=
      ((hSmooth a hp).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
    exact (hP.clm_apply hj).differentiableAt (by norm_num)
  have hPartialD (j k : Fin l) :
      chartPartial j (D w k) p =
        s • chartPartial j (D u k) p + t • chartPartial j (D v k) p := by
    have he : Filter.EventuallyEq (nhds (p : Vec l)) (D w k)
        (fun q => s • D u k q + t • D v k q) := by
      filter_upwards [x.open_source.mem_nhds hp] with q hq
      exact hD k hq
    exact hpartial (hDiffD u k) (hDiffD v k) he j
  have hscale (c : ℝ) (a b : Vec d) :
      c • (s • a + t • b) = s • (c • a) + t • (c • b) := by
    rw [smul_add, smul_comm c s, smul_comm c t]
  have hJet (I : Fin 2 → Fin l) :
      linkChartJet x w.val 2 p I =
        s • linkChartJet x u.val 2 p I + t • linkChartJet x v.val 2 p I := by
    let J (a : SmoothNormalSection A) :=
      P p (chartPartial (I 0) (D a (I 1)) p) -
        ∑ j : Fin l, linkChristoffel x p (I 0) (I 1) j • D a j p
    simp only [linkChartJet_two_eq]
    change J w = s • J u + t • J v
    simp only [J, hPartialD, hD _ hp, map_add, map_smul, hscale,
      Finset.sum_add_distrib, smul_sub, Finset.smul_sum] <;> abel
  have hLap : linkNormalLaplacianAt A w i p =
      s • linkNormalLaplacianAt A u i p + t • linkNormalLaplacianAt A v i p := by
    rw [A.linkNormalLaplacianAt_trace w i p, A.linkNormalLaplacianAt_trace u i p,
      A.linkNormalLaplacianAt_trace v i p]
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ => ?_
    let c := (linkChartMetric x (p : Vec l))⁻¹ (I 0) (I 1)
    exact (congrArg (fun z : Vec d => c • z) (hJet I)).trans
      (hscale c (linkChartJet x u.val 2 p I) (linkChartJet x v.val 2 p I))
  simp only [linkJacobiAt, hLap, hw (A.param i p.val), inner_add_right, real_inner_smul_right,
    add_smul, mul_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum] <;> abel

end Schauder
