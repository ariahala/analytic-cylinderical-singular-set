import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderChartCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHigherHolderSpaces
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyGlobalHolderCurvature
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderCurvatureSplitting
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMinimalGraphAtlas

/-! # Compatibility of the higher and base projected curvature maps -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti TopologicalSpace
open scoped NNReal ContDiff Topology InnerProductSpace

noncomputable section

variable {l d k : ℕ} {α : ℝ≥0} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem injective_chartDerivative_of_linearIndependent
    (D : Vec l →L[ℝ] Vec d) (h : LinearIndependent ℝ (fun a : Fin l => D (EuclideanSpace.single a 1))) :
    Function.Injective D := by
  let B := (EuclideanSpace.basisFun (Fin l) ℝ).toBasis
  have he : B.constr ℝ (fun a : Fin l => D (EuclideanSpace.single a 1)) = D.toLinearMap := by
    apply B.ext
    intro a
    rw [Module.Basis.constr_basis]
    simp only [B, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    rfl
  change Function.Injective D.toLinearMap
  rw [← he]
  exact B.injective_constr_of_linearIndependent h

private def chartOrderCongrL {m n : ℕ} (h : m = n) (Ω : Opens (Vec l)) :
    CkHolderSpaceOn m α Ω (Vec d) →L[ℝ] CkHolderSpaceOn n α Ω (Vec d) := by
  subst n
  exact ContinuousLinearMap.id ℝ _

private theorem chartOrderCongrL_apply {m n : ℕ} (h : m = n) (Ω : Opens (Vec l))
    (u : CkHolderSpaceOn m α Ω (Vec d)) (p : Ω) :
    chartOrderCongrL h Ω u p = u p := by
  subst n
  rfl

private theorem eventually_norm_lt_apply {S T : Type*}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (I : S →L[ℝ] T) (w : S) {r : ℝ} (h : ‖I w‖ < r) :
    ∀ᶠ x in 𝓝 w, ‖I x‖ < r :=
  ((I.continuous.tendsto w).norm).eventually_lt_const h

private theorem ball_of_norm_lt {E : Type*} [NormedAddCommGroup E] {w : E} {r : ℝ}
    (h : ‖w‖ < r) : w ∈ ball (0 : E) r := mem_ball_zero_iff.mpr h

set_option cleanup.letToHave false in
set_option maxHeartbeats 3500000 in
/-- At every smooth minimal height in one fixed base Hölder ball, the
geometric curvature operator has a compatible analytic realization in each
higher Hölder norm. -/
theorem AnnularChartCover.exists_analyticAt_higherHolderCurvature
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hα : α ≤ 1) {ε : ℝ}
    (hε : 0 < ε) (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    (hM : RepresentsProjectedLinkCurvature C ε M) :
    ∃ r : ℝ, 0 < r ∧ ∀ (k : ℕ) (W₀ : linkNormalChartHolderSpace C (2 + k) α),
      ‖linkHigherHolderHeightInclusionL C hα k W₀‖ < r →
      let v₀ := holderHeightSection C (linkHigherHolderHeightInclusionL C hα k W₀)
      isC2MinimalLinkGraph A v₀ →
      (∀ i, ContDiffOn ℝ (k + 3 : ℕ) (fun q => (v₀ (A.param i q)).val) (A.param i).source) →
      ∃ M' : linkNormalChartHolderSpace C (2 + k) α → linkNormalChartHolderSpace C k α,
        AnalyticAt ℝ M' W₀ ∧ ∀ᶠ W in 𝓝 W₀,
          linkNormalChartHolderToCurvatureL C hα k (M' W) = M (linkHigherHolderHeightInclusionL C hα k W) := by
  classical
  obtain ⟨ρ, hρ, hReg⟩ := exists_normalGraph_regular_on_chart_cover (α := α) A C hsphere
  let r := min ρ ε
  have hr : 0 < r := lt_min hρ hε
  refine ⟨r, hr, ?_⟩
  intro k W₀ hw v₀ hv₀ hsmooth
  let I := linkHigherHolderHeightInclusionL C hα k
  let S := linkNormalChartHolderSpace C (2 + k) α
  let T := linkNormalChartHolderSpace C k α
  let U (j : Fin C.count) : Set (Vec l) := (A.param (C.index j)).source
  let K (j : Fin C.count) := closedBall (C.center j) (2 * C.radius j)
  let Ω (j : Fin C.count) := C.heightChartOpens j
  have hΩK (j : Fin C.count) : (Ω j : Set (Vec l)) ⊆ K j := ball_subset_closedBall
  have hKU (j : Fin C.count) : K j ⊆ U j := (C.good j).2
  have hK (j : Fin C.count) : IsCompact (K j) := isCompact_closedBall _ _
  have hKconv (j : Fin C.count) : Convex ℝ (K j) := convex_closedBall _ _
  have hU (j : Fin C.count) : IsOpen (U j) := (A.param (C.index j)).open_source
  have hconv (j : Fin C.count) : Convex ℝ (Ω j : Set (Vec l)) := convex_ball _ _
  let ord (j : Fin C.count) : CkHolderSpaceOn (2 + k) α (Ω j) (Vec d) →L[ℝ]
      CkHolderSpaceOn (k + 2) α (Ω j) (Vec d) := chartOrderCongrL (Nat.add_comm 2 k) (Ω j)
  have hord (j : Fin C.count) (u : CkHolderSpaceOn (2 + k) α (Ω j) (Vec d)) (q : Ω j) :
      ord j u q = u q := chartOrderCongrL_apply _ _ _ _
  let x (j : Fin C.count) (q : Vec l) := (A.param (C.index j) q).val
  let Y (j : Fin C.count) (q : Vec l) := x j q + (v₀ (A.param (C.index j) q)).val
  let P (j : Fin C.count) (q : Vec l) := (sphericalNormalFiber Γ (A.param (C.index j) q)).starProjection
  let X₀ (j : Fin C.count) : CkHolderSpaceOn (k + 2) α (Ω j) (Vec d) :=
    contDiffChartHolder (Ω j) (hΩK j) (hKU j) (hK j) (hKconv j) (hU j) hα (x j)
      (A.smooth_param (C.index j) ((k + 2) + 1))
  let P₀ (j : Fin C.count) : CkHolderSpaceOn k α (Ω j) (Vec d →L[ℝ] Vec d) :=
    contDiffChartHolder (Ω j) (hΩK j) (hKU j) (hK j) (hKconv j) (hU j) hα (P j)
      (fun p hp => (A.contDiffAt_sphericalNormalProjection hsphere hp (k + 1)).contDiffWithinAt)
  have hX₀ (j : Fin C.count) (q : Ω j) : X₀ j q = x j q :=
    contDiffChartHolder_apply _ _ _ _ _ _ _ _ _ q
  have hP₀ (j : Fin C.count) (q : Ω j) : P₀ j q = P j q :=
    contDiffChartHolder_apply _ _ _ _ _ _ _ _ _ q
  have hSphere (v : NormalSection Γ) (j : Fin C.count) (p : Vec l) :
      ‖(linkNormalGraphChart A v (C.index j) p).val‖ = 1 := by
    change ‖linkDirection v (A.param (C.index j) p)‖ = 1
    simpa only [Metric.mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere v (A.param (C.index j) p) (hsphere _)
  have hNe (v : NormalSection Γ) (j : Fin C.count) (p : Vec l) :
      x j p + (v (A.param (C.index j) p)).val ≠ 0 := by
    intro hz
    have h := hSphere v j p
    change ‖‖x j p + (v (A.param (C.index j) p)).val‖⁻¹ •
      (x j p + (v (A.param (C.index j) p)).val)‖ = 1 at h
    simp [hz] at h
  have hY₀ (j : Fin C.count) (q : Ω j) : Y j q = X₀ j q + ord j (W₀.val j) q := by
    rw [hX₀, hord]
    exact congrArg (x j q + ·) (holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα k W₀ j q)
  have hY (j : Fin C.count) : ContDiffOn ℝ ((k + 2) + 1 : ℕ) (Y j) (U j) :=
    (A.smooth_param (C.index j) ((k + 2) + 1)).add (hsmooth (C.index j))
  have hBaseReg (j : Fin C.count) (q : Vec l) (hq : q ∈ U j) :
      let Z := fun p => ‖Y j p‖⁻¹ • Y j p
      LinearIndependent ℝ (Fin.cons (Z q) (fun a : Fin l => chartPartial a Z q)) := by
    apply linearIndependent_sphericalChartFrame (f := fun p => (linkNormalGraphChart A v₀ (C.index j) p).val)
    · exact hSphere v₀ j
    · have h := (hY j).contDiffAt ((hU j).mem_nhds hq)
      exact (((h.norm ℝ (hNe v₀ j q)).inv (norm_ne_zero_iff.mpr (hNe v₀ j q))).smul h).differentiableAt
        (by exact_mod_cast (show (k + 2) + 1 ≠ 0 by omega))
    · exact ((hv₀.2.2 (C.index j)).2 q hq).1
  have chart (j : Fin C.count) := exists_analyticAt_higherHolderChartCurvature (hconv j) hα
    (hΩK j) (hKU j) (hK j) (hKconv j) (hU j) (X₀ j) (ord j (W₀.val j)) (Y j) (hY₀ j) (hY j)
    (fun p _ => hNe v₀ j p) (P₀ j) (hBaseReg j)
  choose F hAF hF using chart
  let J (j : Fin C.count) : S →L[ℝ] CkHolderSpaceOn (k + 2) α (Ω j) (Vec d) :=
    (ord j).comp ((ContinuousLinearMap.proj j).comp S.subtypeL)
  let F' (W : S) : LinkHolderChartJets C k α := fun j => F j (J j W)
  have hAJ (j : Fin C.count) : AnalyticAt ℝ (J j) W₀ :=
    @ContinuousLinearMap.analyticAt ℝ _ ↥S _ _ (CkHolderSpaceOn (k + 2) α (Ω j) (Vec d)) _ _ (J j) W₀
  have hAF' : AnalyticAt ℝ F' W₀ := AnalyticAt.pi fun j =>
    (hAF j).comp (f := J j) (x := W₀) (hAJ j)
  have hJt (j : Fin C.count) : Tendsto (J j) (𝓝 W₀) (𝓝 (ord j (W₀.val j))) :=
    (J j).continuous.tendsto' W₀ _ rfl
  have hF' := Filter.eventually_all.mpr fun j => (hJt j).eventually (hF j)
  have hnear : ∀ᶠ W : S in 𝓝 W₀, ‖I W‖ < r :=
    @eventually_norm_lt_apply ↥S ↥(linkNormalHolderHeightSpace C α)
      (Submodule.normedAddCommGroup S) (Submodule.normedSpace S)
      (Submodule.normedAddCommGroup _) (Submodule.normedSpace _) I W₀ r hw
  have hRep (W : S) (j : Fin C.count) (q : Ω j) :
      (holderHeightSection C (I W) (A.param (C.index j) q)).val = W.val j q :=
    holderHeightSection_linkHigherHolderHeightInclusionL_apply C hα k W j q
  have hEval : ∀ᶠ W : S in 𝓝 W₀,
      let v := holderHeightSection C (I W)
      Topology.IsEmbedding (linkDirection v) ∧
      ∀ (j : Fin C.count) (q : Ω j),
        let f := fun p => (linkNormalGraphChart A v (C.index j) p).val
        ContDiffAt ℝ 2 f q ∧ Function.Injective (fderiv ℝ f q) ∧
        F' W j q = (projectedLinkMeanCurvatureInChart A v (C.index j) q).val := by
    filter_upwards [hF', hnear] with W hFW hn
    let v := holderHeightSection C (I W)
    have he := (hReg (I W).val (hn.trans_le (min_le_left _ _)) v (holderHeightSection_apply C (I W))).1
    refine ⟨he, fun j q => ?_⟩
    let ψ := linkNormalGraphChart A v (C.index j)
    have hJ (p : Ω j) : J j W p = W.val j p := hord j (W.val j) p
    have hψ (p : Ω j) : (ψ p).val = ‖X₀ j p + J j W p‖⁻¹ • (X₀ j p + J j W p) := by
      rw [hX₀, hJ, ← hRep]
      rfl
    have hj := hFW j _ ψ hψ q
    have hD := injective_chartDerivative_of_linearIndependent _ hj.2
    have hq : (q : Vec l) ∈ U j := hKU j (hΩK j q.property)
    have hC : ContDiffAt ℝ 2 (fun p => (ψ p).val) q := by
      have hx := (A.smooth_param (C.index j) 2).contDiffAt ((hU j).mem_nhds hq)
      let height (p : Vec l) := (v (A.param (C.index j) p)).val
      have hrepr (p : C.heightChartOpens j) : height p = W.val j p := hRep W j p
      have hv' : ContDiffOn ℝ (2 + k : ℕ) height (Ω j) := (W.val j).contDiffOn (g := height) hrepr
      have horder : (2 : WithTop ℕ∞) ≤ ((2 + k : ℕ) : WithTop ℕ∞) :=
        by exact_mod_cast (show 2 ≤ 2 + k by omega)
      have hv : ContDiffAt ℝ 2 height (q : Vec l) :=
        (hv'.of_le horder).contDiffAt ((Ω j).isOpen.mem_nhds q.property)
      have hh := hx.add hv
      exact ((hh.norm ℝ (hNe v j q)).inv (norm_ne_zero_iff.mpr (hNe v j q))).smul hh
    refine ⟨hC, hD, ?_⟩
    rw [hj.1, hP₀, sphericalChartMeanCurvatureOfJet_linkNormalGraphChart_eq A v hq he hC hD]
    rfl
  have hMem : ∀ᶠ W : S in 𝓝 W₀, F' W ∈ T := hEval.mono fun W hW => by
    apply (mem_linkNormalChartHolderSpace C k _).2
    let v := holderHeightSection C (I W)
    constructor
    · intro j q
      rw [(hW.2 j q).2.2]
      exact (projectedLinkMeanCurvatureInChart A v (C.index j) q).property
    · intro i p j q he
      have hi := hW.2 i p
      have hj := hW.2 j q
      rw [hi.2.2, hj.2.2]
      exact projectedLinkMeanCurvatureInChart_val_eq_on_overlap A v
        (hKU i (hΩK i p.property)) (hKU j (hΩK j q.property)) he hW.1 hi.1 hj.1 hi.2.1 hj.2.1
  let M' (W : S) : T := if h : F' W ∈ T then ⟨F' W, h⟩ else 0
  have hM' : ∀ᶠ W : S in 𝓝 W₀, (M' W).val = F' W := hMem.mono fun W hW => by
    simp only [M', dite_eq_left hW]
  refine ⟨M', analyticAt_of_eventuallyEq_subtype_val _ (isClosed_linkNormalChartHolderSpace C k α) hAF' hM', ?_⟩
  filter_upwards [hM', hEval, hnear] with W hW hF_W hWnear
  apply Subtype.ext
  funext j
  apply HolderSpace.ext
  intro q
  have hIball : I W ∈ ball (0 : linkNormalHolderHeightSpace C α) ε :=
    @ball_of_norm_lt ↥(linkNormalHolderHeightSpace C α) (Submodule.normedAddCommGroup _) (I W) ε
      (hWnear.trans_le (min_le_right ρ ε))
  rw [linkNormalChartHolderToCurvatureL_apply, hW, (hF_W.2 j (C.coreToHeight j q)).2.2,
    hM (I W) hIball (holderHeightSection C (I W)) (holderHeightSection_apply C (I W))]
  rfl

end

end Schauder.Analyticity
