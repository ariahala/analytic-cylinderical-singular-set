import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaTaylor
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartDerivative
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartLinear
import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartSmooth
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderChartProduct
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # The covariant Simon frame in analytic Hölder chart fields -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter MeasureTheory Module Set TauCeti TopologicalSpace
open scoped ContDiff NNReal Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}
    {Ω : Opens (Vec l)}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private abbrev ChartField (m : ℕ) (α : ℝ≥0) (Ω : Opens (Vec l)) (V : Type*)
    [NormedAddCommGroup V] [NormedSpace ℝ V] := CkHolderSpaceOn m α Ω V

private theorem eq_iteratedFDeriv_const_at_zero {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) (j : ℕ) (p : Vec l) :
    iteratedFDeriv ℝ j (fun _ : Vec l => v) p = iteratedFDeriv ℝ j (fun _ : Vec l => v) 0 := by
  cases j with
  | zero => simp [iteratedFDeriv_zero_eq_comp]
  | succ j => simp [iteratedFDeriv_succ_const]

private def constantField {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) :
    ChartField m α Ω V :=
  CkHolderSpaceOn.ofContDiffOn (fun _ => v) contDiffOn_const
    (fun j _ => ⟨‖iteratedFDeriv ℝ j (fun _ : Vec l => v) 0‖, fun p =>
      le_of_eq (congrArg norm (eq_iteratedFDeriv_const_at_zero v j p.val))⟩)
    (by simpa only [eq_iteratedFDeriv_const_at_zero v m] using
      (memHolder_const' (X := Ω) (r := α)
        (c := iteratedFDeriv ℝ m (fun _ : Vec l => v) 0)))

@[simp] private theorem constantField_apply {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] (v : V) (p : Ω) :
    (constantField (m := m) (α := α) v) p = v :=
  CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _ _

private def constantFieldL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] :
    V →L[ℝ] ChartField m α Ω V :=
  LinearMap.mkContinuous
    { toFun := constantField
      map_add' u v := CkHolderSpaceOn.ext fun p => by simp [CkHolderSpaceOn.coe_add]
      map_smul' c v := CkHolderSpaceOn.ext fun p => by simp [CkHolderSpaceOn.coe_smul] }
    (m+1) fun v => by
      change ‖constantField (m := m) (α := α) (Ω := Ω) v‖ ≤ _
      let W := constantField (m := m) (α := α) (Ω := Ω) v
      have hrep := W.iteratedFDeriv_eq (g := fun _ => v) (fun p => (constantField_apply v p).symm)
      refine (W.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
        (M := fun _ => ‖v‖) (fun _ => norm_nonneg _) (fun i p => ?_)
        (K := 0) ?_).trans_eq ?_
      · rw [← hrep i p]
        cases hi : i.val with
        | zero => simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_apply,
            LinearIsometryEquiv.norm_map] using (le_rfl : ‖v‖ ≤ ‖v‖)
        | succ j => simp [iteratedFDeriv_succ_const]
      · intro p q
        rw [← hrep (Fin.last m) p, ← hrep (Fin.last m) q, Fin.val_last,
          eq_iteratedFDeriv_const_at_zero v m p.val, eq_iteratedFDeriv_const_at_zero v m q.val, edist_self]
        exact zero_le
      · simp

@[simp] private theorem constantFieldL_apply (V : Type*) [NormedAddCommGroup V]
    [NormedSpace ℝ V] (v : V) (p : Ω) :
    constantFieldL (m := m) (α := α) V v p = v := constantField_apply v p

private def holderChartApplyL {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1) :
    ChartField m α Ω (V →L[ℝ] W) →L[ℝ] ChartField m α Ω V →L[ℝ] ChartField m α Ω W :=
  holderChartBilinearL (ContinuousLinearMap.apply ℝ W).flip hconv hα

@[simp] private theorem holderChartApplyL_apply {V W : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    (f : ChartField m α Ω (V →L[ℝ] W)) (v : ChartField m α Ω V) (p : Ω) :
    holderChartApplyL hconv hα f v p = (f p) (v p) :=
  holderChartBilinearL_apply _ hconv hα f v p

private theorem fderiv_holderChartFamily_eval_of_rep {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set E} (hU : IsOpen U)
    (W : E → ChartField m α Ω V) (hW : AnalyticOnNhd ℝ W U)
    (f : E → Vec l → V) (heq : ∀ b ∈ U, ∀ x : Ω, W b x = f b x)
    {b : E} (hb : b ∈ U) (x : Ω) (t : E) :
    (fderiv ℝ W b t) x = fderiv ℝ (fun a => f a x) b t := by
  let L : ChartField m α Ω V →L[ℝ] V := chartHolderEvalL x
  have hd := L.hasFDerivAt.comp b (hW b hb).differentiableAt.hasFDerivAt
  have hEq : (fun a => f a x) =ᶠ[𝓝 b] L ∘ W := by
    filter_upwards [hU.mem_nhds hb] with a ha
    exact (heq a ha x).symm.trans (chartHolderEvalL_apply x (W a)).symm
  have hdiff := (hd.congr_of_eventuallyEq hEq).fderiv
  rw [hdiff, ContinuousLinearMap.comp_apply, show L = chartHolderEvalL x from rfl, chartHolderEvalL_apply]


private def angularFieldDerivL (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : Vec l) : ChartField (m+1) α Ω V →L[ℝ] ChartField m α Ω V :=
  (chartHolderCompLeftL (ContinuousLinearMap.apply ℝ V ξ)).comp chartFDerivL

private theorem angularFieldDerivL_apply_of_rep (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    (ξ : Vec l) (W : ChartField (m+1) α Ω V) {f : Vec l → V} (hf : ∀ x : Ω, f x = W x)
    (x : Ω) : angularFieldDerivL (m := m) V ξ W x = fderiv ℝ f x ξ := by
  rw [angularFieldDerivL, ContinuousLinearMap.comp_apply, chartHolderCompLeftL_apply,
    chartFDerivL_apply_of_rep W hf]
  rfl

/-- The fixed normal-projection derivative in a precompact angular chart
has a higher Hölder representative of every finite order. -/
theorem exists_normalProjectionDeriv_chartField (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K) (hKconv : Convex ℝ K)
    (hKS : K ⊆ (A.param i).source) (hΩK : (Ω : Set (Vec l)) ⊆ K) (hα : α ≤ 1) :
    ∃ N : CkHolderSpaceOn m α Ω (Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)),
      ∀ x : Ω, N x = fderiv ℝ
        (fun p => (sphericalNormalFiber Γ (A.param i p)).starProjection) x.val := by
  let f (p : Vec l) := (sphericalNormalFiber Γ (A.param i p)).starProjection
  have hf : ContDiffOn ℝ ∞ f (A.param i).source :=
    contDiffOn_infty.mpr fun k p hp =>
      (A.contDiffAt_sphericalNormalProjection hsphere hp k).contDiffWithinAt
  have hd : ContDiffOn ℝ (m+1 : ℕ) (fderiv ℝ f) (A.param i).source :=
    (hf.fderiv_of_isOpen (A.param i).open_source (m := ∞) (by simp)).of_le (by simp)
  refine ⟨contDiffChartHolder Ω hΩK hKS hK hKconv (A.param i).open_source hα _ hd,?_⟩
  exact contDiffChartHolder_apply Ω hΩK hKS hK hKconv (A.param i).open_source hα _ hd

attribute [local fun_prop] analyticAt_fst analyticAt_snd

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2400000 in
/-- Analytic direction and polar fields one order higher than the required
chart regularity give the actual covariant Simon frame in that regularity. -/
theorem exists_analytic_simonCovariantChartFrame
    (hk : k = l + 1) (i : Fin A.count) (hconv : Convex ℝ (Ω : Set (Vec l))) (hα : α ≤ 1)
    {U : Set E} (hU : IsOpen U) (v : E → NormalSection Γ)
    (D : E → ChartField (m+1) α Ω (Vec d))
    (T : E → ChartField (m+1) α Ω (Vec d →L[ℝ] Vec d))
    (hD : AnalyticOnNhd ℝ D U) (hT : AnalyticOnNhd ℝ T U)
    (hDrep : ∀ b ∈ U, ∀ x : Ω, D b x = linkDirection (v b) (A.param i x))
    (hTrep : ∀ b ∈ U, ∀ x : Ω, T b x = linkPolarNormalTransportAt (v b) (A.param i x))
    (N : ChartField m α Ω (Vec l →L[ℝ] (Vec d →L[ℝ] Vec d)))
    (hN : ∀ x : Ω, N x = fderiv ℝ
      (fun p => (sphericalNormalFiber Γ (A.param i p)).starProjection) x.val) :
    let J := SimonAreaFirstJet E n d l
    ∃ F : J → Fin (k+n) → ChartField m α Ω (Vec (d+n)),
      AnalyticOnNhd ℝ F {j : J | j.1 ∈ U} ∧
      ∀ j : J, j.1 ∈ U → ∀ x : Ω, ∀ a : Fin (k+n),
        F j a x = simonSliceEuclideanJetFrame A v hk i x j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2.1
          ((fderiv ℝ (fun p => (sphericalNormalFiber Γ (A.param i p)).starProjection) x.val).flip
            j.2.2.2.1 + j.2.2.2.2.2) a := by
  intro J
  let V := Vec d
  let L := V →L[ℝ] V
  let c (a : Fin (k+n)) := simonEuclideanChartCoords n hk (EuclideanSpace.single a 1)
  let downD := CkHolderSpaceOn.inclusionSuccL (k := m) (F := V) hconv hα
  let downT := CkHolderSpaceOn.inclusionSuccL (k := m) (F := L) hconv hα
  let app := holderChartApplyL (m := m) (V := V) (W := V) hconv hα
  let cst := constantFieldL (m := m) (α := α) (Ω := Ω) V
  let horizontal := (splitCoords d n).symm.toContinuousLinearMap.comp (inl ℝ V (Vec n))
  let q (j : J) := j.2.2.2.1
  let t (j : J) (a : Fin (k+n)) := j.2.2.1 (c a).1
  let Nξ (a : Fin (k+n)) := chartHolderCompLeftL (ContinuousLinearMap.apply ℝ L (c a).2) N
  let w (j : J) (a : Fin (k+n)) := app (Nξ a) (cst (q j)) + cst (j.2.2.2.2.2 (c a).2)
  let parD (j : J) (a : Fin (k+n)) := fderiv ℝ D j.1 (t j a)
  let parT (j : J) (a : Fin (k+n)) := fderiv ℝ T j.1 (t j a)
  let F (j : J) (a : Fin (k+n)) :=
    chartHolderCompLeftL horizontal
      (cst (j.2.1 (c a).1) + (c a).1.1 • downD (D j.1) +
        downD (parD j a) + app (downT (parT j a)) (cst (q j)) +
        app (downT (T j.1)) (cst (j.2.2.2.2.1 (c a).1)) +
        (angularFieldDerivL V (c a).2 (D j.1) +
          app (angularFieldDerivL L (c a).2 (T j.1)) (cst (q j)) +
          app (downT (T j.1)) (w j a))) +
      constantFieldL (Vec (d+n)) ((splitCoords d n).symm (0,(c a).1.2))
  refine ⟨F, ?_, ?_⟩
  · intro j hj
    refine analyticAt_pi_iff.mpr fun a => ?_
    have hβ : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.1) j := by fun_prop
    have ha₀ : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.2.1) j := by fun_prop
    have ht₀ : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.2.2.1) j := by fun_prop
    have hq : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.2.2.2.1) j := by fun_prop
    have hh₀ : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.2.2.2.2.1) j := by fun_prop
    have hζ₀ : AnalyticAt ℝ (fun z : SimonAreaFirstJet E n d l => z.2.2.2.2.2) j := by fun_prop
    have ha := ((ContinuousLinearMap.apply ℝ V (c a).1).analyticAt _).comp ha₀
    have ht := ((ContinuousLinearMap.apply ℝ E (c a).1).analyticAt _).comp ht₀
    have hh := ((ContinuousLinearMap.apply ℝ V (c a).1).analyticAt _).comp hh₀
    have hζ := ((ContinuousLinearMap.apply ℝ V (c a).2).analyticAt _).comp hζ₀
    have hDβ := (hD j.1 hj).comp hβ
    have hTβ := (hT j.1 hj).comp hβ
    have hDpar : AnalyticAt ℝ (fun z => parD z a) j :=
      ((ContinuousLinearMap.apply ℝ (ChartField (m+1) α Ω V)).flip.analyticAt_bilinear
        (fderiv ℝ D j.1,t j a)).comp₂ (((hD j.1 hj).fderiv).comp hβ) ht
    have hTpar : AnalyticAt ℝ (fun z => parT z a) j :=
      ((ContinuousLinearMap.apply ℝ (ChartField (m+1) α Ω L)).flip.analyticAt_bilinear
        (fderiv ℝ T j.1,t j a)).comp₂ (((hT j.1 hj).fderiv).comp hβ) ht
    have hqC := (cst.analyticAt _).comp hq
    have hDdown := (downD.analyticAt _).comp hDβ
    have hTdown := (downT.analyticAt _).comp hTβ
    have hDax := ((angularFieldDerivL (m := m) V (c a).2).analyticAt _).comp hDβ
    have hTax := ((angularFieldDerivL (m := m) L (c a).2).analyticAt _).comp hTβ
    have hw : AnalyticAt ℝ (fun z => w z a) j :=
      (((app (Nξ a)).analyticAt _).comp hqC).add ((cst.analyticAt _).comp hζ)
    have hApply {P : J → ChartField m α Ω L} {Q : J → ChartField m α Ω V}
        (hP : AnalyticAt ℝ P j) (hQ : AnalyticAt ℝ Q j) :
        AnalyticAt ℝ (fun z => app (P z) (Q z)) j :=
      (app.analyticAt_bilinear (P j,Q j)).comp₂ hP hQ
    have hb := ((((cst.analyticAt _).comp ha).add (hDdown.const_smul (c := (c a).1.1))).add
      ((downD.analyticAt _).comp hDpar)).add (hApply ((downT.analyticAt _).comp hTpar) hqC)
    have hbase := hb.add (hApply hTdown ((cst.analyticAt _).comp hh))
    have hang := (hDax.add (hApply hTax hqC)).add (hApply hTdown hw)
    exact (((chartHolderCompLeftL horizontal).analyticAt _).comp (hbase.add hang)).add analyticAt_const
  · intro j hj x a
    have hd := fderiv_holderChartFamily_eval_of_rep hU D hD
      (fun b p => linkDirection (v b) (A.param i p)) hDrep hj x (t j a)
    have hp := fderiv_holderChartFamily_eval_of_rep hU T hT
      (fun b p => linkPolarNormalTransportAt (v b) (A.param i p)) hTrep hj x (t j a)
    have hdx := angularFieldDerivL_apply_of_rep (m := m) V (c a).2 (D j.1)
      (f := fun p => linkDirection (v j.1) (A.param i p))
      (fun p => (hDrep j.1 hj p).symm) x
    have hpx := angularFieldDerivL_apply_of_rep (m := m) L (c a).2 (T j.1)
      (f := fun p => linkPolarNormalTransportAt (v j.1) (A.param i p))
      (fun p => (hTrep j.1 hj p).symm) x
    have hsplit (z : V) :
        horizontal z + (splitCoords d n).symm (0,(c a).1.2) =
          (splitCoords d n).symm (z,(c a).1.2) := by
      change (splitCoords d n).symm (z,0) + (splitCoords d n).symm (0,(c a).1.2) = _
      rw [← map_add]
      exact congrArg (splitCoords d n).symm (Prod.ext (add_zero z) (zero_add _))
    simp only [F, CkHolderSpaceOn.coe_add, Pi.add_apply, chartHolderCompLeftL_apply,
      cst, constantFieldL_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply, downD, downT,
      CkHolderSpaceOn.inclusionSuccL_apply, app, holderChartApplyL_apply, parD, parT, hd, hp,
      hDrep j.1 hj x, hTrep j.1 hj x, hdx, hpx, w, Nξ, ContinuousLinearMap.apply_apply, hN, q, hsplit]
    simp only [simonSliceEuclideanJetFrame, simonSliceBaseTangent, simonSliceAngularTangent,
      add_apply, ContinuousLinearMap.flip_apply, Prod.mk_add_mk, add_zero, c, t]

end

end Schauder.Analyticity
