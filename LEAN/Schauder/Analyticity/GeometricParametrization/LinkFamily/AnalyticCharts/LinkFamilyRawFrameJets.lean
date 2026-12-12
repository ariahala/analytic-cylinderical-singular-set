import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyRawNormalFrame

/-! Analytic jets of the augmented unnormalized normal graph frame. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set
open scoped BoundedContinuousFunction ContDiff Topology InnerProductSpace

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private abbrev ChartFrame (l d : ℕ) := WithLp 2 (ℝ × Vec l) →L[ℝ] Vec d

/-- The two frames from which polar transport is computed over one chart:
the fixed chart and the chart after adding the normal height. -/
def linkNormalRawFramePair (A : LinkAtlas l Γ) (v : NormalSection Γ) (i : Fin A.count)
    (p : Vec l) : ChartFrame l d × ChartFrame l d :=
  let f := fun q => (A.param i q).val
  let Y := fun q => (A.param i q).val + (v (A.param i q)).val
  (sphericalChartRadialDifferential l d (f p, fderiv ℝ f p),
    sphericalChartRadialDifferential l d (Y p, fderiv ℝ Y p))

private theorem iteratedFDeriv_rawFrame_apply_smooth {u : Vec l → Vec d} {p : Vec l}
    (m : ℕ) (v : Fin m → Vec l) (hu : ContDiffAt ℝ (m + 1 : ℕ) u p) :
    iteratedFDeriv ℝ m (fun q => sphericalChartRadialDifferential l d (u q, fderiv ℝ u q)) p v =
      sphericalChartRadialDifferential l d (iteratedFDeriv ℝ m u p v,
        continuousMultilinearCurryRightEquiv' ℝ m (Vec l) (Vec d)
          (iteratedFDeriv ℝ (m + 1) u p) v) := by
  have hu0 : ContDiffAt ℝ m u p := hu.of_le (by exact_mod_cast Nat.le_succ m)
  have hu1 : ContDiffAt ℝ m (fderiv ℝ u) p := hu.fderiv_right (m := m) (by simp)
  have hCurry : iteratedFDeriv ℝ m (fderiv ℝ u) p = continuousMultilinearCurryRightEquiv' ℝ m
      (Vec l) (Vec d) (iteratedFDeriv ℝ (m + 1) u p) := by
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, LinearIsometryEquiv.apply_symm_apply]
  change iteratedFDeriv ℝ m ((sphericalChartRadialDifferential l d) ∘ fun q => (u q, fderiv ℝ u q)) p v = _
  rw [(sphericalChartRadialDifferential l d).iteratedFDeriv_comp_left (hu0.prodMk hu1) le_rfl,
    iteratedFDeriv_prodMk hu0 hu1 le_rfl, hCurry]
  rfl

/-- The raw frame pair is spatially smooth in the chart of any smooth height. -/
theorem contDiffOn_linkNormalRawFramePair (A : LinkAtlas l Γ) (v : SmoothNormalSection A)
    (i : Fin A.count) : ContDiffOn ℝ ∞ (linkNormalRawFramePair A v.val i) (A.param i).source := by
  refine contDiffOn_infty.mpr fun m p hp => ?_
  let f := fun q => (A.param i q).val
  let Y := fun q => (A.param i q).val + (v.val (A.param i q)).val
  have hnear := (A.param i).open_source.mem_nhds hp
  have hf : ContDiffAt ℝ (m + 1 : ℕ) f p := (A.smooth_param i (m + 1)).contDiffAt hnear
  have hY : ContDiffAt ℝ (m + 1 : ℕ) Y p := hf.add ((v.property i (m + 1)).contDiffAt hnear)
  have haux {u : Vec l → Vec d} (hu : ContDiffAt ℝ (m + 1 : ℕ) u p) :
      ContDiffAt ℝ m (fun q => sphericalChartRadialDifferential l d (u q, fderiv ℝ u q)) p :=
    (sphericalChartRadialDifferential l d).contDiff.contDiffAt.comp p
      ((hu.of_le (by exact_mod_cast Nat.le_succ m)).prodMk (hu.fderiv_right (m := m) (by simp)))
  exact ((haux hf).prodMk (haux hY)).contDiffWithinAt

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The orderwise jet fields of a smooth normal-height family on one chart,
analytic throughout the parameter domain. -/
def analyticNormalSectionJetsOnChart (A : LinkAtlas l Γ) (domain : Set Z)
    (height : domain → SmoothNormalSection A) (i : Fin A.count) (K : Set (Vec l)) : Prop :=
  ∀ j : ℕ, ∃ F : Z → BoundedContinuousFunction K
      (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) (Vec d)),
    AnalyticOnNhd ℝ F domain ∧ ∀ (b : domain) (p : K),
      F b.val p = iteratedFDeriv ℝ j (fun q => ((height b).val (A.param i q)).val) p.val

/-- The orderwise compact-chart jet fields of a family of smooth normal sections
are analytic on the same parameter domain. -/
def analyticNormalSectionJets (A : LinkAtlas l Γ) (domain : Set Z)
    (height : domain → SmoothNormalSection A) : Prop :=
  ∀ (i : Fin A.count) (c : Vec l) (r : ℝ), 0 < r → closedBall c r ⊆ (A.param i).source →
    analyticNormalSectionJetsOnChart A domain height i (closedBall c r)

set_option maxHeartbeats 650000 in
/-- Analytic compact-chart height jets give all directional jets of the pair
of actual augmented frames, on the whole parameter domain. -/
theorem exists_analytic_rawFrameJets_apply_on_chart
    (domain : Set Z) (height : domain → SmoothNormalSection A) (i : Fin A.count)
    {K : Set (Vec l)} (hK : IsCompact K) (hsrc : K ⊆ (A.param i).source)
    (hjets : analyticNormalSectionJetsOnChart A domain height i K) (m : ℕ) (u : Fin m → Vec l) :
    ∃ B : Z → (K →ᵇ (ChartFrame l d × ChartFrame l d)),
      AnalyticOnNhd ℝ B domain ∧ ∀ (b : domain) (p : K),
        B b.val p = iteratedFDeriv ℝ m (linkNormalRawFramePair A (height b).val i) p.val u := by
  let X := K
  let _ : CompactSpace X := isCompact_iff_compactSpace.mp hK
  let P := ChartFrame l d × ChartFrame l d
  let f := fun q => (A.param i q).val
  let J := sphericalChartRadialDifferential l d
  let D0 := fun q => (J (f q, fderiv ℝ f q), J (f q, fderiv ℝ f q))
  have hD0 : ContDiffOn ℝ ∞ D0 (A.param i).source := by
    refine contDiffOn_infty.mpr fun n p hp => ?_
    have hf : ContDiffAt ℝ (n + 1 : ℕ) f p := (A.smooth_param i (n + 1)).contDiffAt
      ((A.param i).open_source.mem_nhds hp)
    have hB : ContDiffAt ℝ n (fun q => J (f q, fderiv ℝ f q)) p :=
      J.contDiff.contDiffAt.comp p ((hf.of_le (by exact_mod_cast Nat.le_succ n)).prodMk
        (hf.fderiv_right (m := n) (by simp)))
    exact (hB.prodMk hB).contDiffWithinAt
  let B0 : X →ᵇ P := mkOfCompact ⟨fun p => iteratedFDeriv ℝ m D0 p u,
    continuousOn_iff_continuous_domRestrict.mp fun q hq =>
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => Vec l) P u).continuous.continuousAt.comp
        (((hD0 q (hsrc hq)).contDiffAt ((A.param i).open_source.mem_nhds (hsrc hq))).continuousAt_iteratedFDeriv
          (k := m) (by simp))).continuousWithinAt⟩
  obtain ⟨G0, hG0, h0⟩ := hjets m
  obtain ⟨G1, hG1, h1⟩ := hjets (m + 1)
  let Z0 := ContinuousMultilinearMap ℝ (fun _ : Fin m => Vec l) (Vec d)
  let Z1 := ContinuousMultilinearMap ℝ (fun _ : Fin (m + 1) => Vec l) (Vec d)
  let pos : Z0 →L[ℝ] Vec d := ContinuousMultilinearMap.apply ℝ _ _ u
  let der : Z1 →L[ℝ] (Vec l →L[ℝ] Vec d) := (ContinuousMultilinearMap.apply ℝ _ _ u).comp
    (continuousMultilinearCurryRightEquiv' ℝ m (Vec l) (Vec d)).toContinuousLinearEquiv.toContinuousLinearMap
  let L0 : (X →ᵇ Z0) →L[ℝ] X →ᵇ P := ((inr ℝ (ChartFrame l d) (ChartFrame l d)).comp
    (J.comp ((inl ℝ (Vec d) (Vec l →L[ℝ] Vec d)).comp pos))).compLeftContinuousBounded X
  let L1 : (X →ᵇ Z1) →L[ℝ] X →ᵇ P := ((inr ℝ (ChartFrame l d) (ChartFrame l d)).comp
    (J.comp ((inr ℝ (Vec d) (Vec l →L[ℝ] Vec d)).comp der))).compLeftContinuousBounded X
  let B (b : Z) := B0 + L0 (G0 b) + L1 (G1 b)
  refine ⟨B, ?_, ?_⟩
  · intro b hb
    have hL0 : AnalyticAt ℝ (fun g => L0 g) (G0 b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ Z0) (F := X →ᵇ P) L0 (G0 b)
    have hL1 : AnalyticAt ℝ (fun g => L1 g) (G1 b) :=
      ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ Z1) (F := X →ᵇ P) L1 (G1 b)
    exact (analyticAt_const.add (hL0.comp (hG0 b hb))).add (hL1.comp (hG1 b hb))
  · intro b p
    let v := fun q => ((height b).val (A.param i q)).val
    let D1 (q : Vec l) : P := (0, J (v q, fderiv ℝ v q))
    have hnear := (A.param i).open_source.mem_nhds (hsrc p.property)
    have hv : ContDiffAt ℝ (m + 1 : ℕ) v p := ((height b).property i (m + 1)).contDiffAt hnear
    have hD1 : ContDiffAt ℝ m D1 p := contDiffAt_const.prodMk
      (J.contDiff.contDiffAt.comp p.val ((hv.of_le (by exact_mod_cast Nat.le_succ m)).prodMk
        (hv.fderiv_right (m := m) (by simp))))
    have hEq : linkNormalRawFramePair A (height b).val i =ᶠ[𝓝 p.val] fun q => D0 q + D1 q := by
      filter_upwards [hnear] with q hq
      have hd : fderiv ℝ (fun y => f y + v y) q = fderiv ℝ f q + fderiv ℝ v q :=
        ((((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hq)).differentiableAt
          (by decide)).hasFDerivAt.add
          ((((height b).property i 1).contDiffAt ((A.param i).open_source.mem_nhds hq)).differentiableAt
            (by decide)).hasFDerivAt).fderiv
      change (J (f q, fderiv ℝ f q), J (f q + v q, fderiv ℝ (fun y => f y + v y) q)) =
        (J (f q, fderiv ℝ f q), J (f q, fderiv ℝ f q)) + (0, J (v q, fderiv ℝ v q))
      rw [hd]
      exact Prod.ext (by simp) (map_add J (f q, fderiv ℝ f q) (v q, fderiv ℝ v q))
    rw [(hEq.iteratedFDeriv ℝ m).eq_of_nhds]
    change B b.val p = iteratedFDeriv ℝ m (D0 + D1) p.val u
    rw [iteratedFDeriv_add_apply ((hD0 p (hsrc p.property)).contDiffAt hnear |>.of_le (by simp)) hD1]
    have hframe (g : Vec l → Vec d) (hg : ContDiffAt ℝ m (fun q => J (g q, fderiv ℝ g q)) p) :
        iteratedFDeriv ℝ m (fun q => ((0 : ChartFrame l d), J (g q, fderiv ℝ g q))) p =
          (iteratedFDeriv ℝ m (fun _ : Vec l => (0 : ChartFrame l d)) p).prod
            (iteratedFDeriv ℝ m (fun q => J (g q, fderiv ℝ g q)) p) :=
      iteratedFDeriv_prodMk contDiffAt_const hg le_rfl
    have hvframe : ContDiffAt ℝ m (fun q => J (v q, fderiv ℝ v q)) p :=
      J.contDiff.contDiffAt.comp p.val ((hv.of_le (by exact_mod_cast Nat.le_succ m)).prodMk
        (hv.fderiv_right (m := m) (by simp)))
    rw [hframe v hvframe]
    simp only [add_apply, ContinuousMultilinearMap.prod_apply, iteratedFDeriv_fun_zero,
      Pi.zero_apply, zero_apply]
    have hDeriv : iteratedFDeriv ℝ m (fun q => J (v q, fderiv ℝ v q)) p.val u =
        J (iteratedFDeriv ℝ m v p.val u, continuousMultilinearCurryRightEquiv' ℝ m (Vec l) (Vec d)
          (iteratedFDeriv ℝ (m + 1) v p.val) u) := iteratedFDeriv_rawFrame_apply_smooth m u hv
    rw [hDeriv]
    have hEval0 : L0 (G0 b.val) p = (0, J (iteratedFDeriv ℝ m v p.val u, 0)) := by
      change (0, J (pos ((G0 b.val) p), 0)) = _
      rw [h0 b p]; rfl
    have hEval1 : L1 (G1 b.val) p = (0, J (0, continuousMultilinearCurryRightEquiv' ℝ m (Vec l) (Vec d)
        (iteratedFDeriv ℝ (m + 1) v p.val) u)) := by
      change (0, J (0, der ((G1 b.val) p))) = _
      rw [h1 b p]; rfl
    change (B0 + L0 (G0 b.val) + L1 (G1 b.val)) p = B0 p + _
    simp only [add_apply, hEval0, hEval1, add_assoc]
    congr 1
    let a := iteratedFDeriv ℝ m v p.val u
    let D := continuousMultilinearCurryRightEquiv' ℝ m (Vec l) (Vec d)
      (iteratedFDeriv ℝ (m + 1) v p.val) u
    apply Prod.ext
    · change (0 : ChartFrame l d) + 0 = 0
      exact zero_add 0
    · change J (a, 0) + J (0, D) = J (a, D)
      have hPair : (a, (0 : Vec l →L[ℝ] Vec d)) + (0, D) = (a, D) :=
        Prod.ext (add_zero a) (zero_add D)
      exact (map_add J (a, 0) (0, D)).symm.trans (congrArg J hPair)


/-- Raw-frame jets on any compact chart ball from the global height-jet family. -/
theorem exists_analytic_rawFrameJets_apply
    (domain : Set Z) (height : domain → SmoothNormalSection A)
    (hjets : analyticNormalSectionJets A domain height)
    (i : Fin A.count) (c : Vec l) (r : ℝ) (hr : 0 < r)
    (hsrc : closedBall c r ⊆ (A.param i).source) (m : ℕ) (u : Fin m → Vec l) :
    ∃ B : Z → (closedBall c r →ᵇ (ChartFrame l d × ChartFrame l d)),
      AnalyticOnNhd ℝ B domain ∧ ∀ (b : domain) (p : closedBall c r),
        B b.val p = iteratedFDeriv ℝ m (linkNormalRawFramePair A (height b).val i) p.val u :=
  exists_analytic_rawFrameJets_apply_on_chart domain height i (isCompact_closedBall c r) hsrc
    (hjets i c r hr hsrc) m u

end
end Schauder.Analyticity
