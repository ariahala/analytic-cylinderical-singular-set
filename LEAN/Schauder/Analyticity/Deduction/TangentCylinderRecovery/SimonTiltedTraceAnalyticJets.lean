import Schauder.Analyticity.Foundations.SharedAnalysis.HolderChartInversion
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyNormalizedChartJet
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonHorizontalStraighteningAnalytic

/-! # Uniform first angular jets of the straightened horizontal trace -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set
open scoped BoundedContinuousFunction InnerProductSpace Topology

noncomputable section

open private boundedBilinear boundedBilinear_apply from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection

variable {l d n : ℕ} {Γ : Set (Vec d)}
variable {X E : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- All tilt matrices in a fixed ball around zero have an analytic horizontal
straightener. The ball is independent of the trace. -/
theorem exists_pos_analyticOnNhd_horizontalStraighteningMap (d n : ℕ) :
    ∃ r : ℝ, 0 < r ∧ AnalyticOnNhd ℝ
      (fun M : Vec n →L[ℝ] Vec d => (horizontalStraighteningMap M).toContinuousLinearMap)
      (ball 0 r) := by
  let _ : CompleteSpace (Vec d →L[ℝ] Vec d) := ContinuousLinearMap.instCompleteSpace
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
    (analyticAt_horizontalStraighteningMap (d := d) (n := n)).eventually_analyticAt
  exact ⟨r, hr, fun M hM => h hM⟩

private def inverseNormField (Y : X →ᵇ Vec d) : X →ᵇ ℝ := by
  classical
  exact if h : ∀ x, Y x ≠ 0 then mkOfCompact
    ⟨fun x => ‖Y x‖⁻¹, Y.continuous.norm.inv₀ (fun x => norm_ne_zero_iff.mpr (h x))⟩ else 0

private theorem inverseNormField_apply (Y : X →ᵇ Vec d) (h : ∀ x, Y x ≠ 0) (x : X) :
    inverseNormField Y x = ‖Y x‖⁻¹ := by
  classical
  simp only [inverseNormField, dite_eq_left h, mkOfCompact_apply, ContinuousMap.coe_mk]

private theorem analyticAt_inverseNormField_comp (Y : E → X →ᵇ Vec d) {z : E}
    (hY : AnalyticAt ℝ Y z) (hne : ∀ᶠ w in 𝓝 z, ∀ x, Y w x ≠ 0) :
    AnalyticAt ℝ (fun w => inverseNormField (Y w)) z := by
  let R := X →ᵇ ℝ
  let I := boundedBilinear (X := X) (innerSL ℝ (E := Vec d))
  let a (w : E) := I (Y w) (Y w)
  let r := inverseNormField (Y z)
  have ha : AnalyticAt ℝ a z := (I.analyticAt_bilinear _).comp₂ hY hY
  have hval (w : E) (x : X) : a w x = ‖Y w x‖ ^ 2 := by
    rw [show a w x = innerSL ℝ (Y w x) (Y w x) from boundedBilinear_apply _ _ _ _,
      innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hr (x : X) : r x = ‖Y z x‖⁻¹ := inverseNormField_apply _ hne.self_of_nhds x
  have hpos : 0 < ‖Y z‖ + 1 := by positivity
  let ev (x : X) := BoundedContinuousFunction.evalCLM ℝ (β := ℝ) x
  obtain ⟨V, _, hV, hVeq⟩ := exists_analyticAt_pointwiseInvSqrt
    (ContinuousLinearMap.mul ℝ R) 1 ev (fun _ _ h => BoundedContinuousFunction.ext h)
    (fun x f => f.norm_coe_le_norm x) (fun _ _ _ => rfl) (fun _ => rfl)
    (a z) r (inv_pos.mpr hpos) (fun x => by
      change (‖Y z‖ + 1)⁻¹ ≤ r x
      rw [hr]
      exact (inv_le_inv₀ hpos (norm_pos_iff.mpr (hne.self_of_nhds x))).mpr
        ((Y z).norm_coe_le_norm x |>.trans (by linarith)))
    (fun x => by
      change a z x * (r x * r x) = 1
      rw [hval, hr]
      field_simp [norm_ne_zero_iff.mpr (hne.self_of_nhds x)])
  apply (hV.comp ha).congr
  filter_upwards [ha.continuousAt.tendsto.eventually hVeq, hne] with w hw hwne
  apply BoundedContinuousFunction.ext
  intro x
  exact (hw x).trans (by rw [show ev x (a w) = ‖Y w x‖ ^ 2 from hval w x,
    Real.sqrt_sq (norm_nonneg _), inverseNormField_apply _ hwne])

private def constFieldL (X V : Type*) [TopologicalSpace X] [NormedAddCommGroup V]
    [NormedSpace ℝ V] : V →L[ℝ] (X →ᵇ V) :=
  LinearMap.mkContinuous {
    toFun := BoundedContinuousFunction.const X
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl } 1 (fun v => by simpa only [one_mul] using! BoundedContinuousFunction.norm_const_le (α := X) v)

/-- Straightening and radial normalization preserve the angular smoothness
of every nonvanishing trace chart. -/
theorem contDiffOn_straightenedHorizontalDirection_chart (L : Vec n →L[ℝ] Vec d)
    (Ξ : Γ → Vec d) (c : Vec l → Γ) {U : Set (Vec l)} {k : ℕ}
    (hΞ : ContDiffOn ℝ k (fun p => Ξ (c p)) U) (hne : ∀ p ∈ U, Ξ (c p) ≠ 0) :
    ContDiffOn ℝ k (fun p => straightenedHorizontalDirection L Ξ (c p)) U := by
  let H := (horizontalStraighteningMap L).toContinuousLinearMap
  let y (p : Vec l) := H (Ξ (c p))
  have hy : ContDiffOn ℝ k y U := H.contDiff.comp_contDiffOn hΞ
  have h0 (p) (hp : p ∈ U) : y p ≠ 0 := by
    change horizontalStraighteningMap L (Ξ (c p)) ≠ 0
    simpa only [map_zero] using (horizontalStraighteningMap_injective L).ne (hne p hp)
  exact ((hy.norm ℝ h0).inv (fun p hp => norm_ne_zero_iff.mpr (h0 p hp))).smul hy

set_option maxHeartbeats 800000 in
/-- On a compact core, analytic raw positions and first chart partials yield
analytic representatives of the position and first chart partials of the
actual straightened, radially normalized direction. -/
theorem exists_analyticOnNhd_straightenedHorizontalDirection_jets
    {K : Set (Vec l)} (hK : IsCompact K) (c : Vec l → Γ)
    (L : E → Vec n →L[ℝ] Vec d) (Ξ : E → Γ → Vec d) {S : Set E} (hS : IsOpen S)
    (hL : AnalyticOnNhd ℝ L S) (hM : ∀ z ∈ S, AnalyticAt ℝ
      (fun M : Vec n →L[ℝ] Vec d => (horizontalStraighteningMap M).toContinuousLinearMap) (L z))
    (Y : E → K →ᵇ Vec d) (T : Fin l → E → K →ᵇ Vec d)
    (hY : AnalyticOnNhd ℝ Y S) (hT : ∀ a, AnalyticOnNhd ℝ (T a) S)
    (hrep : ∀ z ∈ S, ∀ q : K, Y z q = Ξ z (c q) ∧
      ∀ a, T a z q = chartPartial a (fun p => Ξ z (c p)) q)
    (hreg : ∀ z ∈ S, ∀ q : K, Ξ z (c q) ≠ 0 ∧ DifferentiableAt ℝ (fun p => Ξ z (c p)) q) :
    ∃ (W : E → K →ᵇ Vec d) (D : Fin l → E → K →ᵇ Vec d),
      AnalyticOnNhd ℝ W S ∧ (∀ a, AnalyticOnNhd ℝ (D a) S) ∧
      ∀ z ∈ S, ∀ q : K, W z q = straightenedHorizontalDirection (L z) (Ξ z) (c q) ∧
        ∀ a, D a z q = chartPartial a (fun p => straightenedHorizontalDirection (L z) (Ξ z) (c p)) q := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let H (z : E) := (horizontalStraighteningMap (L z)).toContinuousLinearMap
  let B := boundedBilinear (X := K) (ContinuousLinearMap.apply ℝ (Vec d) (E' := Vec d))
  let M (z : E) := constFieldL K (Vec d →L[ℝ] Vec d) (H z)
  let U (z : E) := B (Y z) (M z)
  let G (a : Fin l) (z : E) := B (T a z) (M z)
  let r (z : E) := inverseNormField (U z)
  let I := boundedBilinear (X := K) (innerSL ℝ (E := Vec d))
  let A := boundedBilinear (X := K) (ContinuousLinearMap.lsmul ℝ ℝ (E := Vec d))
  let W (z : E) := A (r z) (U z)
  let D (a : Fin l) (z : E) := A (r z) (G a z) - A (r z ^ 3 * I (U z) (G a z)) (U z)
  have hMa : AnalyticOnNhd ℝ M S := fun z hz =>
    ((constFieldL K (Vec d →L[ℝ] Vec d)).analyticAt _).comp ((hM z hz).comp (hL z hz))
  have hU : AnalyticOnNhd ℝ U S := fun z hz => (B.analyticAt_bilinear _).comp₂ (hY z hz) (hMa z hz)
  have hG (a) : AnalyticOnNhd ℝ (G a) S := fun z hz =>
    (B.analyticAt_bilinear _).comp₂ (hT a z hz) (hMa z hz)
  have hUeq (z) (hz : z ∈ S) (q : K) : U z q = H z (Ξ z (c q)) := by
    change H z (Y z q) = _
    rw [(hrep z hz q).1]
  have hU₀ (z) (hz : z ∈ S) (q : K) : U z q ≠ 0 := by
    rw [hUeq z hz q]
    change horizontalStraighteningMap (L z) (Ξ z (c q)) ≠ 0
    simpa only [map_zero] using (horizontalStraighteningMap_injective (L z)).ne (hreg z hz q).1
  have hr : AnalyticOnNhd ℝ r S := fun z hz =>
    analyticAt_inverseNormField_comp U (hU z hz) (Filter.mem_of_superset (hS.mem_nhds hz) (fun w hw => hU₀ w hw))
  refine ⟨W, D, fun z hz => (A.analyticAt_bilinear _).comp₂ (hr z hz) (hU z hz), ?_, ?_⟩
  · intro a z hz
    have h := ((hr z hz).pow 3).mul ((I.analyticAt_bilinear _).comp₂ (hU z hz) (hG a z hz))
    exact ((A.analyticAt_bilinear _).comp₂ (hr z hz) (hG a z hz)).sub
      ((A.analyticAt_bilinear _).comp₂ h (hU z hz))
  · intro z hz q
    have hrq : r z q = ‖U z q‖⁻¹ := inverseNormField_apply _ (hU₀ z hz) _
    have hval := hUeq z hz q
    refine ⟨?_, fun a => ?_⟩
    · change r z q • U z q = _
      rw [hrq, hval]
      rfl
    · let y (p : Vec l) := H z (Ξ z (c p))
      have hdiff : DifferentiableAt ℝ y q.val :=
        (H z).differentiableAt.comp q.val (hreg z hz q).2
      have hy : y q ≠ 0 := by
        change H z (Ξ z (c q)) ≠ 0
        rw [← hval]
        exact hU₀ z hz q
      have ht : G a z q = chartPartial a y q := by
        change H z (T a z q) = _
        rw [(hrep z hz q).2, chartPartial, chartPartial]
        change _ = fderiv ℝ ((H z) ∘ fun p => Ξ z (c p)) q _
        rw [((H z).hasFDerivAt.comp q.val (hreg z hz q).2.hasFDerivAt).fderiv]
        rfl
      change D a z q = chartPartial a (fun p => ‖y p‖⁻¹ • y p) q
      rw [chartPartial_sphericalNormalization (Y := y) hdiff hy a]
      have hv : U z q = y q := hval
      rw [← ht, ← hv, ← hrq]
      simp [D, A, I, sphericalNormalizationFirstChartJet, boundedBilinear_apply]
      exact congrArg (fun v : ℝ => (r z q ^ 3 * v) • U z q)
        (innerSL_apply_apply ℝ (U z q) (G a z q))

end
end Schauder.Analyticity
