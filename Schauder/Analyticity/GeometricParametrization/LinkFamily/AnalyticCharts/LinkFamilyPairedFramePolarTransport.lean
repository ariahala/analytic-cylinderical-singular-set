import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyBoundedNormalProjection

/-! Simultaneous analytic variation of the two frames defining polar transport. -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set
open scoped BoundedContinuousFunction Topology

noncomputable section

variable {X V H : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private abbrev Frame := V →L[ℝ] H

/-- Pointwise ambient polar transport defined by an ordered pair of frames. -/
def framePolarTransport (w : Frame (V := V) (H := H) × Frame (V := V) (H := H)) : H →L[ℝ] H :=
  projectionPolarTransport w.1.rangeᗮ.starProjection w.2.rangeᗮ.starProjection

private abbrev PairedField := X →ᵇ (Frame (V := V) (H := H) × Frame (V := V) (H := H))

private def leftFrameField : (PairedField (X := X) (V := V) (H := H)) →L[ℝ] X →ᵇ (V →L[ℝ] H) :=
  (ContinuousLinearMap.fst ℝ (V →L[ℝ] H) (V →L[ℝ] H)).compLeftContinuousBounded X

private def rightFrameField : (PairedField (X := X) (V := V) (H := H)) →L[ℝ] X →ᵇ (V →L[ℝ] H) :=
  (ContinuousLinearMap.snd ℝ (V →L[ℝ] H) (V →L[ℝ] H)).compLeftContinuousBounded X

private def leftNormalProjection (B : PairedField (X := X) (V := V) (H := H)) : X →ᵇ (H →L[ℝ] H) :=
  boundedNormalFrameProjection (leftFrameField B)

private def rightNormalProjection (B : PairedField (X := X) (V := V) (H := H)) : X →ᵇ (H →L[ℝ] H) :=
  boundedNormalFrameProjection (rightFrameField B)

/-- Compact pointwise polar transport as a function of both bounded fields. -/
def boundedFramePolarTransport (B : PairedField (X := X) (V := V) (H := H)) : X →ᵇ (H →L[ℝ] H) :=
  projectionPolarTransport (leftNormalProjection B) (rightNormalProjection B)

private theorem leftNormalProjection_apply (B : PairedField (X := X) (V := V) (H := H))
    (hB : IsUnit (boundedNormalFrameGram (leftFrameField B))) (x : X) :
    leftNormalProjection B x = (B x).1.rangeᗮ.starProjection :=
  boundedNormalFrameProjection_apply (leftFrameField B) hB x

private theorem rightNormalProjection_apply (B : PairedField (X := X) (V := V) (H := H))
    (hB : IsUnit (boundedNormalFrameGram (rightFrameField B))) (x : X) :
    rightNormalProjection B x = (B x).2.rangeᗮ.starProjection :=
  boundedNormalFrameProjection_apply (rightFrameField B) hB x

private theorem norm_sub_normalProjections_lt_one (B : PairedField (X := X) (V := V) (H := H))
    (hL : IsUnit (boundedNormalFrameGram (leftFrameField B)))
    (hR : IsUnit (boundedNormalFrameGram (rightFrameField B)))
    (hGap : ∀ x, ‖(B x).1.rangeᗮ.starProjection - (B x).2.rangeᗮ.starProjection‖ < 1) :
    ‖leftNormalProjection B - rightNormalProjection B‖ < 1 := by
  have hDist : dist (leftNormalProjection B) (rightNormalProjection B) < 1 :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact zero_lt_one).mpr fun x => by
      rw [leftNormalProjection_apply B hL x, rightNormalProjection_apply B hR x, dist_eq_norm]
      exact hGap x
  exact (dist_eq_norm (leftNormalProjection B) (rightNormalProjection B)) ▸ hDist

private theorem boundedFramePolarTransport_apply_of_gap
    (B : PairedField (X := X) (V := V) (H := H))
    (hL : IsUnit (boundedNormalFrameGram (leftFrameField B)))
    (hR : IsUnit (boundedNormalFrameGram (rightFrameField B)))
    (hGap : ‖leftNormalProjection B - rightNormalProjection B‖ < 1) (x : X) :
    boundedFramePolarTransport B x = framePolarTransport (B x) := by
  rw [boundedFramePolarTransport, projectionPolarTransport_boundedContinuousFunction_apply _ _ hGap,
    leftNormalProjection_apply B hL x, rightNormalProjection_apply B hR x]; rfl

omit [FiniteDimensional ℝ V] in
set_option maxHeartbeats 850000 in
private theorem analyticAt_boundedFramePolarTransport_of_unit
    (B : PairedField (X := X) (V := V) (H := H))
    (hL : IsUnit (boundedNormalFrameGram (leftFrameField B)))
    (hR : IsUnit (boundedNormalFrameGram (rightFrameField B)))
    (hGap : ‖leftNormalProjection B - rightNormalProjection B‖ < 1) :
    AnalyticAt ℝ (boundedFramePolarTransport (X := X) (V := V) (H := H)) B := by
  let M := PairedField (X := X) (V := V) (H := H)
  let F : M →L[ℝ] (X →ᵇ (V →L[ℝ] H)) := leftFrameField
  let G : M →L[ℝ] (X →ᵇ (V →L[ℝ] H)) := rightFrameField
  let P := fun Y : M => boundedNormalFrameProjection (F Y)
  let Q := fun Y : M => boundedNormalFrameProjection (G Y)
  have hF : AnalyticAt ℝ (fun Y : M => F Y) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := M) (F := X →ᵇ (V →L[ℝ] H)) F B
  have hG : AnalyticAt ℝ (fun Y : M => G Y) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := M) (F := X →ᵇ (V →L[ℝ] H)) G B
  have hFL : IsUnit (boundedNormalFrameGram (F B)) := hL
  have hGR : IsUnit (boundedNormalFrameGram (G B)) := hR
  have hP : AnalyticAt ℝ P B := (analyticAt_boundedNormalFrameProjection (F B) hFL).comp hF
  have hQ : AnalyticAt ℝ Q B := (analyticAt_boundedNormalFrameProjection (G B) hGR).comp hG
  have hPair : AnalyticAt ℝ (fun Y => (P Y, Q Y)) B := hP.prod hQ
  have hOut : AnalyticAt ℝ (fun z : (X →ᵇ (H →L[ℝ] H)) × (X →ᵇ (H →L[ℝ] H)) =>
      projectionPolarTransport z.1 z.2) (P B, Q B) :=
    analyticAt_projectionPolarTransport_pair (z := (P B, Q B)) hGap
  exact AnalyticAt.comp (f := fun Y : M => (P Y, Q Y)) hOut hPair

set_option maxHeartbeats 1600000 in
private theorem eventually_boundedFramePolarTransport_eq_of_unit
    (B : PairedField (X := X) (V := V) (H := H))
    (hL : IsUnit (boundedNormalFrameGram (leftFrameField B)))
    (hR : IsUnit (boundedNormalFrameGram (rightFrameField B)))
    (hGap : ‖leftNormalProjection B - rightNormalProjection B‖ < 1) :
    ∀ᶠ Y in 𝓝 B, ∀ x, boundedFramePolarTransport Y x = framePolarTransport (Y x) := by
  let M := PairedField (X := X) (V := V) (H := H)
  let F : M →L[ℝ] (X →ᵇ (V →L[ℝ] H)) := leftFrameField
  let G : M →L[ℝ] (X →ᵇ (V →L[ℝ] H)) := rightFrameField
  let P := fun Y : M => boundedNormalFrameProjection (F Y)
  let Q := fun Y : M => boundedNormalFrameProjection (G Y)
  have hF : AnalyticAt ℝ (fun Y : M => F Y) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := M) (F := X →ᵇ (V →L[ℝ] H)) F B
  have hG : AnalyticAt ℝ (fun Y : M => G Y) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := M) (F := X →ᵇ (V →L[ℝ] H)) G B
  have hFL : IsUnit (boundedNormalFrameGram (F B)) := hL
  have hGR : IsUnit (boundedNormalFrameGram (G B)) := hR
  have hP : AnalyticAt ℝ P B := (analyticAt_boundedNormalFrameProjection (F B) hFL).comp hF
  have hQ : AnalyticAt ℝ Q B := (analyticAt_boundedNormalFrameProjection (G B) hGR).comp hG
  have hPQ : ContinuousAt (fun Y : M => P Y - Q Y) B := (hP.sub hQ).continuousAt
  have hNorm : Continuous (fun g : X →ᵇ (H →L[ℝ] H) => ‖g‖) := by
    change Continuous (fun g : X →ᵇ (H →L[ℝ] H) => dist g 0)
    exact continuous_id.dist continuous_const
  have hDiff : ContinuousAt (fun Y : M => ‖P Y - Q Y‖) B := hNorm.continuousAt.comp hPQ
  have hNear : ∀ᶠ Y in 𝓝 B, ‖P Y - Q Y‖ < 1 :=
    hDiff.tendsto.eventually (gt_mem_nhds hGap)
  have hLNear : ∀ᶠ Y : M in 𝓝 B, IsUnit (boundedNormalFrameGram (F Y)) :=
    ((analyticAt_boundedNormalFrameGram (F B)).comp hF).continuousAt.tendsto.eventually
      ((Units.isOpen (R := X →ᵇ (V →L[ℝ] V))).mem_nhds
        (show boundedNormalFrameGram (F B) ∈ {x | IsUnit x} from hFL))
  have hRNear : ∀ᶠ Y : M in 𝓝 B, IsUnit (boundedNormalFrameGram (G Y)) :=
    ((analyticAt_boundedNormalFrameGram (G B)).comp hG).continuousAt.tendsto.eventually
      ((Units.isOpen (R := X →ᵇ (V →L[ℝ] V))).mem_nhds
        (show boundedNormalFrameGram (G B) ∈ {x | IsUnit x} from hGR))
  filter_upwards [hLNear, hRNear, hNear] with Y hYl hYr hYgap x
  exact boundedFramePolarTransport_apply_of_gap Y hYl hYr hYgap x

/-- The polar Banach-algebra formula for a pair of regular frame fields is
analytic, with a local pointwise evaluation identity. -/
theorem analyticAt_boundedFramePolarTransport
    (B : X →ᵇ ((V →L[ℝ] H) × (V →L[ℝ] H)))
    (hLeft : ∀ x, Function.Injective (B x).1) (hRight : ∀ x, Function.Injective (B x).2)
    (hGap : ∀ x, ‖(B x).1.rangeᗮ.starProjection - (B x).2.rangeᗮ.starProjection‖ < 1) :
    AnalyticAt ℝ (boundedFramePolarTransport (X := X) (V := V) (H := H)) B ∧
      ∀ᶠ Y in 𝓝 B, ∀ x, boundedFramePolarTransport Y x = framePolarTransport (Y x) := by
  have hL := isUnit_boundedNormalFrameGram_of_injective (leftFrameField B) hLeft
  have hR := isUnit_boundedNormalFrameGram_of_injective (rightFrameField B) hRight
  have hSmall := norm_sub_normalProjections_lt_one B hL hR hGap
  exact ⟨analyticAt_boundedFramePolarTransport_of_unit B hL hR hSmall,
    eventually_boundedFramePolarTransport_eq_of_unit B hL hR hSmall⟩

omit [CompleteSpace V] in
/-- The pointwise polar transport is analytic where both frames are
regular and the gap of their normal projections is less than one. -/
theorem analyticAt_framePolarTransport
    (w : (V →L[ℝ] H) × (V →L[ℝ] H))
    (hLeft : Function.Injective w.1) (hRight : Function.Injective w.2)
    (hGap : ‖w.1.rangeᗮ.starProjection - w.2.rangeᗮ.starProjection‖ < 1) :
    AnalyticAt ℝ (framePolarTransport (V := V) (H := H)) w := by
  have hp := (analyticAt_starProjection_orthogonal_range hLeft).comp
    (analyticAt_fst : AnalyticAt ℝ (fun w : (V →L[ℝ] H) × (V →L[ℝ] H) => w.1) w)
  have hq := (analyticAt_starProjection_orthogonal_range hRight).comp
    (analyticAt_snd : AnalyticAt ℝ (fun w : (V →L[ℝ] H) × (V →L[ℝ] H) => w.2) w)
  exact AnalyticAt.comp (f := fun v : (V →L[ℝ] H) × (V →L[ℝ] H) =>
    (v.1.rangeᗮ.starProjection, v.2.rangeᗮ.starProjection))
    (analyticAt_projectionPolarTransport_pair (z := (w.1.rangeᗮ.starProjection, w.2.rangeᗮ.starProjection)) hGap)
    (hp.prod hq)

end
end Schauder.Analyticity
