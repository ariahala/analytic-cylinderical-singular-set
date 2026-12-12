import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyPolarTransportFields
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalProjection

/-! # Analytic orthogonal projection and polar transport on compact chart fields -/

namespace Schauder.Analyticity

open BoundedContinuousFunction ContinuousLinearMap Filter Metric Set TauCeti
open scoped BoundedContinuousFunction Topology

noncomputable section

variable {X E F G : Type*} [TopologicalSpace X] [CompactSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private def boundedBilinearApply (B : E →L[ℝ] F →L[ℝ] G) (f : X →ᵇ E) (g : X →ᵇ F) : X →ᵇ G :=
  mkOfCompact ⟨fun x => B (f x) (g x), (B.continuous.comp f.continuous).clm_apply g.continuous⟩

private theorem boundedBilinearApply_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : X →ᵇ E) (g : X →ᵇ F) (x : X) :
    boundedBilinearApply B f g x = B (f x) (g x) := rfl

private def boundedBilinear (B : E →L[ℝ] F →L[ℝ] G) :
    (X →ᵇ E) →L[ℝ] (X →ᵇ F) →L[ℝ] (X →ᵇ G) :=
  (LinearMap.mk₂ ℝ (boundedBilinearApply B)
    (fun f₁ f₂ g => BoundedContinuousFunction.ext fun x => by
      simp only [boundedBilinearApply_apply, add_apply, map_add])
    (fun c f g => BoundedContinuousFunction.ext fun x => by
      simp only [boundedBilinearApply_apply, smul_apply, map_smul])
    (fun f g₁ g₂ => BoundedContinuousFunction.ext fun x => by
      simp only [boundedBilinearApply_apply, add_apply, map_add])
    (fun c f g => BoundedContinuousFunction.ext fun x => by
      simp only [boundedBilinearApply_apply, smul_apply, map_smul])).mkContinuous₂ ‖B‖
      (fun f g => (norm_le (by positivity)).mpr fun x => (B.le_opNorm₂ _ _).trans (by
        gcongr
        · exact norm_coe_le_norm f x
        · exact norm_coe_le_norm g x))

private theorem boundedBilinear_apply (B : E →L[ℝ] F →L[ℝ] G)
    (f : X →ᵇ E) (g : X →ᵇ F) (x : X) :
    boundedBilinear B f g x = B (f x) (g x) := rfl

private theorem boundedFunction_isUnit_of_pointwise_isUnit {R : Type*}
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] (f : X →ᵇ R)
    (hf : ∀ x, IsUnit (f x)) : IsUnit f := by
  let g : X →ᵇ R := mkOfCompact ⟨fun x => Ring.inverse (f x), by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    obtain ⟨u, hu⟩ := hf x
    have hu' : AnalyticAt ℝ (Ring.inverse : R → R) (f x) := hu ▸ analyticAt_inverse (𝕜 := ℝ) u
    exact hu'.continuousAt.comp f.continuous.continuousAt⟩
  refine ⟨⟨f, g, ?_, ?_⟩, rfl⟩
  · ext x
    exact Ring.mul_inverse_cancel _ (hf x)
  · ext x
    exact Ring.inverse_mul_cancel _ (hf x)

section Orthogonal

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private def boundedAdjoint :
    (X →ᵇ (V →L[ℝ] H)) →L[ℝ] X →ᵇ (H →L[ℝ] V) :=
  adjointRealCLM.compLeftContinuousBounded X

/-- The Gram operator field of a field of embeddings into the ambient space. -/
def boundedNormalFrameGram (B : X →ᵇ (V →L[ℝ] H)) : X →ᵇ (V →L[ℝ] V) :=
  boundedBilinear (compL ℝ V H V) (boundedAdjoint B) B

omit [FiniteDimensional ℝ V] in
theorem boundedNormalFrameGram_apply (B : X →ᵇ (V →L[ℝ] H)) (x : X) :
    boundedNormalFrameGram B x = (B x).adjoint ∘L B x :=
  boundedBilinear_apply _ _ _ _

/-- The field of orthogonal projections onto the complements of the ranges.
Over the open set where the Gram field is invertible, this is the usual
orthogonal projection in each ambient fiber. -/
def boundedNormalFrameProjection (B : X →ᵇ (V →L[ℝ] H)) : X →ᵇ (H →L[ℝ] H) :=
  1 - boundedBilinear (compL ℝ H V H) B
    (boundedBilinear (compL ℝ H V V) (Ring.inverse (boundedNormalFrameGram B)) (boundedAdjoint B))

theorem boundedNormalFrameProjection_apply (B : X →ᵇ (V →L[ℝ] H))
    (hB : IsUnit (boundedNormalFrameGram B)) (x : X) :
    boundedNormalFrameProjection B x = (B x).rangeᗮ.starProjection := by
  let e := boundedContinuousFunctionEvalAlgHom (R := V →L[ℝ] V) x
  have he := hB.map_ringInverse e.toRingHom
  change (Ring.inverse (boundedNormalFrameGram B)) x =
    Ring.inverse (boundedNormalFrameGram B x) at he
  rw [boundedNormalFrameProjection, sub_apply, one_apply, boundedBilinear_apply,
    boundedBilinear_apply, he, boundedNormalFrameGram_apply,
    Submodule.starProjection_orthogonal', starProjection_range_eq]
  · rfl
  · have h := hB.map e
    change IsUnit (boundedNormalFrameGram B x) at h
    rwa [boundedNormalFrameGram_apply] at h

omit [FiniteDimensional ℝ V] in
theorem analyticAt_boundedNormalFrameGram (B : X →ᵇ (V →L[ℝ] H)) :
    AnalyticAt ℝ (boundedNormalFrameGram (X := X) (V := V) (H := H)) B := by
  let J := boundedAdjoint (X := X) (V := V) (H := H)
  let C := boundedBilinear (X := X) (compL ℝ V H V)
  change AnalyticAt ℝ (fun W => C (J W) W) B
  have hJ : AnalyticAt ℝ (fun W => J W) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ (V →L[ℝ] H))
      (F := X →ᵇ (H →L[ℝ] V)) J B
  exact (C.analyticAt_bilinear (J B, B)).comp₂ hJ (analyticAt_id : AnalyticAt ℝ id B)

omit [FiniteDimensional ℝ V] in
/-- The normal projection field depends analytically on the compact field of frames. -/
theorem analyticAt_boundedNormalFrameProjection (B : X →ᵇ (V →L[ℝ] H))
    (hB : IsUnit (boundedNormalFrameGram B)) :
    AnalyticAt ℝ (boundedNormalFrameProjection (X := X) (V := V) (H := H)) B := by
  obtain ⟨u, hu⟩ := hB
  have hi : AnalyticAt ℝ (Ring.inverse : (X →ᵇ (V →L[ℝ] V)) → X →ᵇ (V →L[ℝ] V))
      (boundedNormalFrameGram B) := by
    rw [← hu]
    exact analyticAt_inverse (𝕜 := ℝ) (A := X →ᵇ (V →L[ℝ] V)) u
  have hInv := hi.comp (analyticAt_boundedNormalFrameGram B)
  let J := boundedAdjoint (X := X) (V := V) (H := H)
  have hJ : AnalyticAt ℝ (fun W => J W) B :=
    ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := X →ᵇ (V →L[ℝ] H))
      (F := X →ᵇ (H →L[ℝ] V)) J B
  let C := boundedBilinear (X := X) (compL ℝ H V V)
  have hc := (C.analyticAt_bilinear (Ring.inverse (boundedNormalFrameGram B), J B)).comp₂ hInv hJ
  let D := boundedBilinear (X := X) (compL ℝ H V H)
  exact analyticAt_const.sub ((D.analyticAt_bilinear (B, _)).comp₂ analyticAt_id hc)

/-- Analytic compact fields of actual chart frames give an analytic ambient
polar transport field near any parameter with injective frames at all points. -/
theorem exists_analyticAt_normalFramePolarTransport {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : Z → X →ᵇ (V →L[ℝ] H)) (z : Z)
    (hB : AnalyticAt ℝ B z) (hReg : ∀ x, Function.Injective (B z x)) :
    ∃ U : Z → X →ᵇ (H →L[ℝ] H), AnalyticAt ℝ U z ∧ U z = 1 ∧
      ∀ᶠ w in 𝓝 z, ∀ x, U w x = projectionPolarTransport
        (B z x).rangeᗮ.starProjection (B w x).rangeᗮ.starProjection := by
  let Q (w : Z) := boundedNormalFrameProjection (B w)
  let P := Q z
  have hGunit : IsUnit (boundedNormalFrameGram (B z)) :=
    boundedFunction_isUnit_of_pointwise_isUnit _ fun x => by
      rw [boundedNormalFrameGram_apply]
      exact (isUnit_adjoint_comp_self_iff _).mpr (hReg x)
  have hQ : AnalyticAt ℝ Q z := (analyticAt_boundedNormalFrameProjection (B z) hGunit).comp hB
  let U (w : Z) := projectionPolarTransport P (Q w)
  have hP (x : X) : P x = (B z x).rangeᗮ.starProjection :=
    boundedNormalFrameProjection_apply (B z) hGunit x
  have hId : IsIdempotentElem P := by
    apply BoundedContinuousFunction.ext
    intro x
    change P x * P x = P x
    rw [hP]
    exact (Submodule.isIdempotentElem_starProjection _).eq
  have hU : AnalyticAt ℝ U z := by
    change AnalyticAt ℝ ((projectionPolarTransport P) ∘ Q) z
    exact (analyticAt_projectionPolarTransport (R := X →ᵇ (H →L[ℝ] H)) P).comp hQ
  refine ⟨U, hU, projectionPolarTransport_self P hId, ?_⟩
  have hGnear : ∀ᶠ w in 𝓝 z, IsUnit (boundedNormalFrameGram (B w)) :=
    ((analyticAt_boundedNormalFrameGram (B z)).comp hB).continuousAt.tendsto.eventually
      ((Units.isOpen (R := X →ᵇ (V →L[ℝ] V))).mem_nhds
        (show boundedNormalFrameGram (B z) ∈ {x | IsUnit x} from hGunit))
  have hgap : ∀ᶠ w in 𝓝 z, ‖P - Q w‖ < 1 := by
    have h := hQ.continuousAt.tendsto.eventually (Metric.ball_mem_nhds (Q z) one_pos)
    refine h.mono fun w hw => ?_
    have hdist : dist (Q w) (Q z) < 1 := Metric.mem_ball.mp hw
    exact ((norm_le (dist_nonneg : 0 ≤ dist (Q w) (Q z))).mpr fun x => by
      rw [sub_apply, ← dist_eq_norm, dist_comm]
      exact dist_coe_le_dist x).trans_lt hdist
  filter_upwards [hGnear, hgap] with w hw hg x
  rw [show U w x = projectionPolarTransport P (Q w) x from rfl,
    projectionPolarTransport_boundedContinuousFunction_apply P (Q w) hg, hP,
    boundedNormalFrameProjection_apply (B w) hw]

/-- On a compact core, regularity at every point makes the full Gram field invertible. -/
theorem isUnit_boundedNormalFrameGram_of_injective (B : X →ᵇ (V →L[ℝ] H))
    (hB : ∀ x, Function.Injective (B x)) : IsUnit (boundedNormalFrameGram B) :=
  boundedFunction_isUnit_of_pointwise_isUnit _ fun x => by
    rw [boundedNormalFrameGram_apply]
    exact (isUnit_adjoint_comp_self_iff _).mpr (hB x)

/-- With one reference field fixed, the polar transport is analytic at
every parameter of a domain where the compact moving-frame fields are
regular and the supremum projection gap is less than one. -/
theorem analyticOnNhd_normalFramePolarTransport {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (B : Z → X →ᵇ (V →L[ℝ] H)) {s : Set Z}
    (P : X →ᵇ (H →L[ℝ] H))
    (hB : AnalyticOnNhd ℝ B s) (hReg : ∀ z ∈ s, ∀ x, Function.Injective (B z x))
    (hgap : ∀ z ∈ s, ‖P - boundedNormalFrameProjection (B z)‖ < 1) :
    AnalyticOnNhd ℝ (fun z => projectionPolarTransport P (boundedNormalFrameProjection (B z))) s := by
  intro z hz
  have hGunit : IsUnit (boundedNormalFrameGram (B z)) :=
    boundedFunction_isUnit_of_pointwise_isUnit _ fun x => by
      rw [boundedNormalFrameGram_apply]
      exact (isUnit_adjoint_comp_self_iff _).mpr (hReg z hz x)
  let Q (w : Z) := boundedNormalFrameProjection (B w)
  have hQ : AnalyticAt ℝ Q z := (analyticAt_boundedNormalFrameProjection (B z) hGunit).comp (hB z hz)
  have h : AnalyticAt ℝ (fun w : Z => (P, Q w)) z := AnalyticAt.prod analyticAt_const hQ
  change AnalyticAt ℝ ((fun pq : (X →ᵇ (H →L[ℝ] H)) × (X →ᵇ (H →L[ℝ] H)) =>
    projectionPolarTransport pq.1 pq.2) ∘ fun w : Z => (P, Q w)) z
  exact AnalyticAt.comp (f := fun w : Z => (P, Q w))
    (analyticAt_projectionPolarTransport_pair (z := (P, Q z)) (hgap z hz)) h

end Orthogonal
end
end Schauder.Analyticity
