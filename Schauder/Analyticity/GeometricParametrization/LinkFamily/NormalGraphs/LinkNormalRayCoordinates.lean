import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceNormalCoordinates
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionModel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.MetricSpace.Thickening

/-! # Uniqueness of the spherical normal-graph gauge from the embedded image -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- Radial, angular and normal coordinates near the reference link. -/
abbrev LinkNormalRayCoordinates (Γ : Set (Vec d)) :=
  {z : ℝ × Γ × Vec d // z.2.2 ∈ sphericalNormalFiber Γ z.2.1}

def linkNormalRayPoint (z : LinkNormalRayCoordinates Γ) : Vec d :=
  z.val.1 • z.val.2.1.val - z.val.2.2

def linkNormalRayCenter (θ : Γ) : LinkNormalRayCoordinates Γ :=
  ⟨(1, θ, 0), Submodule.zero_mem _⟩

set_option maxHeartbeats 900000 in
/-- The radial, angular, and transported normal coordinates admit a smooth
local inverse around each point of the model cone at positive radius. -/
theorem exists_openPartialHomeomorph_linkNormalRayChart (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source)
    (r₀ : ℝ) (hr₀ : 0 < r₀) :
    let X := ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)
    let f (z : X) :=
      z.1 • (A.param i z.2.1).val - unitAnnulusBaseNormalCoordinates A i p z.2.1 z.2.2.val
    ∃ g : OpenPartialHomeomorph X (Vec d), (g : X → Vec d) = f ∧
      (r₀, p, 0) ∈ g.source ∧ r₀ • (A.param i p).val ∈ g.target ∧
      ContDiffAt ℝ ∞ g.symm (r₀ • (A.param i p).val) := by
  let N := sphericalNormalFiber Γ (A.param i p)
  let X := ℝ × Vec l × N
  let z₀ : X := (r₀, p, 0)
  let T := unitAnnulusBaseNormalCoordinates A i p
  let J := unitAnnulusModelIntersectionL A i p r₀
  let f (z : X) := z.1 • (A.param i z.2.1).val - T z.2.1 z.2.2.val
  obtain ⟨U, hU, hpU, _, hT, _⟩ := exists_unitAnnulusBaseNormalCoordinates A i p hs hp
  have hTp : ContDiffAt ℝ ∞ T p := hT.contDiffAt (hU.mem_nhds hpU)
  have hangle : ContDiffAt ℝ ∞ (fun z : X => z.2.1) z₀ :=
    contDiffAt_fst.comp z₀ contDiffAt_snd
  have ha : ContDiffAt ℝ ∞ (fun z : X => T z.2.1) z₀ :=
    ContDiffAt.comp (g := T) (f := fun z : X => z.2.1) z₀ hTp hangle
  have hn : ContDiffAt ℝ ∞ (fun z : X => z.2.2.val) z₀ :=
    N.subtypeL.contDiff.contDiffAt.comp z₀ (contDiffAt_snd.comp z₀ contDiffAt_snd)
  have hx : ContDiffAt ℝ ∞ (fun z : X => (A.param i z.2.1).val) z₀ :=
    ContDiffAt.comp (g := fun q : Vec l => (A.param i q).val) (f := fun z : X => z.2.1) z₀
      ((contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt ((A.param i).open_source.mem_nhds hp))
      hangle
  have hf : ContDiffAt ℝ ∞ f z₀ := (contDiffAt_fst.smul hx).sub (ha.clm_apply hn)
  have hT0 : T p = 1 := unitAnnulusBaseNormalCoordinates_self _ _ _
  have hOrder : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcorr : HasFDerivAt (𝕜 := ℝ) (fun z : X => (T z.2.1 - 1) z.2.2.val) 0 z₀ := by
    have h := ((ha.differentiableAt hOrder).hasFDerivAt.sub_const 1).clm_apply
      (hn.differentiableAt hOrder).hasFDerivAt
    simpa [z₀, hT0] using h
  have hJ : HasFDerivAt f J z₀ := by
    have h := (hasFDerivAt_unitAnnulusModelIntersection A hp r₀).sub hcorr
    convert h using 1
    · funext z
      simp only [Pi.sub_apply, f, T, sub_apply, one_apply_eq_self]
      abel
    · simp [J]
  have hbij := unitAnnulusModelIntersectionL_bijective A hs hp hr₀
  let e := ContinuousLinearEquiv.ofBijective J (LinearMap.ker_eq_bot.mpr hbij.1)
    (LinearMap.range_eq_top.mpr hbij.2)
  have hD : HasFDerivAt f (e : X →L[ℝ] Vec d) z₀ := hJ
  let g := hf.toOpenPartialHomeomorph f hD hOrder
  have hValue : f z₀ = r₀ • (A.param i p).val := by
    simp only [f, z₀, Submodule.coe_zero, map_zero, sub_zero]
  refine ⟨g, rfl, hf.mem_toOpenPartialHomeomorph_source hD hOrder, ?_, ?_⟩
  · rw [← hValue]
    exact hf.image_mem_toOpenPartialHomeomorph_target hD hOrder
  · rw [← hValue]
    exact hf.to_localInverse hD hOrder

/-- The radial and angular chart and the transported normal vector identify
each physical point uniquely on a ball about a model coordinate. -/
theorem exists_ball_injOn_linkNormalRayChart (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
    ∃ δ : ℝ, 0 < δ ∧
      InjOn (fun z : ℝ × Vec l × sphericalNormalFiber Γ (A.param i p) =>
        z.1 • (A.param i z.2.1).val - unitAnnulusBaseNormalCoordinates A i p z.2.1 z.2.2.val)
        (ball (1, p, 0) δ) := by
  obtain ⟨g, hMap, hz, _, _⟩ :=
    exists_openPartialHomeomorph_linkNormalRayChart A hs i p hp 1 zero_lt_one
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (g.open_source.mem_nhds hz)
  exact ⟨δ, hδ, hMap ▸ g.injOn.mono hball⟩

end

end Schauder.Analyticity
