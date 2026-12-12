import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceIntersectionModel

/-! The normal variation of the model intersection in the two gauge parameters. -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter
open scoped Topology

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The model intersection differential determines the normal displacement from
the normal part of the ambient translation and the angular normal velocity. -/
theorem unitAnnulusModelNormalVariation_eq (A : LinkAtlas l Γ) {i : Fin A.count}
    {p : Vec l} (hp : p ∈ (A.param i).source) (r : ℝ)
    (v : ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)) (c : Vec d)
    (ν : sphericalNormalFiber Γ (A.param i p))
    (h : unitAnnulusModelIntersectionL A i p r v = c + r • ν.val) :
    v.2.2.val = -(sphericalNormalFiber Γ (A.param i p)).starProjection c - r • ν.val := by
  let θ := A.param i p
  let N := sphericalNormalFiber Γ θ
  let D := fderiv ℝ (fun q => (A.param i q).val) p
  have hrad : N.starProjection θ.val = 0 := sphericalNormalProjection_radial θ
  have htan (t : Vec l) : N.starProjection (D t) = 0 := by
    change (sphericalNormalFiber Γ θ).starProjection (D t) = 0
    rw [sphericalNormalFiber_eq_orthogonal_radial_tangent, Submodule.starProjection_apply_eq_zero_iff]
    apply Submodule.le_orthogonal_orthogonal _
    apply Submodule.mem_sup_right
    change D t ∈ linkTangentFiber Γ (A.param i p)
    rw [A.linkTangentFiber_eq_range_chartDerivative hp]
    exact ⟨t, rfl⟩
  have hn : N.starProjection v.2.2.val = v.2.2.val :=
    Submodule.starProjection_eq_self_iff.mpr v.2.2.property
  have hν : N.starProjection ν.val = ν.val := Submodule.starProjection_eq_self_iff.mpr ν.property
  have h' := congrArg (fun w : Vec d => N.starProjection w) h
  change N.starProjection (v.1 • θ.val + r • D v.2.1 - v.2.2.val) =
    N.starProjection (c + r • ν.val) at h'
  simp only [map_sub, map_add, map_smul, hrad, htan, smul_zero, add_zero, zero_sub, hn, hν] at h'
  change v.2.2.val = -N.starProjection c - r • ν.val
  calc
    v.2.2.val = -(-v.2.2.val) := (neg_neg _).symm
    _ = -(N.starProjection c + r • ν.val) := congrArg Neg.neg h'
    _ = -N.starProjection c - r • ν.val := by abel

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 110000 in
/-- Differentiating a curve of exact model intersections gives the normal
displacement variation. The derivative of the moving transport drops out
because the model normal displacement is zero. -/
theorem unitAnnulusModelNormalVariation_of_intersectionCurve
    (A : LinkAtlas l Γ) {i : Fin A.count} {p : Vec l}
    (hp : p ∈ (A.param i).source) (r : ℝ)
    {z : ℝ → ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)}
    {v : ℝ × Vec l × sphericalNormalFiber Γ (A.param i p)}
    (hz₀ : z 0 = (r, p, 0)) (hz : HasDerivAt z v 0)
    {a Θ : ℝ → Vec d} {c : Vec d} {ν : sphericalNormalFiber Γ (A.param i p)}
    (ha : HasDerivAt a c 0) (hΘ : HasDerivAt Θ ν.val 0)
    {T : ℝ → Vec d →L[ℝ] Vec d} (hT₀ : T 0 = 1) (hT : DifferentiableAt ℝ T 0)
    (hEq : ∀ᶠ s in 𝓝 (0 : ℝ),
      (z s).1 • (A.param i (z s).2.1).val = a s + r • Θ s + T s (z s).2.2.val) :
    v.2.2.val = -(sphericalNormalFiber Γ (A.param i p)).starProjection c - r • ν.val := by
  let N := sphericalNormalFiber Γ (A.param i p)
  let X := ℝ × Vec l × N
  let P : X →L[ℝ] Vec d :=
    N.subtypeL.comp ((snd ℝ (Vec l) N).comp (snd ℝ ℝ (Vec l × N)))
  have hnormal : HasDerivAt (fun s => (z s).2.2.val) v.2.2.val 0 :=
    P.hasFDerivAt.comp_hasDerivAt 0 hz
  have hnormal₀ : (z 0).2.2.val = 0 := by rw [hz₀]; rfl
  have htransport : HasDerivAt (fun s => T s (z s).2.2.val) v.2.2.val 0 := by
    simpa only [hnormal₀, map_zero, hT₀, one_apply_eq_self, zero_add] using hT.hasDerivAt.clm_apply hnormal
  have hleft : HasDerivAt (fun s => (z s).1 • (A.param i (z s).2.1).val - (z s).2.2.val)
      (unitAnnulusModelIntersectionL A i p r v) 0 :=
    (hasFDerivAt_unitAnnulusModelIntersection A hp r).comp_hasDerivAt_of_eq 0 hz hz₀.symm
  have hright : HasDerivAt (fun s => a s + r • Θ s + (T s (z s).2.2.val - (z s).2.2.val))
      (c + r • ν.val) 0 := by
    have h := (ha.add (hΘ.const_smul r)).add (htransport.sub hnormal)
    have hfun : a + r • Θ + ((fun s => T s (z s).2.2.val) - fun s => (z s).2.2.val) =
        (fun s => a s + r • Θ s + (T s (z s).2.2.val - (z s).2.2.val)) := by
      funext s
      rfl
    rwa [hfun, sub_self, add_zero] at h
  have heq : (fun s => (z s).1 • (A.param i (z s).2.1).val - (z s).2.2.val) =ᶠ[𝓝 (0 : ℝ)]
      (fun s => a s + r • Θ s + (T s (z s).2.2.val - (z s).2.2.val)) := by
    filter_upwards [hEq] with s hs
    rw [hs, add_sub_assoc]
  exact unitAnnulusModelNormalVariation_eq A hp r v c ν (hleft.unique (hright.congr_of_eventuallyEq heq))

end Schauder.Analyticity
