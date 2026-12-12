import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyPolarNormalTransport
import TauCeti.Analysis.Holder.Algebra

/-! # Evaluation of analytic fields of polar transports -/

namespace Schauder.Analyticity

open ContinuousLinearMap Filter Metric TauCeti
open scoped NNReal Topology

noncomputable section

private theorem norm_sq_lt_one_of_norm_lt_one {R : Type*} [NormedRing R] {a : R}
    (h : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [pow_two]
  have hmul := mul_le_mul_of_nonneg_left h.le (norm_nonneg a)
  exact (norm_mul_le _ _).trans_lt ((by simpa only [mul_one] using hmul :
    ‖a‖ * ‖a‖ ≤ ‖a‖).trans_lt h)

/-- The polar formula commutes with continuous algebra homomorphisms on the
unit gap ball. In particular it commutes with evaluation of an operator field. -/
theorem _root_.ContinuousAlgHom.map_projectionPolarTransport
    {R S : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [NormedRing S] [NormedAlgebra ℝ S] (φ : R →A[ℝ] S) {P Q : R}
    (hgap : ‖P - Q‖ < 1) :
    φ (projectionPolarTransport P Q) = projectionPolarTransport (φ P) (φ Q) := by
  let G := 1 - (P - Q)^2
  let R₀ := sqrtNearOne R G
  have hgap' := norm_sq_lt_one_of_norm_lt_one hgap
  have hNear : ‖G - 1‖ < 1 := by
    change ‖1 - (P - Q) ^ 2 - 1‖ < 1
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hgap'
  have hSq : R₀ * R₀ = G := mul_self_sqrtNearOne hNear
  have hRootUnit : IsUnit R₀ := isUnit_mul_self_iff.mp
    (hSq.symm ▸ (isUnit_one_sub_of_norm_lt_one hgap' : IsUnit G))
  have hInv := hRootUnit.map_ringInverse φ.toRingHom
  change φ (Ring.inverse R₀) = Ring.inverse (φ R₀) at hInv
  change φ (projectionOverlap P Q * Ring.inverse R₀) = _
  rw [map_mul, hInv]
  simp only [R₀, φ.map_sqrtNearOne hNear, G, projectionOverlap,
    projectionPolarTransport, map_one, map_sub, map_pow, map_add, map_mul]

section BoundedContinuousFunction

variable {X R : Type*} [TopologicalSpace X] [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]

open scoped BoundedContinuousFunction

/-- Evaluation at a point as a continuous algebra homomorphism of bounded fields. -/
def boundedContinuousFunctionEvalAlgHom (x : X) : (X →ᵇ R) →A[ℝ] R where
  toAlgHom :=
    { toRingHom :=
        { toFun := fun f => f x
          map_one' := rfl
          map_mul' := fun _ _ => rfl
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      commutes' := fun _ => rfl }
  cont := (BoundedContinuousFunction.evalCLM ℝ x).continuous

/-- On a uniformly small gap, the Banach algebra formula evaluates to the
pointwise polar formula in the ambient endomorphism algebra. -/
theorem projectionPolarTransport_boundedContinuousFunction_apply (P Q : X →ᵇ R)
    (hgap : ‖P - Q‖ < 1) (x : X) :
    projectionPolarTransport P Q x = projectionPolarTransport (P x) (Q x) :=
  (boundedContinuousFunctionEvalAlgHom x).map_projectionPolarTransport hgap

end BoundedContinuousFunction

/-- The Hölder algebra formula agrees at every point with polar transport. -/
theorem projectionPolarTransport_holderSpace_apply {X R : Type*} [MetricSpace X]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] {α : ℝ≥0}
    (P Q : HolderSpace α X R) (hgap : ‖P - Q‖ < 1) (x : X) :
    projectionPolarTransport P Q x = projectionPolarTransport (P x) (Q x) :=
  (HolderSpace.evalA x).map_projectionPolarTransport hgap

end
end Schauder.Analyticity
