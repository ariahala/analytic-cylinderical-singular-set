import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkAngularC2Sobolev
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessFrozenHolder

/-! # Angular C² size of the normalized slice of a tangent cylinder -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal

open private IsFrozenSimonProfile.eq_of_smallTangentGauge from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonWitnessFrozenHolder
open private smoothLinkSobolev_eq_zero_of_ambient_zero from Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularSobolevRealization

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
/-- Every normalized frozen profile in the prescribed uniqueness neighborhoods
has angular C² norm bounded linearly by its tilt and link parameters. The
zero-parameter reference is the untilted cylinder with zero normal field. -/
theorem HasSimonGaugeModelGeometry.exists_angularC2_frozen_le_parameters
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
    (hU : IsOpen U) (h0 : 0 ∈ U) (hv : v 0 = 0) (hgeom : HasSimonGaugeModelGeometry A hsphere k n U v)
    (D : AnnularChartCover A) {R η : ℝ} (hR : 0 < R) (hη : 0 < η) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ C ≥ 0, ∃ r > 0, ∀ (chart : NormalizedLinkChart A k) (Φ : Vec n → Vec d)
      (b : Vec n → chart.domain) (y : Vec n) (q : PhysicalAngularSlice Γ B) (χ : SmoothNormalSection A),
      IsFrozenSimonProfile chart hsphere Φ b v R η y q χ → (chart.height (b y)).val = v (b y).val →
      ‖(fderiv ℝ Φ y,(b y).val)‖ ≤ r →
      D.angularC2Norm q.normal ≤ ENNReal.ofReal (C * ‖(fderiv ℝ Φ y,(b y).val)‖) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let X := (Vec n →L[ℝ] Vec d) × B
  obtain ⟨D',parent,hidx,hm⟩ := hgeom
  obtain ⟨R',η',r,hR'pos,hR',hη'pos,hη',hr,Cg,hCg,J,hJ,hsolve,hlip⟩ :=
    hm.exists_lipschitz_frozenTangentGauges hsphere hk hl hcone hU h0 hv hidx hR hη
  let z := PhysicalAngularSlice.untilted Γ (0 : B)
  have hz : z.IsSmallTangentGauge hsphere v (0 : X) R' η' :=
    ⟨PhysicalAngularSlice.untilted_isNormalized (A := A) (n := n) hsphere k _ _ 0,
      mem_ball_self hR'pos,PhysicalAngularSlice.untilted_near _ hη'pos⟩
  let u₀ : SmoothNormalSection A := ⟨0,fun _ _ => contDiffOn_const⟩
  have hu₀ : smoothLinkSobolev A hsphere (l+3) u₀ = 0 :=
    smoothLinkSobolev_eq_zero_of_ambient_zero hsphere _ u₀ (fun _ => rfl)
  refine ⟨D.angularC2SobolevConstant hsphere * J (l+3),
    mul_nonneg (D.angularC2SobolevConstant_nonneg hsphere) (hJ _),r,hr,?_⟩
  intro chart Φ b y q χ hq hag ht
  let t : X := (fderiv ℝ Φ y,(b y).val)
  have hmem : t ∈ closedBall 0 r := mem_closedBall_zero_iff.mpr ht
  obtain ⟨q',χ',hq',hχ'⟩ := hsolve t hmem
  have heq := (IsFrozenSimonProfile.eq_of_smallTangentGauge hq hq' hχ' hag hR' hη').2
  have hw := (hlip 0 (mem_closedBall_self hr.le) t hmem z q' u₀ χ' hz hq' (fun _ => rfl) hχ').2 (l+3)
  rw [heq,hu₀,sub_zero,sub_zero] at hw
  rw [show (⇑q.normal) = fun θ => (χ.val θ).val from funext (fun θ => (hq.2.2.2.1 θ).symm)]
  exact (D.angularC2Norm_le_sobolev hsphere χ).trans (ENNReal.ofReal_le_ofReal
    ((mul_le_mul_of_nonneg_left hw (D.angularC2SobolevConstant_nonneg hsphere)).trans_eq (mul_assoc _ _ _).symm))

end Schauder.Analyticity
