import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevDerivatives
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.PhysicalCoordinateJetNorms

/-! # Coordinate Sobolev derivatives of the physical high field -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

set_option cleanup.letToHave false in
/-- On any region covered by the annuli, the high field has the Sobolev value,
gradient and Hessian required by the mixed norm. The angular orders of the
three canonical tensors are respectively two, one and zero above the common order. -/
theorem physicalAngularSobolevCoordinates_of_annular_cover [CompactSpace Γ] {ι : Type*}
    {s : ℕ} {q : Point n → C(Γ,Vec d)} {c : ι → Point n}
    (hc : ∀ i, 0 < (c i).1) {K : ι → ℝ} {φ : ι → C(Γ,Vec d)}
    (χ : ι → SmoothNormalSection A) (hχ : ∀ i θ, ((χ i).val θ).val = φ i θ)
    (hq : ∀ i, ContDiffOn ℝ ∞ q (physicalAnnularBaseBall (c i)))
    (h : ∀ i, PhysicalAnnularAngularSobolevBound A hsphere s q (φ i) (c i).2 (c i).1 (K i))
    {U : Set (Point n)} (hU : U ⊆ ⋃ i, physicalAnnularBaseBall (c i)) :
    let zH (p : Point n) := p.1 • physicalAngularSobolevSection A hsphere s q p
    let Q (p : Point n) := p.1⁻¹ • zH p
    ContDiffOn ℝ 2 Q U ∧
      (∀ p ∈ U, agrees_at_lower_order A (show s ≤ s+2 by omega)
        (physicalCoordinateJetZero n _ (physicalAngularSobolevJet A hsphere (s+2) 0 q p)) (Q p)) ∧
      (∀ p ∈ U, agrees_array_at_lower_order A (show s ≤ s+1 by omega)
        (physicalCoordinateJetOne n _ (physicalAngularSobolevJet A hsphere (s+1) 1 q p)) (rCylGradient Q p)) ∧
      ∀ p ∈ U, physicalAngularSobolevJet A hsphere s 2 q p =
        p.1^2 • iteratedFDeriv ℝ 2 Q p := by
  intro zH Q
  let V := physicalAngularSobolevSection A hsphere s q
  have hLocal (i : ι) := (h i).physicalAngularSobolevSection (hc i) (χ i) (hχ i) (hq i)
  have hNear (i : ι) {p : Point n} (hp : p ∈ physicalAnnularBaseBall (c i)) : Q =ᶠ[𝓝 p] V := by
    filter_upwards [isOpen_ball.mem_nhds hp] with x hx
    exact inv_smul_smul₀ (radial_pos_of_mem_physicalAnnularBaseBall (hc i) hx).ne' _
  have hRep (i : ι) (j : ℕ) (hj : j ≤ 2) (p : Point n) (hp : p ∈ physicalAnnularBaseBall (c i)) :=
    ((h i).canonical (χ i) (hχ i) (fun x hx θ =>
      (ContinuousMap.evalCLM ℝ θ : C(Γ, Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp x
        ((hq i).contDiffAt (isOpen_ball.mem_nhds hx))) j hj).1 p hp
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hp)
    exact (((hLocal i).1.contDiffAt (isOpen_ball.mem_nhds hi)).congr_of_eventuallyEq
      (hNear i hi)).contDiffWithinAt
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hp)
    apply (agrees_at_lower_order_iff A _ _ _).2
    rw [(hNear i hi).eq_of_nhds]
    have he := (hRep i 0 (by decide) p hi).lower_eq (show s ≤ s+2 by omega)
    have hr := congrArg (fun T : Point n [×0]→L[ℝ] LinkSobolev A s => T (0 : Fin 0 → Point n)) he
    have h0 : (Fin.elim0 : Fin 0 → Point n) = 0 := Subsingleton.elim _ _
    simpa only [physicalCoordinateJetZero_apply, h0, V, physicalAngularSobolevSection,
      Nat.sub_zero, ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply] using hr
  · intro p hp k
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hp)
    apply (agrees_at_lower_order_iff A _ _ _).2
    have he := (hRep i 1 (by decide) p hi).lower_eq (show s ≤ s+1 by omega)
    have hDer : physicalAngularSobolevJet A hsphere s 1 q p = p.1 • iteratedFDeriv ℝ 1 Q p := by
      rw [((hNear i hi).iteratedFDeriv ℝ 1).eq_of_nhds]
      simpa only [pow_one] using ((hLocal i).2 1 (by decide) p hi).symm
    rw [hDer] at he
    rw [← physicalCoordinateJetOne_radial_smul]
    exact congrArg (fun T : Point n [×1]→L[ℝ] LinkSobolev A s => T (fun _ => coordDir n k)) he
  · intro p hp
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hU hp)
    rw [((hNear i hi).iteratedFDeriv ℝ 2).eq_of_nhds]
    exact ((hLocal i).2 2 le_rfl p hi).symm

end Schauder.Analyticity
