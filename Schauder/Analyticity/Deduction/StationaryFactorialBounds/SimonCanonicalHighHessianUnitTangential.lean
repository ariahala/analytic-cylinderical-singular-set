import Schauder.Analyticity.ProjectedSystem.HighMode.SimonCanonicalHighHessian
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonCanonicalHighHessianTangential
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonUnitHighSobolevSmoothness

/-! # The differentiated exact Hessian of the actual unit Sobolev fields -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ a : Γ, ‖a.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- Every tangential derivative of the actual canonical tensor on the
unit cylinder has the corresponding exact covariant Hessian and radial
metric term. The simultaneous lower-order identity is for the same
canonical divided Sobolev height. -/
theorem SimonPhysicalSlice.canonicalHighAngularHessian_unit_tangential_eq
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (s : ℕ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (m : ℕ) (j : Fin m → Fin n) :
    let ρ := τ / 16
    let T := spineRescale (0 : Vec n) ρ
    let z := P.sobolevHeight s
    let W := fun p : Point n => p.1⁻¹ • z p
    let Q := fun p =>
      physicalCoordinateJetZero n _ (physicalAngularSobolevJet A hsphere (s + 2) 0 P.dividedHeight p)
    let G := fun p =>
      physicalCoordinateJetOne n _ (physicalAngularSobolevJet A hsphere (s + 1) 1 P.dividedHeight p)
    let Z := fun p => ρ⁻¹ • z (T p)
    let Qm := cylinderTangentialCoordinateDeriv m j (Q ∘ T)
    let Zm := cylinderTangentialCoordinateDeriv m j Z
    let Hm := cylinderTangentialCoordinateDeriv m j
      (canonicalHighAngularHessian A hsphere W Q G ∘ T)
    ∀ p ∈ cylinder n 1,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Qm p) = p.1⁻¹ • Zm p ∧
      Hm p = linkTensorDerivativeCLM A hsphere 2 s (Qm p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Zm p) := by
  intro ρ T z W Q G Z Qm Zm Hm
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hfit : ‖(0 : Vec n)‖ + ρ * 1 ≤ ρ := by simp
  have hMap : MapsTo T (cylinder n 1) (cylinder n ρ) :=
    mapsTo_spineRescale_cylinder 0 hρ hfit
  have hT : ContDiff ℝ ∞ T := by
    change ContDiff ℝ ∞ (fun p : Point n => (ρ * p.1, (0 : Vec n) + ρ • p.2))
    fun_prop
  have hPhysicalZ : ContDiffOn ℝ ∞ z (cylinder n ρ) :=
    contDiff_fst.contDiffOn.smul (P.physicalDividedSobolevHeight_contDiffOn hτ s)
  have hPhysicalQ : ContDiffOn ℝ ∞ Q (cylinder n ρ) := by
    apply (P.physicalDividedSobolevHeight_contDiffOn hτ (s + 2)).congr
    intro p _
    have hzero : (Fin.elim0 : Fin 0 → Point n) = 0 := Subsingleton.elim _ _
    simp only [Q, physicalCoordinateJetZero_apply, hzero, physicalAngularSobolevSection]
  have hZ : ContDiffOn ℝ ∞ Z (cylinder n 1) :=
    ((hPhysicalZ.comp hT.contDiffOn hMap)).const_smul ρ⁻¹
  have hQ : ContDiffOn ℝ ∞ (Q ∘ T) (cylinder n 1) :=
    hPhysicalQ.comp hT.contDiffOn hMap
  have h := P.canonicalHighAngularHessian_unit_eq hτ s hχ
  exact fun p hp => exactHighAngularHessian_cylinderTangentialCoordinateDeriv A hsphere hZ hQ
    (fun p hp => (h p hp).1) (fun p hp => (h p hp).2) m j hp

end Schauder.Analyticity
