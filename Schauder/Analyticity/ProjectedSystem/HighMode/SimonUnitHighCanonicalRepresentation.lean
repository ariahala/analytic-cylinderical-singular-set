import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonCanonicalHighHessianUnitTangential

/-! # The canonical angular jet represents the actual unit divided height -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped Topology

open private SimonPhysicalSlice.unitDividedSobolevHeight_eq_radial from
  Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialUnitTraces

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ a : Γ, ‖a.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- In every angular Sobolev order, the actual unit divided height is the
canonical order-zero jet of the physical divided height pulled back by
dilation on the positive unit cylinder. -/
theorem SimonPhysicalSlice.unitDividedSobolevHeight_eq_canonicalJet
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (s : ℕ) :
    EqOn (P.unitDividedSobolevHeight s) (fun p => physicalCoordinateJetZero n _
      (physicalAngularSobolevJet A hsphere s 0 P.dividedHeight (spineRescale 0 (τ/16) p)))
      (cylinder n 1) := by
  rintro ⟨r, y⟩ hp
  let y₁ : ball (0 : Vec n) 1 := ⟨y, hp.2⟩
  have hr := SimonPhysicalSlice.unitDividedSobolevHeight_eq_radial P hτ y₁ s hp.1.1.ne'
  have hzero : (Fin.elim0 : Fin 0 → Point n) = 0 := Subsingleton.elim _ _
  simpa only [physicalCoordinateJetZero_apply, physicalAngularSobolevSection,
    hzero, unitTraceSpine, spineRescale, zero_add, y₁] using hr

/-- Tangential coordinate derivatives depend only on the restriction to an
open set. This applies also to fields with different extensions off the cylinder. -/
theorem cylinderTangentialCoordinateDeriv_congr {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {D : Set (Point n)}
    (hD : IsOpen D) {u v : Point n → E} (h : EqOn u v D) (m : ℕ) (j : Fin m → Fin n) :
    EqOn (cylinderTangentialCoordinateDeriv m j u)
      (cylinderTangentialCoordinateDeriv m j v) D := by
  induction m with
  | zero => exact h
  | succ m ih =>
    intro p hp
    have hNear := (ih (Fin.tail j)).eventuallyEq_of_mem (hD.mem_nhds hp)
    exact congrArg (fun L : Point n →L[ℝ] E => L (tangentDir (j 0))) hNear.fderiv_eq

/-- The exact differentiated angular Hessian expressed using the actual
unit divided Sobolev height, as used in the spine trace statements. -/
theorem SimonPhysicalSlice.canonicalHighAngularHessian_unitDivided_tangential_eq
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
    let Qm := cylinderTangentialCoordinateDeriv m j (P.unitDividedSobolevHeight (s + 2))
    let Zm := cylinderTangentialCoordinateDeriv m j Z
    let Hm := cylinderTangentialCoordinateDeriv m j
      (canonicalHighAngularHessian A hsphere W Q G ∘ T)
    ∀ p ∈ cylinder n 1,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Qm p) = p.1⁻¹ • Zm p ∧
      Hm p = linkTensorDerivativeCLM A hsphere 2 s (Qm p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Zm p) := by
  intro ρ T z W Q G Z Qm Zm Hm p hp
  have hD : IsOpen (cylinder n 1) := isOpen_Ioo.prod isOpen_ball
  have he : Qm p = cylinderTangentialCoordinateDeriv m j (Q ∘ T) p :=
    cylinderTangentialCoordinateDeriv_congr hD
      (P.unitDividedSobolevHeight_eq_canonicalJet hτ (s + 2)) m j hp
  rw [he]
  exact P.canonicalHighAngularHessian_unit_tangential_eq hτ s hχ m j p hp

end Schauder.Analyticity
