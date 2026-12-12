import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedSlots
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxCoefficient
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiModelDensity

/-! # Radius factors in the physical amplitude source and flux -/

namespace Schauder.Analyticity
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 90000

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

omit [CompactSpace Γ] in
private theorem amplitude_pure_slots {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (Q : SimonAreaFirstJet F n d l →L[ℝ] ℝ) (m : ℝ) (p : Point n) (i : Fin A.count) (x : Vec l)
    (w : Vec d) (u : F) (η : C(Γ,Vec d)) (j : Fin (n+1)) :
    let V := fun x => η (A.param i x)
    let L := simonBaseCoordinate n j
    let C := fun w u η (c : Fin ((n+1)+1)) => m * Q (Fin.cases (simonAmplitudeValueJet A u η p i x)
      (fun j => simonAmplitudeGradientJet A w u η p i x (simonBaseCoordinate n j)) c)
    C w 0 0 0 = 0 ∧ C w 0 0 j.succ = m * Q (0,L.smulRight w,0,0,0,0) ∧
    C 0 u 0 0 = m * Q (u,0,0,0,0,0) ∧ C 0 u 0 j.succ = m * (p.1 * Q (0,0,L.smulRight u,0,0,0)) ∧
    C 0 0 η 0 = m * (p.1⁻¹ * Q (0,0,0,V x,0,fderiv ℝ V x)) ∧ C 0 0 η j.succ = m * Q (0,0,0,0,L.smulRight (V x),0) := by
  intro V L C
  let Z := SimonAreaFirstJet F n d l
  have zeroMap {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t : ℝ) :
      t • (0 : X →L[ℝ] Y) = 0 := by ext a : 1; exact smul_zero t
  have hβ : p.1 • ((0,0,L.smulRight u,0,0,0) : Z) = (0,0,p.1 • L.smulRight u,0,0,0) := by
    simp only [Prod.smul_mk,zeroMap,smul_zero]
  have hη : p.1⁻¹ • ((0,0,0,V x,0,fderiv ℝ V x) : Z) =
      (0,0,0,p.1⁻¹ • V x,0,p.1⁻¹ • fderiv ℝ V x) := by
    simp only [Prod.smul_mk,zeroMap,smul_zero]
  have hβ' := (Q.map_smul p.1 ((0,0,L.smulRight u,0,0,0) : Z)).symm.trans (congrArg Q hβ)
  have hη' := (Q.map_smul p.1⁻¹ ((0,0,0,V x,0,fderiv ℝ V x) : Z)).symm.trans (congrArg Q hη)
  simp only [smul_eq_mul] at hβ' hη'
  rw [hβ',hη']
  have hzero : Q (0,0,0,0,0,0) = 0 := Q.map_zero
  simp only [C,simonAmplitudeValueJet,simonAmplitudeGradientJet,Fin.cases_zero,Fin.cases_succ,
    ContinuousMap.zero_apply,ContinuousLinearMap.smulRight_zero,fderiv_const_apply,smul_zero,zeroMap]
  change m * Q (0,0,0,0,0,0) = 0 ∧ _
  rw [hzero,mul_zero]
  repeat' constructor

/-- On an embedded slice, the source and flux for pure scalar-amplitude tests
are the named independent jet derivatives with their physical radius factors. -/
theorem physicalAmplitudeChartCoefficient_eq_modePaths
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (p : SimonAnnularCenter n τ)
    (hb : (P.gauge p.val).2 ∈ U) (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (w : Vec d) (u : linkDegreeOneSubspace A k) (η : SmoothNormalSection A) (j : Fin (n+1)) :
    let C := fun w u η c => simonPhysicalAmplitudeChartCoefficient A v hk
      (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height w u η c i p.val x
    let m := p.val.1^(k-1) * Real.sqrt (linkChartMetric (A.param i) x).det
    C w 0 0 0 = 0 ∧ C w 0 0 j.succ = m * deriv (P.translationJetDensityPath hk i j p.val x w) 0 ∧
    C 0 u 0 0 = m * deriv (P.degreeOneValueJetDensityPath hk i p.val x u) 0 ∧
    C 0 u 0 j.succ = m * (p.val.1 * deriv (P.labelJetDensityPath hk i j p.val x u) 0) ∧
    C 0 0 (simonJacobiFixedField A η) 0 = m * (p.val.1⁻¹ * deriv (P.normalHeightJetDensityPath hk i η 0 p.val x) 0) ∧
    C 0 0 (simonJacobiFixedField A η) j.succ = m * deriv (P.normalHeightJetDensityPath hk i η j.succ p.val x) 0 := by
  intro C m
  have he := E.physicalModePaths_eq_same_covector hk hU hg p hb i hx w u η j
  dsimp only at he
  rw [he.1,he.2.1,he.2.2.1,he.2.2.2.1,he.2.2.2.2]
  exact amplitude_pure_slots
    (fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x)
      (simonPhysicalFieldJet A (fun y => (P.gauge y).1) (fun y => (P.gauge y).2) P.height p.val i x))
    m p.val i x w u (simonJacobiFixedField A η) j

end SimonPhysicalSlice.EmbeddedRegularSlice
end
end Schauder.Analyticity
