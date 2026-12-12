import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormPhysical
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonMixedBaseAngularHeightJets

/-! # The mixed angular–base height input on the physical Simon slice -/

namespace Schauder.Analyticity
open Metric Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal
open private norm_coordDir from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularSobolevCoordinateArray
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 256

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The angular Sobolev lift of the physical section r Dⱼ(h/r) evaluates to the
actual weighted derivative at every link point of every positive-radius slice. -/
theorem SimonPhysicalSlice.exists_mixedBaseHeightSection
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (s : ℕ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    {p : Point n} (hp : p ∈ cylinder n (τ/16)) (j : Fin (n+1)) :
    ∃ u : SmoothNormalSection A,
      (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p (fun _ => coordDir n j) =
        smoothLinkSobolev A hsphere (s+1) u) ∧
      ∀ θ, (u.val θ).val = p.1 • dirDeriv (coordDir n j) (fun t => P.dividedHeight t θ) p := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp (cylinder_subset_simonAnnularBaseBalls hτ hp)
  have hreg (x) (hx : x ∈ physicalAnnularBaseBall c.val) (θ : Γ) :
      ContDiffAt ℝ ∞ (fun z => P.dividedHeight z θ) x :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp x
      ((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hx))
  have he := ((P.angular_estimate c s).canonical (χ c.spine) (hχ c.spine) hreg 1 (by decide)).1 p hc
  obtain ⟨u,hu,hv⟩ := he (fun _ => coordDir n j)
  refine ⟨u,hv,fun θ => ?_⟩
  simpa only [weightedAngularHeightJet,ContinuousMap.zero_apply,sub_zero,pow_one,
    smul_apply,iteratedFDeriv_one_apply,dirDeriv,SimonPhysicalSlice.dividedHeight] using hu θ

private theorem cylHolder_oneJet_coordinate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : Point n → (Point n [×1]→L[ℝ] E)) (j : Fin (n+1)) (α : ℝ≥0) (r : ℝ) :
    cylHolder α r (fun p => T p (fun _ => coordDir n j)) ≤ cylHolder α r T := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Point n) E (fun _ => coordDir n j)
  have hev : ‖ev‖ ≤ 1 := by
    apply ev.opNorm_le_bound zero_le_one
    intro f
    simpa [ev,norm_coordDir] using f.le_opNorm (fun _ : Fin 1 => coordDir n j)
  exact cylHolder_comp_contraction_le ev hev α r T

/-- One operator-norm bound controls the sup norm and the base Hölder increments
of all the observed radial and spine derivatives on the actual physical slice. -/
theorem SimonPhysicalSlice.cylHolder_mixedBaseHeight_observation
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : LinkSobolev A (s+1) →L[ℝ] E) :
    ∀ j : Fin (n+1), cylHolder α (τ/16) (fun p => T
      (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p (fun _ => coordDir n j))) ≤
        (‖T‖₊ : ℝ≥0∞) * ENNReal.ofReal ((18*(C+Cs s)+3*F)*ε) := by
  intro j
  have h := (P.weightedJetBounds hτ hτ₁ hασ hσ₁ hε hC hCs s hF hχ hfrozen).1 1 (by decide)
  have he := (cylHolder_oneJet_coordinate
    (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight) j α (τ/16)).trans h
  exact (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α (τ/16) _).trans (mul_le_mul_right he _)

/-- On the physical positive cylinder one finite chart array realizes every
component of the normal angular derivative of r Dⱼ(h/r). Its common Hölder
bound is uniform over radial and spine directions and all closed chart cores. -/
theorem SimonPhysicalSlice.exists_mixedBaseAngularHeightCoordinates
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (D : AnnularChartCover A) (s : ℕ) (hs : (Module.finrank ℝ (Vec l) : ℝ) < 2 * (s : ℝ))
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    ∃ T : LinkSobolev A (s+1) →L[ℝ] (Fin D.count → Fin l → Fin d → H^{(s : ℝ)}(Vec l)),
      let Z (p : Point n) (j : Fin (n+1)) := T
        (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p (fun _ => coordDir n j))
      (∀ j, cylHolder α (τ/16) (fun p => Z p j) ≤ (‖T‖₊ : ℝ≥0∞) *
        ENNReal.ofReal ((18*(C+Cs s)+3*F)*ε)) ∧
      ∀ p ∈ cylinder n (τ/16), ∀ (j : Fin (n+1)) (i : Fin D.count) (a : Fin l) (b' : Fin d)
        (x : Vec l), x ∈ closedBall (D.center i) (D.radius i) →
        chartBesselPointEvalL hs (Nat.cast_nonneg s) x (Z p j i a b') =
          ((((sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection
            (fderiv ℝ (fun y => p.1 • dirDeriv (coordDir n j)
              (fun t => P.dividedHeight t (A.param (D.index i) y)) p) x
              (EuclideanSpace.single a 1))) b' : ℝ) : ℂ) := by
  obtain ⟨T,hT⟩ := D.exists_normalMixedAngularChartArrayCLM hsphere hs
  refine ⟨T,?_⟩
  intro Z
  refine ⟨P.cylHolder_mixedBaseHeight_observation hτ hτ₁ hασ hσ₁ hε hC hCs s hF hχ hfrozen T,?_⟩
  intro p hp j i a b' x hx
  obtain ⟨u,hu,hval⟩ := P.exists_mixedBaseHeightSection hτ s hχ hp j
  have he := hT u i a b' x hx
  change chartBesselPointEvalL hs (Nat.cast_nonneg s) x
    (T (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p (fun _ => coordDir n j)) i a b') = _
  rw [hu]
  simpa only [hval] using he


end
end Schauder.Analyticity
