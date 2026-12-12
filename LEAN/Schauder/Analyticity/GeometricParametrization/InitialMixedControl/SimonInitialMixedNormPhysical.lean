import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevCoordinates
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNorm
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalSlice

/-! # Physical fields in the initial mixed-norm estimate -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff ENNReal NNReal

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The physical high field in the angular Sobolev space of order `s`.
Its divided height is the canonical realization of the physical normal. -/
noncomputable def SimonPhysicalSlice.sobolevHeight
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (s : ℕ) (p : Point n) : LinkSobolev A s :=
  p.1 • physicalAngularSobolevSection A hsphere s P.dividedHeight p

/-- The square cylinder used for the initial estimate is contained in the
annular neighborhoods carrying the smooth physical fields. -/
theorem cylinder_subset_simonAnnularBaseBalls {τ : ℝ} (hτ : 0 < τ) :
    cylinder n (τ/16) ⊆ ⋃ c : SimonAnnularCenter n τ, physicalAnnularBaseBall c.val := by
  intro p hp
  let c : SimonAnnularCenter n τ := ⟨p,hp.1,
    ball_subset_ball (by linarith only [hτ] : τ/16 ≤ τ) hp.2⟩
  exact mem_iUnion.mpr ⟨c,mem_ball_self (div_pos hp.1.1 (by norm_num))⟩

/-- The center and label of the same physical slice are smooth on the square
cylinder of the initial estimate. -/
theorem SimonPhysicalSlice.gauge_contDiffOn_cylinder
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q) (hτ : 0 < τ) :
    ContDiffOn ℝ ∞ P.gauge (cylinder n (τ/16)) :=
  P.gauge_smooth.mono (cylinder_subset_simonAnnularBaseBalls hτ)

set_option cleanup.letToHave false in
/-- The mixed conical norm controls the very fields constructed on the physical
annuli, with a coefficient depending on the same frozen family as the eight
operator norms. -/
theorem SimonPhysicalSlice.exists_cylMinimalXOn_le_with_hessian
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ) (hs : 2 ≤ s)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    let zH := P.sobolevHeight s
    let Q := fun p => physicalCoordinateJetZero n _
      (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight p)
    let D := cylinder n (τ/16)
    ContDiffOn ℝ 2 zH D ∧
      (∀ p ∈ D, lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q p) = p.1⁻¹ • zH p) ∧
      ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M₁ : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ D, has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M₁ p) (H p)) ∧
      (∀ p ∈ D, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) ∧
      cylMinimalXOn A k α 1 D zH (Prod.fst ∘ P.gauge) (Prod.snd ∘ P.gauge) U M₁ H ≤
        (physicalMixedNormConstant d n : ℝ≥0∞) * ENNReal.ofReal ((18*(C+Cs s)+3*F)*ε) := by
  intro zH Q D
  obtain ⟨hH,hQ,hW,hT⟩ := physicalAngularSobolevCoordinates_of_annular_cover
    (s := s) (q := P.dividedHeight) (c := fun c : SimonAnnularCenter n τ => c.val)
    (fun c => c.property.1.1) (fun c => χ c.spine) (fun c θ => hχ c.spine θ)
    P.dividedHeight_smooth_on_ball (fun c => P.angular_estimate c s)
    (cylinder_subset_simonAnnularBaseBalls hτ)
  have hH' : ContDiffOn ℝ 2 (fun p : Point n => p.1⁻¹ • zH p) D := hH
  refine ⟨(contDiff_fst.contDiffOn.smul hH').congr (fun p hp => ?_), ?_, ?_⟩
  · change zH p = p.1 • p.1⁻¹ • zH p
    rw [smul_inv_smul₀ hp.1.1.ne']
  · intro p hp
    exact (agrees_at_lower_order_iff A _ _ _).mp (hQ p hp)
  obtain ⟨hHigh,hCenter,hLabel⟩ :=
    P.weightedJetBounds hτ hτ₁ hασ hσ₁ hε hC hCs s hF hχ hfrozen
  have hg : ContDiffOn ℝ 2 P.gauge D := (P.gauge_contDiffOn_cylinder hτ).of_le (by simp)
  exact exists_cylMinimalXOn_le_of_physical_operator_jets_with_hessian A hsphere hs k α (τ/16) zH
    (Prod.fst ∘ P.gauge) (Prod.snd ∘ P.gauge)
    (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight)
    (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight)
    (physicalAngularSobolevJet A hsphere s 2 P.dividedHeight)
    hH' hg.fst hg.snd hQ hW hT (hHigh 0 (by decide)) (hHigh 1 (by decide))
    (hHigh 2 (by decide)) hCenter hLabel

/-- The selected conical blocks and their mixed estimate. -/
theorem SimonPhysicalSlice.exists_cylMinimalXOn_le
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1)
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s) (s : ℕ) (hs : 2 ≤ s)
    {F : ℝ} (hF : 0 ≤ F) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hfrozen : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    let zH := P.sobolevHeight s
    let D := cylinder n (τ/16)
    ContDiffOn ℝ 2 zH D ∧ ∃ (U : Point n → LinkTensorSobolev A 1 s)
      (M₁ : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Point n → LinkTensorSobolev A 2 s),
      (∀ p ∈ D, has_cone_angular_blocks A hs zH (fun x => x.1⁻¹ • zH x) p (U p) (M₁ p) (H p)) ∧
      cylMinimalXOn A k α 1 D zH (Prod.fst ∘ P.gauge) (Prod.snd ∘ P.gauge) U M₁ H ≤
        (physicalMixedNormConstant d n : ℝ≥0∞) * ENNReal.ofReal ((18*(C+Cs s)+3*F)*ε) := by
  obtain ⟨hZ, _, U, M₁, H, hBlocks, _, hBound⟩ :=
    P.exists_cylMinimalXOn_le_with_hessian hτ hτ₁ hασ hσ₁ hε hC hCs s hs hF hχ hfrozen
  exact ⟨hZ,U,M₁,H,hBlocks,hBound⟩


end Schauder.Analyticity
