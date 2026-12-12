import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenHolderFromOverlapBounds
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenProfileBounds

/-! # The frozen Hölder estimate for a covered family of Simon annuli -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}
variable {bounds : ℕ → ℝ → ℝ} {σ τ ε K R η δ C : ℝ} {Cs : ℕ → ℝ}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1800000 in
/-- The common physical solutions on a prescribed covered family recover the
full frozen Hölder estimate. Annular comparisons control the frozen center,
label, and angular profile. The original Simon bounds supply the tilt, and the
unit slice at the origin gives the absolute bounds. -/
theorem SimonAnnularSliceFamily.frozenHolder_of_coveredAnnuli
    {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
    {raw : ∀ c : SimonAnnularCenter n τ, SimonAnnularGraph chart M Φ b bounds ε σ c.val}
    (F : SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw)
    (hcover : ∀ c, (raw c).CoversSolid)
    (hs : SimonData chart M Φ b σ τ K ε bounds)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hag : SimonLinkFamilyAgreement chart U v b τ)
    (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hσ : 0 ≤ σ) (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hR : 0 < R) (hη : 0 < η) (hC : 0 ≤ C) (hCs : ∀ s, 0 ≤ Cs s)
    (χ : ball (0 : Vec n) τ → SmoothNormalSection A)
    (hq : ∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) :
    ∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ ((1026 * (Cs s + 2 * C) + K) * ε) := by
  classical
  let B := ↥(linkDegreeOneSubspace A k)
  let y₀ : ball (0 : Vec n) τ := ⟨0, mem_ball_self hτ⟩
  let qExt (y : Vec n) : PhysicalAngularSlice Γ B :=
    if hy : y ∈ ball (0 : Vec n) τ then q ⟨y, hy⟩ else q y₀
  let χExt (y : Vec n) : SmoothNormalSection A :=
    if hy : y ∈ ball (0 : Vec n) τ then χ ⟨y, hy⟩ else χ y₀
  let g (ρ : ℝ) (y : Vec n) : Point n → Vec d × B :=
    if h : ((ρ, y) : Point n) ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
      then (F.solved ⟨(ρ, y), h⟩).gauge else 0
  let w (ρ : ℝ) (y : Vec n) : Point n → C(Γ, Vec d) :=
    if h : ((ρ, y) : Point n) ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ
      then (F.solved ⟨(ρ, y), h⟩).normal else 0
  let center (ρ : ℝ) (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ) (hρ : 0 < ρ) (hρτ : ρ < τ/16) :
      SimonAnnularCenter n τ := ⟨(ρ, y), ⟨⟨hρ, hρτ⟩, hy⟩⟩
  have hqExt (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ) : qExt y = q ⟨y, hy⟩ := dite_eq_left hy
  have hχExt (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ) : χExt y = χ ⟨y, hy⟩ := dite_eq_left hy
  have hg (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ) (ρ : ℝ) (hρ : 0 < ρ) (hρτ : ρ < τ/16) :
      g ρ y = (F.solved (center ρ y hy hρ hρτ)).gauge :=
    dite_eq_left ⟨⟨hρ,hρτ⟩,hy⟩
  have hw (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ) (ρ : ℝ) (hρ : 0 < ρ) (hρτ : ρ < τ/16) :
      w ρ y = (F.solved (center ρ y hy hρ hρτ)).normal :=
    dite_eq_left ⟨⟨hρ,hρτ⟩,hy⟩
  intro s
  have hinc := frozenHolder_of_solvedAnnularOverlap hsphere s hτ hσ hC (hCs s) hε Φ
    (fun y => (qExt y).center) (fun y => (qExt y).label) χExt (fun y => (qExt y).normal)
    (fun y hy θ => by
      rw [hqExt y hy, hχExt y hy]
      exact (hq ⟨y, hy⟩).2.2.2.1 θ)
    g w
    (fun y hy ρ hρ hρτ => by
      rw [hg y hy ρ hρ hρτ]
      exact (F.solved (center ρ y hy hρ hρτ)).gauge_smooth)
    (fun y hy ρ hρ hρτ => by
      simp only [hqExt y hy, hg y hy ρ hρ hρτ, hw y hy ρ hρ hρτ, mul_assoc]
      exact (F.estimates (center ρ y hy hρ hρτ)).2.2.1 0 le_rfl (by norm_num))
    (fun y hy ρ hρ hρτ => by
      simp only [hqExt y hy, hw y hy ρ hρ hρτ, mul_assoc]
      exact (F.estimates (center ρ y hy hρ hρτ)).2.2.2 s)
    (fun y hy z hz ρ hρ hρτ => by
      dsimp only
      rw [hg y hy ρ hρ hρτ, hg z hz ρ hρ hρτ, hw y hy ρ hρ hρτ, hw z hz ρ hρ hρτ]
      exact F.overlap (center ρ y hy hρ hρτ) (center ρ z hz hρ hρτ) (hcover _))
  apply frozenSimonHolderEstimate_of_increments hs hag hτ hτ₁ hσ hK hε hR hη q χ hq s
    (H := 1026 * (Cs s + 2 * C))
    (mul_nonneg (by norm_num) (add_nonneg (hCs s) (mul_nonneg (by norm_num) hC)))
  intro y z
  obtain ⟨ha, hb, hSob⟩ := hinc y.val y.property z.val z.property
  rw [hqExt _ y.property, hqExt _ z.property] at ha hb
  rw [hχExt _ y.property, hχExt _ z.property] at hSob
  linarith only [ha, hb, hSob]

end Schauder.Analyticity
