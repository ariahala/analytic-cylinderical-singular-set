import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenHolderFromOverlapCenter
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenHolderFromOverlapSobolev

/-! # Hölder control of all frozen fields from annular overlap -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

private theorem normalizedPoint_of_mem_physicalBall {c p : Point n}
    (hc : 0 < c.1) (hp : p ∈ physicalAnnularBaseBall c) :
    ∃ e ∈ ball ((1, 0) : Point n) (1 / 8), p = spineRescale c.2 c.1 e := by
  rw [← image_spineRescale_unitBaseBall hc] at hp
  obtain ⟨e, he, rfl⟩ := hp
  exact ⟨e, he, rfl⟩

set_option maxHeartbeats 1200000 in
/-- The common-ball equalities and the local mixed annular estimates control
the frozen center coefficient, link label, and angular Sobolev profile on the
entire spine ball. The coefficient is uniform in the nonnegative exponent. -/
theorem frozenHolder_of_solvedAnnularOverlap
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    {τ σ C Cs ε : ℝ} (hτ : 0 < τ) (hσ : 0 ≤ σ)
    (hC : 0 ≤ C) (hCs : 0 ≤ Cs) (hε : 0 ≤ ε)
    (Φ : Vec n → Vec d) (a : Vec n → Vec d) (b : Vec n → B)
    (χ : Vec n → SmoothNormalSection A) (φ : Vec n → C(Γ, Vec d))
    (hχ : ∀ y ∈ ball (0 : Vec n) τ, ∀ θ, ((χ y).val θ).val = φ y θ)
    (g : ℝ → Vec n → Point n → Vec d × B)
    (w : ℝ → Vec n → Point n → C(Γ, Vec d))
    (hg : ∀ y ∈ ball (0 : Vec n) τ, ∀ ρ, 0 < ρ → ρ < τ/16 →
      ContDiffOn ℝ ∞ (g ρ y) (unitAnnulusNormalizedBase n))
    (hcmp : ∀ y ∈ ball (0 : Vec n) τ, ∀ ρ, 0 < ρ → ρ < τ/16 →
      WeightedNormalizedSliceBounds (fun e => (fderiv ℝ Φ y e.2 + e.1 • a y, b y))
        (g ρ y) (fun e => e.1 • φ y) (w ρ y) 0 ((C * ε) * ρ ^ σ))
    (hsob : ∀ y ∈ ball (0 : Vec n) τ, ∀ ρ, 0 < ρ → ρ < τ/16 →
      PhysicalAnnularAngularSobolevBound A hsphere s (annularPhysicalHeightQuotient y ρ (w ρ y))
        (φ y) y ρ ((Cs * ε) * ρ ^ σ))
    (hOverlap : ∀ y ∈ ball (0 : Vec n) τ, ∀ z ∈ ball (0 : Vec n) τ, ∀ ρ, 0 < ρ → ρ < τ/16 →
      let c : Point n := (ρ, y)
      let c' : Point n := (ρ, z)
      let I := physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c'
      EqOn (physicalAnnularGauge c (Φ y) (g ρ y)) (physicalAnnularGauge c' (Φ z) (g ρ z)) I ∧
      EqOn (physicalAnnularHeight c (w ρ y)) (physicalAnnularHeight c' (w ρ z)) I) :
    ∀ y ∈ ball (0 : Vec n) τ, ∀ z ∈ ball (0 : Vec n) τ,
      ‖a y - a z‖ ≤ (1026 * (C * ε)) * dist y z ^ σ ∧
      ‖b y - b z‖ ≤ (1026 * (C * ε)) * dist y z ^ σ ∧
      ‖smoothLinkSobolev A hsphere (s+2) (χ y) - smoothLinkSobolev A hsphere (s+2) (χ z)‖ ≤
        (1026 * (Cs * ε)) * dist y z ^ σ := by
  have hnear (y : Vec n) (hy : y ∈ ball (0 : Vec n) τ)
      (z : Vec n) (hz : z ∈ ball (0 : Vec n) τ) (hd : dist y z < τ/256) :
      ‖a y - a z‖ ≤ (2 * (C * ε)) * (16 * dist y z) ^ σ ∧
      ‖b y - b z‖ ≤ (2 * (C * ε)) * (16 * dist y z) ^ σ ∧
      ‖smoothLinkSobolev A hsphere (s+2) (χ y) - smoothLinkSobolev A hsphere (s+2) (χ z)‖ ≤
        (2 * (Cs * ε)) * (16 * dist y z) ^ σ := by
    by_cases hEq : y = z
    · subst z
      simp only [sub_self, norm_zero]
      exact ⟨by positivity, by positivity, by positivity⟩
    let ρ := 16 * dist y z
    have hρ : 0 < ρ := mul_pos (by norm_num) (dist_pos.mpr hEq)
    have hρτ : ρ < τ/16 := by dsimp [ρ]; linarith only [hd]
    have hdρ : dist y z < ρ/8 := by
      dsimp [ρ]
      linarith only [dist_pos.mpr hEq]
    let c : Point n := (ρ, y)
    let c' : Point n := (ρ, z)
    let p : Point n := (ρ, z)
    have hp : p ∈ physicalAnnularBaseBall c ∩ physicalAnnularBaseBall c' :=
      mem_sameRadius_physicalAnnularBaseBall_inter hρ hdρ
    obtain ⟨e, he, hpe⟩ := normalizedPoint_of_mem_physicalBall hρ hp.1
    obtain ⟨e', he', hpe'⟩ := normalizedPoint_of_mem_physicalBall hρ hp.2
    have hr : e.1 = 1 := by
      have hr' := congrArg Prod.fst hpe
      change ρ = ρ * e.1 at hr'
      exact mul_left_cancel₀ hρ.ne' (by simpa only [mul_one] using hr'.symm)
    have hr' : e'.1 = 1 := by
      have hr'' := congrArg Prod.fst hpe'
      change ρ = ρ * e'.1 at hr''
      exact mul_left_cancel₀ hρ.ne' (by simpa only [mul_one] using hr''.symm)
    obtain ⟨hG, hW⟩ := hOverlap y hy z hz ρ hρ hρτ
    have hg_eq : (g ρ y e).2 = (g ρ z e').2 := by
      have h := hG hp
      rw [hpe, physicalAnnularGauge_spineRescale hρ.ne', ← hpe, hpe',
        physicalAnnularGauge_spineRescale hρ.ne'] at h
      have hsnd := congrArg (Prod.snd : Vec d × B → B) h
      exact hsnd
    have hw_eq : w ρ y e = w ρ z e' := by
      have h := hW hp
      rw [hpe, physicalAnnularHeight_spineRescale hρ.ne', ← hpe, hpe',
        physicalAnnularHeight_spineRescale hρ.ne'] at h
      exact (smul_right_inj hρ.ne').mp h
    have hSmooth (y : Vec n) (hy : y ∈ ball 0 τ) (q : Point n)
        (hq : q ∈ ball ((1, 0) : Point n) (1/8)) : ContDiffAt ℝ ∞ (g ρ y) q :=
      (hg y hy ρ hρ hρτ).contDiffAt ((isOpen_Ioo.prod isOpen_ball).mem_nhds
        (closedBall_subset_unitAnnulusNormalizedBase n (ball_subset_closedBall hq)))
    have ha := frozenCenter_le_of_common_annularGauge hρ hρ he he' hpe hpe'
      (hSmooth y hy e he) (hSmooth z hz e' he') hG
      (hcmp y hy ρ hρ hρτ) (hcmp z hz ρ hρ hρτ)
    have hb := (frozenHeight_label_le_of_common_annularValues he he' hr hr' hw_eq hg_eq
      (hcmp y hy ρ hρ hρτ) (hcmp z hz ρ hρ hρτ)).2
    have hquot : annularPhysicalHeightQuotient y ρ (w ρ y) p =
        annularPhysicalHeightQuotient z ρ (w ρ z) p := by
      rw [← physicalAnnularHeight_div_radius (c := c), ← physicalAnnularHeight_div_radius (c := c'), hW hp]
    have hnonneg : 0 ≤ (Cs * ε) * ρ ^ σ :=
      mul_nonneg (mul_nonneg hCs hε) (Real.rpow_nonneg hρ.le _)
    have hSob := frozenSobolevHeight_le_of_common_physicalHeight
      (hsphere := hsphere) (s := s) (c := c) (c' := c') (p := p)
      (χ := χ y) (χ' := χ z) (φ := φ y) (φ' := φ z)
      hnonneg hnonneg (hχ y hy) (hχ z hz) (hsob y hy ρ hρ hρτ) (hsob z hz ρ hρ hρτ) hp hquot
    simpa only [two_mul, add_mul, ρ] using And.intro ha (And.intro hb hSob)
  intro y hy z hz
  have ha := frozen_holder_on_ball_of_near (f := a) hτ hσ (show 0 ≤ 2 * (C * ε) by positivity)
    (fun y hy z hz h => (hnear y hy z hz h).1) y hy z hz
  have hb := frozen_holder_on_ball_of_near (f := b) hτ hσ (show 0 ≤ 2 * (C * ε) by positivity)
    (fun y hy z hz h => (hnear y hy z hz h).2.1) y hy z hz
  have hSob := frozen_holder_on_ball_of_near
    (f := fun y => smoothLinkSobolev A hsphere (s+2) (χ y)) hτ hσ (show 0 ≤ 2 * (Cs * ε) by positivity)
    (fun y hy z hz h => (hnear y hy z hz h).2.2) y hy z hz
  simpa only [← mul_assoc, show (513 : ℝ) * 2 = 1026 by norm_num] using
    And.intro ha (And.intro hb hSob)

end Schauder.Analyticity
