import Schauder.Estimates.Superlinear.Spectral.SuperlinearPointSpectralEstimate
import Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

/-! The five lifting terms and their limiting values at the spine. -/

namespace Schauder

open Metric Set
open scoped ContDiff NNReal

noncomputable section

/-- Coordinate components of the five weighted spectral arrays. -/
inductive SuperlinearSpineComponent (n : ℕ)
  | value
  | angular
  | gradient (i : Fin (n + 1))
  | angularGradient (i : Fin (n + 1))
  | hessian (i j : Fin (n + 1))
  deriving Fintype

variable {n : ℕ}

def SuperlinearSpineComponent.term : SuperlinearSpineComponent n → SuperlinearResolventTerm (Point n)
  | .value => .value
  | .angular => .angular
  | .gradient i => .deriv (coordDir n i)
  | .angularGradient i => .angularDeriv (coordDir n i)
  | .hessian i j => .second (coordDir n i) (coordDir n j)

def superlinearSpectralLiftValue {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (G : Vec n → CountableAngularModes)
    (term : SuperlinearSpineComponent n) (p : Point n) : CountableAngularModes :=
  let S := traceMollify (standardTraceBump n) G
  let qLift := fun x => -superlinearAngularInverse hgap eigen heigen (S x)
  match term with
  | .value => qLift p
  | .angular => -S p
  | .gradient i => rCylGradient qLift p i
  | .angularGradient i => superlinearTraceLiftMixedGradient hgap eigen heigen G p i
  | .hessian i j => rSqCylHessian qLift p i j

/-- Values at the spine of the weighted spectral arrays. -/
def superlinearSpectralSpineValue {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) (G : Vec n → CountableAngularModes)
    (term : SuperlinearSpineComponent n) (y : Vec n) : CountableAngularModes :=
  match term with
  | .value => -superlinearAngularInverse hgap eigen heigen (G y)
  | .angular => -G y
  | _ => 0

theorem continuous_superlinearSpectralSpineValue {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) {G : Vec n → CountableAngularModes}
    (hG : Continuous G) (term : SuperlinearSpineComponent n) :
    Continuous (superlinearSpectralSpineValue hgap eigen heigen G term) := by
  cases term
  · exact ((superlinearAngularInverse hgap eigen heigen).continuous.comp hG).neg
  · exact hG.neg
  · exact continuous_const
  · exact continuous_const
  · exact continuous_const

theorem superlinearSpectralLiftValue_coeff {gap : ℝ} (hgap : 0 < gap) (eigen : ℕ → ℝ)
    (heigen : ∀ i, gap ≤ eigen i) {α H : ℝ≥0} (hα : 0 < α)
    {G : Vec n → CountableAngularModes} (hG : HolderWith H α G)
    (term : SuperlinearSpineComponent n) {p : Point n} (hp : p ∈ cylinder n 1) (i : ℕ) :
    let S := traceMollify (standardTraceBump n) G
    let qLift := fun x => -superlinearAngularInverse hgap eigen heigen (S x)
    superlinearSpectralLiftValue hgap eigen heigen G term p i =
      superlinearPointSpectralTerm term.term eigen qLift p i := by
  intro S qLift
  obtain ⟨_, _, hmixed⟩ := superlinearTraceLift_jet_identities hgap eigen heigen hα hG
  cases term with
  | value => rfl
  | angular =>
    exact (superlinearAngularInverse_eq_iff hgap eigen heigen).mp
      (map_neg (superlinearAngularInverse hgap eigen heigen) (S p)) i
  | gradient j =>
    change (p.1 • dirDeriv (coordDir n j) qLift p) i = (p.1 : ℂ) * dirDeriv (coordDir n j) qLift p i
    simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]
  | angularGradient j =>
    have h := hmixed p hp j i
    change superlinearTraceLiftMixedGradient hgap eigen heigen G p j i =
      ((√(eigen i) : ℝ) : ℂ) * ((p.1 • dirDeriv (coordDir n j) qLift p) i) at h
    change superlinearTraceLiftMixedGradient hgap eigen heigen G p j i = (p.1 : ℂ) * _ * _
    rw [h]
    simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]
    ring
  | hessian j l =>
    change (p.1 • (p.1 • dirDeriv (coordDir n j) (dirDeriv (coordDir n l) qLift) p)) i = _
    rw [smul_smul, ← pow_two]
    change (p.1 ^ 2 • dirDeriv (coordDir n j) (dirDeriv (coordDir n l) qLift) p) i =
      ((p.1 ^ 2 : ℝ) : ℂ) * dirDeriv (coordDir n j) (dirDeriv (coordDir n l) qLift) p i
    simp only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul]

/-- The coefficient expressions are linear in the section at a smooth point. -/
theorem superlinearPointSpectralTerm_sub (term : SuperlinearResolventTerm (Point n))
    (eigen : ℕ → ℝ) {q z : Point n → CountableAngularModes} {p : Point n}
    (hq : ContDiffAt ℝ 2 q p) (hz : ContDiffAt ℝ 2 z p) (i : ℕ) :
    superlinearPointSpectralTerm term eigen (q - z) p i =
      superlinearPointSpectralTerm term eigen q p i - superlinearPointSpectralTerm term eigen z p i := by
  cases term <;> simp only [superlinearPointSpectralTerm,
    dirDeriv_sub_of_differentiableAt _ (hq.differentiableAt (by norm_num)) (hz.differentiableAt (by norm_num)),
    dirDeriv_dirDeriv_sub_of_contDiffAt _ _ hq hz, Pi.sub_apply, lp.coeFn_sub, mul_sub]

set_option maxHeartbeats 700000 in
/-- The lifted values have uniform Hölder control and the prescribed radial
trace rates, with constants independent of the individual eigenvalues. -/
theorem exists_superlinearSpectralLiftValue_bounds (n : ℕ) {gap : ℝ} (hgap : 0 < gap) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (eigen : ℕ → ℝ) (heigen : ∀ i, gap ≤ eigen i)
      {α H : ℝ≥0} (hα : 0 < α) {G : Vec n → CountableAngularModes}, HolderWith H α G →
      let S := traceMollify (standardTraceBump n) G
      (∀ p ∈ cylinder n 1, ‖S p‖ ≤ 2 * (H : ℝ)) →
      (∀ p ∈ cylinder n 1, ‖S p - G p.2‖ ≤ (H : ℝ) * p.1 ^ (α : ℝ)) →
      (∀ p q, ‖S p - S q‖ ≤ (H : ℝ) * jointDist p q ^ (α : ℝ)) →
      ∀ term : SuperlinearSpineComponent n,
        let L := superlinearSpectralLiftValue hgap eigen heigen G term
        let l := superlinearSpectralSpineValue hgap eigen heigen G term
        (∀ p ∈ cylinder n 1, ‖L p‖ ≤ C * H) ∧
        (∀ p ∈ cylinder n 1, ‖L p - l p.2‖ ≤ C * H * p.1 ^ (α : ℝ)) ∧
        (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
          ‖L p - L q‖ ≤ C * H * jointDist p q ^ (α : ℝ)) := by
  obtain ⟨D, hD, hJets⟩ := exists_superlinearTraceLift_weighted_jet_bounds n hgap
  let C := 2 + 2 * gap⁻¹ + D
  have hgapInv : 0 ≤ gap⁻¹ := inv_nonneg.mpr hgap.le
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hC₂ : 2 ≤ C := by dsimp only [C]; linarith
  have hCinv : 2 * gap⁻¹ ≤ C := by dsimp only [C]; linarith
  have hCD : D ≤ C := by dsimp only [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro eigen heigen α H hα G hG S hS hApprox hHold j L l
  let A := superlinearAngularInverse hgap eigen heigen
  let qLift := fun p => -A (S p)
  let mixed := superlinearTraceLiftMixedGradient hgap eigen heigen G
  have hA (u : CountableAngularModes) : ‖A u‖ ≤ gap⁻¹ * ‖u‖ :=
    (A.le_opNorm u).trans (mul_le_mul_of_nonneg_right
      (norm_superlinearAngularInverse_le hgap eigen heigen) (norm_nonneg u))
  have hSub (u v : CountableAngularModes) :
      ‖-A u - -A v‖ ≤ gap⁻¹ * ‖u - v‖ := by
    have he : -A u - -A v = -A (u - v) := by rw [map_sub]; abel
    rw [he, norm_neg]
    exact hA _
  have hOne (p : Point n) (hp : p ∈ cylinder n 1) : p.1 ^ (α : ℝ) ≤ 1 :=
    Real.rpow_le_one hp.1.1.le hp.1.2.le α.coe_nonneg
  have hcompare {a t : ℝ} (ha : a ≤ C) (ht : 0 ≤ t) :
      a * H * t ≤ C * H * t :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha H.coe_nonneg) ht
  have holder_bounds (T : Point n → CountableAngularModes)
      (hs : ∀ p ∈ cylinder n 1, ‖T p‖ ≤ D * H * p.1 ^ (α : ℝ))
      (hh : ∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1, ‖T p - T q‖ ≤ D * H * jointDist p q ^ (α : ℝ)) :
      (∀ p ∈ cylinder n 1, ‖T p‖ ≤ C * H) ∧
      (∀ p ∈ cylinder n 1, ‖T p - 0‖ ≤ C * H * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1, ‖T p - T q‖ ≤ C * H * jointDist p q ^ (α : ℝ)) := by
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      exact (hs p hp).trans (((mul_le_mul_of_nonneg_left (hOne p hp)
        (mul_nonneg hD H.coe_nonneg)).trans_eq (mul_one _)).trans
        (mul_le_mul_of_nonneg_right hCD H.coe_nonneg))
    · intro p hp
      rw [sub_zero]
      exact (hs p hp).trans (hcompare hCD (Real.rpow_nonneg hp.1.1.le _))
    · intro p hp q hq
      exact (hh p hp q hq).trans (hcompare hCD (Real.rpow_nonneg (by unfold jointDist; positivity) _))
  obtain ⟨hsize, hinc⟩ := hJets eigen heigen hα hG
  cases j with
  | value =>
    change (∀ p ∈ cylinder n 1, ‖-A (S p)‖ ≤ C * H) ∧
      (∀ p ∈ cylinder n 1, ‖-A (S p) - -A (G p.2)‖ ≤ C * H * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
        ‖-A (S p) - -A (S q)‖ ≤ C * H * jointDist p q ^ (α : ℝ))
    have hle : gap⁻¹ ≤ C := by linarith only [hCinv, hgapInv]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [norm_neg]
      calc
        _ ≤ gap⁻¹ * ‖S p‖ := hA _
        _ ≤ gap⁻¹ * (2 * H) := mul_le_mul_of_nonneg_left (hS p hp) hgapInv
        _ = (2 * gap⁻¹) * H := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hCinv H.coe_nonneg
    · intro p hp
      calc
        _ ≤ gap⁻¹ * ‖S p - G p.2‖ := hSub _ _
        _ ≤ gap⁻¹ * (H * p.1 ^ (α : ℝ)) := mul_le_mul_of_nonneg_left (hApprox p hp) hgapInv
        _ = _ := by rw [← mul_assoc]
        _ ≤ _ := hcompare hle (Real.rpow_nonneg hp.1.1.le _)
    · intro p hp q hq
      calc
        _ ≤ gap⁻¹ * ‖S p - S q‖ := hSub _ _
        _ ≤ gap⁻¹ * (H * jointDist p q ^ (α : ℝ)) := mul_le_mul_of_nonneg_left (hHold p q) hgapInv
        _ = _ := by rw [← mul_assoc]
        _ ≤ _ := hcompare hle (Real.rpow_nonneg (by unfold jointDist; positivity) _)
  | angular =>
    change (∀ p ∈ cylinder n 1, ‖-S p‖ ≤ C * H) ∧
      (∀ p ∈ cylinder n 1, ‖-S p - -G p.2‖ ≤ C * H * p.1 ^ (α : ℝ)) ∧
      (∀ p ∈ cylinder n 1, ∀ q ∈ cylinder n 1,
        ‖-S p - -S q‖ ≤ C * H * jointDist p q ^ (α : ℝ))
    have hle : 1 ≤ C := by linarith only [hC₂]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      rw [norm_neg]
      exact (hS p hp).trans (mul_le_mul_of_nonneg_right hC₂ H.coe_nonneg)
    · intro p hp
      rw [neg_sub_neg, norm_sub_rev]
      have hb := hcompare hle (Real.rpow_nonneg hp.1.1.le (α : ℝ))
      exact (hApprox p hp).trans (by simpa only [one_mul] using hb)
    · intro p hp q hq
      rw [neg_sub_neg, norm_sub_rev]
      have hd : 0 ≤ jointDist p q := by unfold jointDist; positivity
      have hb := hcompare hle (Real.rpow_nonneg hd (α : ℝ))
      exact (hHold p q).trans (by simpa only [one_mul] using hb)
  | gradient i =>
    apply holder_bounds (fun p => rCylGradient qLift p i)
    · intro p hp
      refine (PiLp.norm_apply_le _ _).trans ?_
      linarith only [hsize p hp, norm_nonneg (mixed p), norm_nonneg (rSqCylHessian qLift p)]
    · intro p hp q hq
      refine (PiLp.norm_apply_le (rCylGradient qLift p - rCylGradient qLift q) i).trans ?_
      linarith only [hinc p hp q hq, norm_nonneg (mixed p - mixed q),
        norm_nonneg (rSqCylHessian qLift p - rSqCylHessian qLift q)]
  | angularGradient i =>
    apply holder_bounds (fun p => mixed p i)
    · intro p hp
      refine (PiLp.norm_apply_le _ _).trans ?_
      linarith only [hsize p hp, norm_nonneg (rCylGradient qLift p), norm_nonneg (rSqCylHessian qLift p)]
    · intro p hp q hq
      refine (PiLp.norm_apply_le (mixed p - mixed q) i).trans ?_
      linarith only [hinc p hp q hq, norm_nonneg (rCylGradient qLift p - rCylGradient qLift q),
        norm_nonneg (rSqCylHessian qLift p - rSqCylHessian qLift q)]
  | hessian i j =>
    apply holder_bounds (fun p => rSqCylHessian qLift p i j)
    · intro p hp
      refine ((PiLp.norm_apply_le (rSqCylHessian qLift p i) j).trans
        (PiLp.norm_apply_le (rSqCylHessian qLift p) i)).trans ?_
      linarith only [hsize p hp, norm_nonneg (rCylGradient qLift p), norm_nonneg (mixed p)]
    · intro p hp q hq
      let V := rSqCylHessian qLift p - rSqCylHessian qLift q
      refine ((PiLp.norm_apply_le (V i) j).trans (PiLp.norm_apply_le V i)).trans ?_
      linarith only [hinc p hp q hq, norm_nonneg (rCylGradient qLift p - rCylGradient qLift q),
        norm_nonneg (mixed p - mixed q)]

end

end Schauder
