import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialMixedNormPhysical
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationOperators
import Schauder.Estimates.FixedDomain.Minimal.MinimalRadialProduct
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorDerivative
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric

/-! # Exact angular Hessians for the canonical normalized jets -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d n s : ℕ} {Γ : Set (Vec d)}

/-- The angular–angular tensor chosen in the conical block construction.
Its metric term uses the value and the radial entry of the normalized gradient. -/
noncomputable def canonicalHighAngularHessian (A : LinkAtlas l Γ)
    (hsphere : ∀ a : Γ, ‖a.val‖ = 1)
    (q : Point n → LinkSobolev A s) (Q : Point n → LinkSobolev A (s + 2))
    (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    (p : Point n) : LinkTensorSobolev A 2 s :=
  linkTensorDerivativeCLM A hsphere 2 s (Q p) +
    metricLinkTensorCLM A hsphere s
      (q p + lowerLinkSobolevCLM A (Nat.le_succ s) (G p 0))

/-- The normalized radial entry in the selected angular tensor is the
physical radial derivative of the height. This identifies the entire tensor jet. -/
theorem canonicalHighAngularHessian_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ a : Γ, ‖a.val‖ = 1)
    {z q : Point n → LinkSobolev A s} (Q : Point n → LinkSobolev A (s + 2))
    (G : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A (s + 1)))
    {D : Set (Point n)} (hD : IsOpen D) (hq : ContDiffOn ℝ 2 q D)
    (hz : EqOn z (fun p => p.1 • q p) D) {p : Point n} (hp : p ∈ D)
    (hG : agrees_array_at_lower_order A (Nat.le_succ s) (G p) (rCylGradient q p)) :
    canonicalHighAngularHessian A hsphere q Q G p =
      linkTensorDerivativeCLM A hsphere 2 s (Q p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) z p) := by
  have hG₀ : lowerLinkSobolevCLM A (Nat.le_succ s) (G p 0) = rCylGradient q p 0 :=
    (agrees_at_lower_order_iff A _ _ _).mp (hG 0)
  have hGrad := (cylinder_jets_eq_of_radial_smul hD hq hz hp).1
  have hr := congrArg (fun u : PiLp 2 (fun _ : Fin (n + 1) => LinkSobolev A s) => u 0) hGrad
  simp only [PiLp.add_apply, radialArrayCLM_apply] at hr
  change dirDeriv (radialDir n) z p = rCylGradient q p 0 + q p at hr
  have hArg : q p + lowerLinkSobolevCLM A (Nat.le_succ s) (G p 0) =
      dirDeriv (radialDir n) z p := by
    rw [hG₀, hr, add_comm]
  simp only [canonicalHighAngularHessian, hArg]

/-- The normalized height has no amplitude factor under spine dilation.
The radial derivative of the amplitude-rescaled height also pulls back
without a factor, preserving the exact angular Hessian identity. -/
theorem exactHighAngularHessian_spineRescale (A : LinkAtlas l Γ)
    (hsphere : ∀ a : Γ, ‖a.val‖ = 1)
    (y₀ : Vec n) {ρ r R : ℝ} (hρ : 0 < ρ) (hfit : ‖y₀‖ + ρ * r ≤ R)
    {z : Point n → LinkSobolev A s} {Q : Point n → LinkSobolev A (s + 2)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hz : ContDiffOn ℝ 1 z (cylinder n R))
    (hLower : ∀ p ∈ cylinder n R,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q p) = p.1⁻¹ • z p)
    (hH : ∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
      metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) z p)) :
    let T := spineRescale y₀ ρ
    let Z := fun p => ρ⁻¹ • z (T p)
    ∀ p ∈ cylinder n r,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q (T p)) = p.1⁻¹ • Z p ∧
      H (T p) = linkTensorDerivativeCLM A hsphere 2 s (Q (T p)) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Z p) := by
  intro T Z p hp
  have hpT : T p ∈ cylinder n R := mapsTo_spineRescale_cylinder y₀ hρ hfit hp
  have hopen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hzAt : DifferentiableAt ℝ z (T p) :=
    (hz.contDiffAt (hopen.mem_nhds hpT)).differentiableAt one_ne_zero
  have hRad : dirDeriv (radialDir n) Z p = dirDeriv (radialDir n) z (T p) := by
    have h := dirDeriv_spineRescale_smul y₀ ρ ρ⁻¹ (p := p) hzAt (radialDir n)
    simpa only [inv_mul_cancel₀ hρ.ne', one_smul] using h
  constructor
  · rw [hLower (T p) hpT]
    change (ρ * p.1)⁻¹ • z (T p) = p.1⁻¹ • ρ⁻¹ • z (T p)
    rw [mul_inv_rev, smul_smul]
  · rw [hH (T p) hpT, hRad]

variable {k : ℕ} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
variable {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- The actual canonical Sobolev value and first-coordinate array of the
physical divided height give the exact angular Hessian on the unit cylinder. -/
theorem SimonPhysicalSlice.canonicalHighAngularHessian_unit_eq
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)
    (hτ : 0 < τ) (s : ℕ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ) :
    let ρ := τ / 16
    let T := spineRescale (0 : Vec n) ρ
    let z := P.sobolevHeight s
    let W := fun p : Point n => p.1⁻¹ • z p
    let Q := fun p =>
      physicalCoordinateJetZero n _ (physicalAngularSobolevJet A hsphere (s + 2) 0 P.dividedHeight p)
    let G := fun p =>
      physicalCoordinateJetOne n _ (physicalAngularSobolevJet A hsphere (s + 1) 1 P.dividedHeight p)
    let Z := fun p => ρ⁻¹ • z (T p)
    ∀ p ∈ cylinder n 1,
      lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) (Q (T p)) = p.1⁻¹ • Z p ∧
      canonicalHighAngularHessian A hsphere W Q G (T p) =
        linkTensorDerivativeCLM A hsphere 2 s (Q (T p)) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) Z p) := by
  intro ρ T z W Q G Z
  let D := cylinder n ρ
  obtain ⟨hW, hQ, hG, _⟩ := physicalAngularSobolevCoordinates_of_annular_cover
    (s := s) (q := P.dividedHeight) (c := fun c : SimonAnnularCenter n τ => c.val)
    (fun c => c.property.1.1) (fun c => χ c.spine) (fun c θ => hχ c.spine θ)
    P.dividedHeight_smooth_on_ball (fun c => P.angular_estimate c s)
    (cylinder_subset_simonAnnularBaseBalls hτ)
  have hW' : ContDiffOn ℝ 2 W D := hW
  have hZeq : EqOn z (fun p => p.1 • W p) D := by
    intro p hp
    change z p = p.1 • p.1⁻¹ • z p
    rw [smul_inv_smul₀ hp.1.1.ne']
  have hz : ContDiffOn ℝ 1 z D :=
    (contDiff_fst.contDiffOn.smul (hW'.of_le (by norm_num))).congr hZeq
  have hOpen : IsOpen D := isOpen_Ioo.prod isOpen_ball
  have hρ : 0 < ρ := div_pos hτ (by norm_num)
  have hfit : ‖(0 : Vec n)‖ + ρ * 1 ≤ ρ := by simp
  exact exactHighAngularHessian_spineRescale A hsphere 0 hρ hfit hz
    (fun p hp => (agrees_at_lower_order_iff A _ _ _).mp (hQ p hp))
    (fun p hp => canonicalHighAngularHessian_eq A hsphere Q G hOpen hW' hZeq hp (hG p hp))

end Schauder.Analyticity
