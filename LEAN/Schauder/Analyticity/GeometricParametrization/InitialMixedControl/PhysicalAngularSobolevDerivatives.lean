import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.PhysicalAngularSobolevDifferentiability
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceInitialHolderLocalization

/-! # Intrinsic derivatives of the angular Sobolev section on physical annuli -/

namespace Schauder.Analyticity

open Filter Set Metric
open scoped ContDiff Topology ENNReal NNReal

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

noncomputable section

/-- The value in the angular Sobolev space of the physical divided height. -/
def physicalAngularSobolevSection (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (s : ℕ) (q : Point n → C(Γ,Vec d)) (p : Point n) : LinkSobolev A s :=
  physicalAngularSobolevJet A hsphere s 0 q p 0

/-- Realization of the higher-order tensor identifies its restriction with
the canonical tensor at every lower angular Sobolev order. -/
theorem RealizesPhysicalAngularJet.lower_eq {s t j : ℕ} (hst : t ≤ s)
    {q : Point n → C(Γ,Vec d)} {p : Point n} {T : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : RealizesPhysicalAngularJet A hsphere s j q p T) :
    (lowerLinkSobolevCLM A hst).compContinuousMultilinearMap T =
      physicalAngularSobolevJet A hsphere t j q p :=
  (hT.lower hst).eq_physicalAngularSobolevJet

private theorem contDiffOn_of_continuous_multilinear_jets
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : ℕ} {U : Set X} (hU : IsOpen U) (F : X → E) (V : (j : ℕ) → X → X [×j]→L[ℝ] E)
    (h0 : ∀ x ∈ U, ∀ e, V 0 x e = F x) (hC : ∀ j ≤ m, ContinuousOn (V j) U)
    (hStep : ∀ j < m, ∀ x ∈ U, HasFDerivAt (V j) (V (j+1) x).curryLeft x) :
    ContDiffOn ℝ m F U ∧ ∀ j ≤ m, EqOn (iteratedFDeriv ℝ j F) (V j) U := by
  have hEq (j : ℕ) (hj : j ≤ m) : EqOn (iteratedFDeriv ℝ j F) (V j) U := by
    induction j with
    | zero =>
      intro x hx
      apply ContinuousMultilinearMap.ext
      intro e
      rw [iteratedFDeriv_zero_apply, h0 x hx e]
    | succ j ih =>
      intro x hx
      have hNear : iteratedFDeriv ℝ j F =ᶠ[𝓝 x] V j := by
        filter_upwards [hU.mem_nhds hx] with y hy using ih (Nat.le_of_succ_le hj) hy
      have hD := (hStep j hj x hx).congr_of_eventuallyEq hNear
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, hD.fderiv]
      exact (continuousMultilinearCurryLeftEquiv ℝ _ _).symm_apply_apply (V (j+1) x)
  refine ⟨(contDiffOn_nat_iff_continuousOn_differentiableOn hU.uniqueDiffOn).2 ⟨?_,?_⟩,hEq⟩
  · intro j hj
    exact (hC j hj).congr fun x hx => (iteratedFDerivWithin_of_isOpen _ hU hx).trans (hEq j hj hx)
  · intro j hj x hx
    have hNear : iteratedFDerivWithin ℝ j F U =ᶠ[𝓝 x] V j := by
      filter_upwards [hU.mem_nhds hx] with y hy
      rw [iteratedFDerivWithin_of_isOpen _ hU hy]
      exact hEq j hj.le hy
    exact ((hStep j hj x hx).congr_of_eventuallyEq hNear).differentiableAt.differentiableWithinAt

/-- On an open set with continuous realized angular tensors, the divided
height is differentiable to the indicated order in the angular Sobolev norm.
The radial weights recover precisely the canonical angular tensors. -/
theorem contDiffOn_physicalAngularSobolevSection [CompactSpace Γ]
    {s m : ℕ} {U : Set (Point n)} (hU : IsOpen U) (hr : ∀ p ∈ U, p.1 ≠ 0)
    {q : Point n → C(Γ,Vec d)} (hq : ContDiffOn ℝ ∞ q U)
    (hJ : ∀ j ≤ m, ∀ p ∈ U, RealizesPhysicalAngularJet A hsphere s j q p
      (physicalAngularSobolevJet A hsphere s j q p))
    (hC : ∀ j ≤ m, ContinuousOn (physicalAngularSobolevJet A hsphere s j q) U) :
    ContDiffOn ℝ m (physicalAngularSobolevSection A hsphere s q) U ∧
      ∀ j ≤ m, ∀ p ∈ U, p.1^j • iteratedFDeriv ℝ j (physicalAngularSobolevSection A hsphere s q) p =
        physicalAngularSobolevJet A hsphere s j q p := by
  let F := physicalAngularSobolevSection A hsphere s q
  let V (j : ℕ) (p : Point n) := (p.1^j)⁻¹ • physicalAngularSobolevJet A hsphere s j q p
  have hStep (j : ℕ) (hj : j < m) (x : Point n) (hx : x ∈ U) :
      HasFDerivAt (V j) (V (j+1) x).curryLeft x :=
    hasFDerivAt_unweightedPhysicalAngularSobolevJet hU hr hq (hJ j hj.le)
      (hJ (j+1) hj) (hC (j+1) hj) hx
  have h0 (x : Point n) (_ : x ∈ U) (e : Fin 0 → Point n) : V 0 x e = F x := by
    have he : e = 0 := Subsingleton.elim _ _
    simp only [V, F, physicalAngularSobolevSection, pow_zero, inv_one, one_smul, he]
  have hc (j : ℕ) (hj : j ≤ m) : ContinuousOn (V j) U :=
    ((continuous_fst.pow j).continuousOn.inv₀ (fun p hp => pow_ne_zero _ (hr p hp))).smul (hC j hj)
  obtain ⟨hF, hEq⟩ := contDiffOn_of_continuous_multilinear_jets hU F V h0 hc hStep
  refine ⟨hF,fun j hj x hx => ?_⟩
  change x.1^j • iteratedFDeriv ℝ j F x = _
  rw [hEq j hj hx]
  exact smul_inv_smul₀ (pow_ne_zero _ (hr x hx)) _

/-- On a positive-radius ball the first Hölder seminorm of a difference from
a fixed frozen value controls the ordinary Lipschitz constant. -/
theorem continuousOn_of_physicalAnnularHolderNorm_one
    {E : Type*} [NormedAddCommGroup E] {c : Point n} (hc : 0 < c.1) {F : Point n → E} {Z : E} {K : ℝ}
    (h : physicalAnnularHolderNorm c.2 c.1 1 (fun p => F p - Z) ≤ ENNReal.ofReal K) :
    ContinuousOn F (physicalAnnularBaseBall c) := by
  let B := max K 0
  have hB : 0 ≤ B := le_max_right _ _
  let D : ℝ≥0 := ⟨2 * (B / c.1), mul_nonneg zero_le_two (div_nonneg hB hc.le)⟩
  have hnorm := (cylScaledHolderOn_le_physicalAnnularHolderNorm 1 (fun x => F x-Z) c hc.le).trans
    (h.trans (ENNReal.ofReal_le_ofReal (show K ≤ B from le_max_left _ _)))
  apply LipschitzOnWith.continuousOn (K := D)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hb := norm_sub_le_of_cylScaledHolderOn_le hc hB hnorm hx hy
  simp only [NNReal.coe_one, Real.rpow_one, sub_sub_sub_cancel_right] at hb
  rw [dist_eq_norm (F x)]
  have hj : jointDist x y ≤ dist x y + dist x y := by
    unfold jointDist
    rw [← Real.dist_eq, ← dist_eq_norm, Prod.dist_eq]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc
    ‖F x-F y‖ ≤ (B/c.1) * jointDist x y := hb
    _ ≤ (B/c.1) * (dist x y + dist x y) := mul_le_mul_of_nonneg_left hj (div_nonneg hB hc.le)
    _ = D * dist x y := by change _ = (2*(B/c.1))*dist x y; ring

/-- One annular estimate gives two actual derivatives in the angular Sobolev
space of its lowest order. Its order-zero and first-order bounds live in the
higher spaces; bounded restriction identifies their tensors in the common space. -/
theorem PhysicalAnnularAngularSobolevBound.physicalAngularSobolevSection [CompactSpace Γ]
    {s : ℕ} {q : Point n → C(Γ,Vec d)} {φ : C(Γ,Vec d)} {c : Point n} {K : ℝ}
    (h : PhysicalAnnularAngularSobolevBound A hsphere s q φ c.2 c.1 K)
    (hc : 0 < c.1) (χ : SmoothNormalSection A) (hχ : ∀ θ, (χ.val θ).val = φ θ)
    (hq : ContDiffOn ℝ ∞ q (physicalAnnularBaseBall c)) :
    ContDiffOn ℝ 2 (physicalAngularSobolevSection A hsphere s q) (physicalAnnularBaseBall c) ∧
      ∀ j ≤ 2, ∀ p ∈ physicalAnnularBaseBall c,
        p.1^j • iteratedFDeriv ℝ j (physicalAngularSobolevSection A hsphere s q) p =
          physicalAngularSobolevJet A hsphere s j q p := by
  have hpQ (p) (hp : p ∈ physicalAnnularBaseBall c) (θ : Γ) : ContDiffAt ℝ ∞ (fun x => q x θ) p :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ, Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp p
      (hq.contDiffAt (isOpen_ball.mem_nhds hp))
  have hboth (j : ℕ) (hj : j ≤ 2) :
      (∀ p ∈ physicalAnnularBaseBall c, RealizesPhysicalAngularJet A hsphere s j q p
        (physicalAngularSobolevJet A hsphere s j q p)) ∧
      ContinuousOn (physicalAngularSobolevJet A hsphere s j q) (physicalAnnularBaseBall c) := by
    obtain ⟨hrep,hb⟩ := h.canonical χ hχ hpQ j hj
    have hst : s ≤ s+2-j := by omega
    let L := ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin j => Point n) _ _
      (lowerLinkSobolevCLM A hst)
    have heq : EqOn (fun p => L (physicalAngularSobolevJet A hsphere (s+2-j) j q p))
        (physicalAngularSobolevJet A hsphere s j q) (physicalAnnularBaseBall c) :=
      fun _ hp => (hrep _ hp).lower_eq hst
    refine ⟨fun p hp => ?_,?_⟩
    · rw [← heq hp]
      exact (hrep p hp).lower hst
    · exact (L.continuous.comp_continuousOn
        (continuousOn_of_physicalAnnularHolderNorm_one hc (hb 1 zero_le_one le_rfl).1)).congr (fun _ hp => (heq hp).symm)
  exact contDiffOn_physicalAngularSobolevSection isOpen_ball
    (fun _ hp => (radial_pos_of_mem_physicalAnnularBaseBall hc hp).ne') hq
    (fun j hj => (hboth j hj).1) (fun j hj => (hboth j hj).2)

end

end Schauder.Analyticity
