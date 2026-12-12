import Schauder.Geometry.Link.Sobolev.LinkCoherentSmoothSobolevJets
import Schauder.Geometry.Link.Sobolev.LinkSphericalSmoothJetsSpan
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity

/-! Realization of smooth normal sections in the completed Sobolev spaces. -/

namespace Schauder

open MeasureTheory

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The weighted jet of a smooth normal section in `H^s`. -/
noncomputable def smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (u : SmoothNormalSection A) :
    LinkSobolev A s :=
  Classical.choose (exists_coherent_smoothLinkSobolev A hsphere u) s

theorem ae_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℕ} (u : SmoothNormalSection A)
    (t : LinkJetIndex A s) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), ((smoothLinkSobolev A hsphere s u).val t) p =
      weightedJetComponent A u t p :=
  (Classical.choose_spec (exists_coherent_smoothLinkSobolev A hsphere u)).1 s t

theorem lowerLinkSobolevCLM_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r s : ℕ} (h : r ≤ s) (u : SmoothNormalSection A) :
    lowerLinkSobolevCLM A h (smoothLinkSobolev A hsphere s u) =
      smoothLinkSobolev A hsphere r u :=
  (Classical.choose_spec (exists_coherent_smoothLinkSobolev A hsphere u)).2 r s h

theorem lowerLinkJet_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {r s : ℕ} (h : r ≤ s) (u : SmoothNormalSection A) :
    lowerLinkJet A h (smoothLinkSobolev A hsphere s u) =
      (smoothLinkSobolev A hsphere r u).val := by
  rw [← lowerLinkSobolevCLM_val, lowerLinkSobolevCLM_smoothLinkSobolev]

theorem norm_sq_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (u : SmoothNormalSection A) :
    ‖smoothLinkSobolev A hsphere s u‖ ^ 2 = linkSobolevNormSq A s u :=
  norm_sq_smoothLinkJet A u _ (ae_smoothLinkSobolev A hsphere u)

theorem norm_smoothLinkSobolev (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ) (u : SmoothNormalSection A) :
    ‖smoothLinkSobolev A hsphere s u‖ = Real.sqrt (linkSobolevNormSq A s u) := by
  rw [← norm_sq_smoothLinkSobolev A hsphere s u, Real.sqrt_sq (norm_nonneg _)]

theorem smoothLinkSobolev_eq_of_ae (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℕ} (u : SmoothNormalSection A)
    {v : LinkJetL2 A s}
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p) :
    (smoothLinkSobolev A hsphere s u).val = v := by
  ext t
  filter_upwards [ae_smoothLinkSobolev A hsphere u t, hv t] with p h₁ h₂
  exact h₁.trans h₂.symm

theorem smoothLinkSobolev_linear_combination (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (s : ℕ)
    (u v w : SmoothNormalSection A) (a b : ℝ)
    (hw : ∀ θ : Γ, w.val θ = a • u.val θ + b • v.val θ) :
    smoothLinkSobolev A hsphere s w =
      a • smoothLinkSobolev A hsphere s u + b • smoothLinkSobolev A hsphere s v := by
  apply Subtype.ext
  apply smoothLinkSobolev_eq_of_ae
  intro t
  let x := (smoothLinkSobolev A hsphere s u).val t
  let y := (smoothLinkSobolev A hsphere s v).val t
  change ∀ᵐ p ∂(volume : Measure (Vec l)), ((a • x + b • y : Lp (Vec d) 2 volume) p) = _
  filter_upwards [Lp.coeFn_add (a • x) (b • y), Lp.coeFn_smul a x, Lp.coeFn_smul b y,
    ae_smoothLinkSobolev A hsphere u t, ae_smoothLinkSobolev A hsphere v t] with p hadd ha hb hu hv
  simp only [Pi.add_apply] at hadd
  simp only [Pi.smul_apply] at ha hb
  rw [hadd, ha, hb, show x p = _ from hu, show y p = _ from hv]
  exact (weightedJetComponent_linear_combination A hsphere u v w a b hw t p).symm

end Schauder
