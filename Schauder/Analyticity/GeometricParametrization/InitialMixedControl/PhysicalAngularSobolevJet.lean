import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluing

/-! # Intrinsic angular Sobolev jets of a physical divided height -/

namespace Schauder.Analyticity

open Metric Set
open scoped ENNReal ContDiff

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}

/-- A tensor realizes the radius-weighted derivatives of the physical divided height
when all its evaluations are the indicated smooth angular sections. -/
def RealizesPhysicalAngularJet (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (s j : ℕ) (q : Point n → C(Γ,Vec d)) (p : Point n)
    (T : Point n [×j]→L[ℝ] LinkSobolev A s) : Prop :=
  ∀ e, ∃ u : SmoothNormalSection A,
    (∀ θ, (u.val θ).val = weightedAngularHeightJet q 0 j p θ e) ∧ T e = smoothLinkSobolev A hsphere s u

theorem RealizesPhysicalAngularJet.unique {s j : ℕ} {q : Point n → C(Γ,Vec d)} {p : Point n}
    {T T' : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : RealizesPhysicalAngularJet A hsphere s j q p T)
    (hT' : RealizesPhysicalAngularJet A hsphere s j q p T') : T = T' := by
  apply ContinuousMultilinearMap.ext
  intro e
  obtain ⟨u,hu,h⟩ := hT e
  obtain ⟨u',hu',h'⟩ := hT' e
  have hval : u = u' := Subtype.ext (funext fun θ => Subtype.ext ((hu θ).trans (hu' θ).symm))
  exact h.trans ((congrArg (smoothLinkSobolev A hsphere s) hval).trans h'.symm)

/-- The Sobolev tensor at the physical point, independent of the chart and frozen profile. -/
noncomputable def physicalAngularSobolevJet (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (s j : ℕ) (q : Point n → C(Γ,Vec d)) (p : Point n) : Point n [×j]→L[ℝ] LinkSobolev A s :=
  open Classical in
  if h : ∃ T, RealizesPhysicalAngularJet A hsphere s j q p T then h.choose else 0

theorem RealizesPhysicalAngularJet.eq_physicalAngularSobolevJet {s j : ℕ}
    {q : Point n → C(Γ,Vec d)} {p : Point n} {T : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : RealizesPhysicalAngularJet A hsphere s j q p T) :
    T = physicalAngularSobolevJet A hsphere s j q p := by
  classical
  unfold physicalAngularSobolevJet
  rw [dite_eq_left ⟨T,hT⟩]
  exact hT.unique (Classical.choose_spec (show ∃ T, RealizesPhysicalAngularJet A hsphere s j q p T from ⟨T,hT⟩))

/-- The frozen slice contributes its value to order zero and vanishes at every positive order. -/
noncomputable def frozenAngularSobolevJet (n : ℕ) (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (s : ℕ) (χ : SmoothNormalSection A) : (j : ℕ) → (Point n [×j]→L[ℝ] LinkSobolev A s)
  | 0 => ContinuousMultilinearMap.constOfIsEmpty ℝ _ (smoothLinkSobolev A hsphere s χ)
  | _+1 => 0

/-- Adding the constant frozen jet to a local residual tensor realizes the physical jet. -/
theorem realizesPhysicalAngularJet_add_frozen {s j : ℕ} {q : Point n → C(Γ,Vec d)} {p : Point n}
    (χ : SmoothNormalSection A) {φ : C(Γ,Vec d)} (hχ : ∀ θ, (χ.val θ).val = φ θ)
    (hs : ∀ θ : Γ, ContDiffAt ℝ ∞ (fun x => q x θ) p)
    {T : Point n [×j]→L[ℝ] LinkSobolev A s}
    (hT : ∀ e, ∃ u : SmoothNormalSection A, (∀ θ, (u.val θ).val = weightedAngularHeightJet q φ j p θ e) ∧
      T e = smoothLinkSobolev A hsphere s u) :
    RealizesPhysicalAngularJet A hsphere s j q p (T + frozenAngularSobolevJet n A hsphere s χ j) := by
  intro e
  obtain ⟨u,hu,huT⟩ := hT e
  cases j with
  | zero =>
    let U : SmoothNormalSection A := ⟨u.val + χ.val,fun i j => (u.property i j).add (χ.property i j)⟩
    have hU : ∀ θ, U.val θ = (1:ℝ) • u.val θ + (1:ℝ) • χ.val θ := by intro θ; simp only [one_smul]; rfl
    refine ⟨U,?_,?_⟩
    · intro θ
      change (u.val θ).val + (χ.val θ).val = _
      rw [hu θ, hχ, weightedAngularHeightJet_zero, weightedAngularHeightJet_zero]
      simp
    · have hlin := smoothLinkSobolev_linear_combination A hsphere s u χ U 1 1 hU
      simpa only [add_apply,frozenAngularSobolevJet,
        ContinuousMultilinearMap.constOfIsEmpty_apply,huT,one_smul] using hlin.symm
  | succ j =>
    refine ⟨u,fun θ => ?_,by simpa only [frozenAngularSobolevJet,add_zero] using huT⟩
    rw [hu θ,weightedAngularHeightJet_succ q φ j p θ ((hs θ).of_le (by simp)),
      weightedAngularHeightJet_succ q 0 j p θ ((hs θ).of_le (by simp))]

theorem physicalAnnularHolderNorm_congr {E : Type*} [NormedAddCommGroup E]
    {c : Point n} {α : ℝ} {f g : Point n → E} (h : EqOn f g (physicalAnnularBaseBall c)) :
    physicalAnnularHolderNorm c.2 c.1 α f = physicalAnnularHolderNorm c.2 c.1 α g := by
  dsimp only [physicalAnnularHolderNorm]
  apply congrArg₂ (· + ·)
  · exact iSup_congr fun p => iSup_congr fun hp => by rw [h hp]
  · apply congrArg (ENNReal.ofReal (c.1 ^ α) * ·)
    exact iSup_congr fun p => iSup_congr fun hp =>
      iSup_congr fun p' => iSup_congr fun hp' => by rw [h hp,h hp']

set_option cleanup.letToHave false in
/-- Each local Sobolev estimate holds for the unique physical tensor minus its
frozen value, both in operator norm and in the Hilbert norm of the coordinate array. -/
theorem PhysicalAnnularAngularSobolevBound.canonical
    {q : Point n → C(Γ,Vec d)} {φ : C(Γ,Vec d)} (χ : SmoothNormalSection A)
    (hχ : ∀ θ, (χ.val θ).val = φ θ) {c : Point n} {s : ℕ} {K : ℝ}
    (h : PhysicalAnnularAngularSobolevBound A hsphere s q φ c.2 c.1 K)
    (hsm : ∀ p ∈ physicalAnnularBaseBall c, ∀ θ : Γ, ContDiffAt ℝ ∞ (fun x => q x θ) p)
    (j : ℕ) (hj : j ≤ 2) :
    let F := physicalAngularSobolevJet A hsphere (s+2-j) j q
    let Z := frozenAngularSobolevJet n A hsphere (s+2-j) χ j
    (∀ p ∈ physicalAnnularBaseBall c, RealizesPhysicalAngularJet A hsphere (s+2-j) j q p (F p)) ∧
    ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
      physicalAnnularHolderNorm c.2 c.1 α (fun p => F p-Z) ≤ ENNReal.ofReal K ∧
      physicalAnnularHolderNorm c.2 c.1 α
        (fun p => angularSobolevCoordinateArray n j _ (F p) - angularSobolevCoordinateArray n j _ Z) ≤ ENNReal.ofReal K := by
  intro F Z
  obtain ⟨T,hT,hb⟩ := h j hj
  have hr (p) (hp : p ∈ physicalAnnularBaseBall c) :=
    realizesPhysicalAngularJet_add_frozen χ hχ (hsm p hp) (hT p hp)
  have he (p) (hp : p ∈ physicalAnnularBaseBall c) : T p + Z = F p :=
    (hr p hp).eq_physicalAngularSobolevJet
  refine ⟨fun p hp => he p hp ▸ hr p hp,?_⟩
  intro α hα hα'
  have eT : EqOn (fun p => F p-Z) T (physicalAnnularBaseBall c) := by
    intro p hp
    change F p - Z = T p
    rw [← he p hp,add_sub_cancel_right]
  refine ⟨(physicalAnnularHolderNorm_congr eT).le.trans (hb α hα hα').1,?_⟩
  apply (physicalAnnularHolderNorm_congr (g := fun p => angularSobolevCoordinateArray n j _ (T p)) ?_).le.trans (hb α hα hα').2
  intro p hp
  let L := angularSobolevCoordinateArray n j (LinkSobolev A (s+2-j))
  change L (F p)-L Z = L (T p)
  rw [← L.map_sub]
  exact congrArg L (eT hp)

end Schauder.Analyticity
