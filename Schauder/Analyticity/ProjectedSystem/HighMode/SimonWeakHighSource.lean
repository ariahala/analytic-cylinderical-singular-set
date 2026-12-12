import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWeakHighJacobi
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation

/-! # Physical high source on continuous representatives of weak triples -/

namespace Schauder.Analyticity
open Module
open scoped InnerProductSpace
noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ] {R : ℝ}
  (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (D : AnnularChartCover A)
  (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)

namespace SimonWeakTranslationTrial

variable (T : SimonWeakTranslationTrial A k n s R)
  (hm : (finrank ℝ (Vec l):ℝ)/2 + 2 < (s:ℝ))

/-- The normalized first variation of area against a smooth high test. The
height and its derivatives are evaluated on the weak triple's physical field. -/
def highEulerTested (p : Point n) (η : SmoothNormalSection A) : ℝ :=
  simonPhysicalTestedBalance A D v hk T.center T.label (T.physicalHeight hs hm)
    0 0 (simonJacobiFixedField A η) p / p.1^(k-2)

/-- Order-zero characterization of the off-shell source in the high equation.
The signed source is the radius-scaled model Jacobi term minus the tested
physical Euler expression. -/
def IsPhysicalHighSource (p : Point n) (z : LinkJetL2 A 0) : Prop :=
  z ∈ simonHighL2Space A k ∧ ∀ η : SmoothNormalSection A,
    is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      ⟪z, (smoothLinkSobolev A hs 0 η).val⟫_ℝ =
        ⟪simonWeakScaledHighJacobi A hs (by
          have h : (0:ℝ) ≤ (finrank ℝ (Vec l):ℝ) := Nat.cast_nonneg _
          have ht : (2:ℝ) ≤ s := by linarith
          exact_mod_cast ht) k T.height p, (smoothLinkSobolev A hs 0 η).val⟫_ℝ -
        T.highEulerTested hs D v hk hm p η

theorem IsPhysicalHighSource.unique {p : Point n} {z w : LinkJetL2 A 0}
    (hz : T.IsPhysicalHighSource hs D v hk hm p z)
    (hw : T.IsPhysicalHighSource hs D v hk hm p w) : z = w :=
  eq_of_simonHighPairings (hs := hs) hz.1 hw.1 fun η hη => (hz.2 η hη).trans (hw.2 η hη).symm

/-- The signed high source at a point where the tested balance is represented. -/
def physicalHighSource (p : Point n) (h : ∃ z, T.IsPhysicalHighSource hs D v hk hm p z) :
    LinkJetL2 A 0 := h.choose

theorem physicalHighSource_eq {p : Point n} (h : ∃ z, T.IsPhysicalHighSource hs D v hk hm p z)
    {w : LinkJetL2 A 0} (hw : T.IsPhysicalHighSource hs D v hk hm p w) :
    T.physicalHighSource hs D v hk hm p h = w :=
  IsPhysicalHighSource.unique hs D v hk T hm h.choose_spec hw

/-- Stationarity sets the tested Euler expression to zero. The source then
equals the scaled Jacobi model, as required by the high equation. -/
theorem IsPhysicalHighSource.eq_scaledJacobi_of_stationary {p : Point n} (hp : p ∈ cylinder n R)
    (hs₂ : 2 ≤ s) (hmin : is_minimal_spherical_link A) {z : LinkJetL2 A 0}
    (hz : T.IsPhysicalHighSource hs D v hk hm p z)
    (hstationary : ∀ η : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
        T.highEulerTested hs D v hk hm p η = 0) :
    z = simonWeakScaledHighJacobi A hs hs₂ k T.height p := by
  apply eq_of_simonHighPairings (hs := hs) hz.1 (T.scaledHighJacobi_mem A hs hs₂ hmin hp)
  intro η hη
  rw [hz.2 η hη,hstationary η hη,sub_zero]

end SimonWeakTranslationTrial
end
end Schauder.Analyticity
