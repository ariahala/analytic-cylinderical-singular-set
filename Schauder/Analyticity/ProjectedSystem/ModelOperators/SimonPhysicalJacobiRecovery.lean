import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonCompactJacobiTest
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence

/-! # Recovering classical mode identities from localized weak variations -/

namespace Schauder.Analyticity

open MeasureTheory Set
open scoped ContDiff Distributions

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1}

namespace SimonCompactJacobiTest

/-- The zero angular section, for tests supported entirely in a low mode. -/
def zeroSection (A : LinkAtlas l Γ) : SmoothNormalSection A :=
  ⟨fun _ => 0, fun _ _ => contDiffOn_const⟩

theorem zeroSection_high : is_high_link_section A k (smoothLinkSobolev A hs 0 (zeroSection A)) := by
  have hz : (smoothLinkSobolev A hs 0 (zeroSection A)).val = 0 := by
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs (zeroSection A)
      (0 : C(Γ, Vec d)) (fun _ => rfl), map_zero]
  simp only [is_high_link_section, lowerLinkJet_smoothLinkSobolev, hz,
    simonModel_high_iff_orthogonal, Submodule.zero_mem]

/-- Multiply fixed mode directions by an arbitrary smooth base amplitude.
All three fields are supported in the topological support of the amplitude. -/
def ofAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : Vec d)
    (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u)) :
    SimonCompactJacobiTest A hs k (tsupport φ) where
  translation p := φ p • a
  label p := φ p • b
  height p := simonTestHeightCombination A (zeroSection A) u (φ p)
  smoothTranslation := hφ.smul contDiff_const
  smoothLabel := hφ.smul contDiff_const
  smoothHeight i := by
    change ContDiffOn ℝ ∞
      (fun z : Point n × Vec l => 0 + φ z.1 • (u.val (A.param i z.2)).val)
      (univ ×ˢ (A.param i).source)
    simp only [zero_add]
    exact (hφ.comp contDiff_fst).contDiffOn.smul
      ((contDiffOn_infty.mpr (u.property i)).comp contDiff_snd.contDiffOn fun _ hz => hz.2)
  high p := simonTestHeightCombination_high A hs _ _ (φ p) zeroSection_high hu
  translationSupport := tsupport_smul_subset_left φ (fun _ => a)
  labelSupport := tsupport_smul_subset_left φ (fun _ => b)
  heightSupport p hp θ := by
    change 0 + φ p • (u.val θ).val = 0
    rw [image_eq_zero_of_notMem_tsupport hp, zero_smul, add_zero]

theorem field_ofAmplitude_apply (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : Vec d)
    (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u)) (p : Point n) (θ : Γ) :
    (ofAmplitude φ hφ a b u hu).field p θ = φ p • (u.val θ).val := by
  change 0 + φ p • (u.val θ).val = _
  exact zero_add _

/-- Enlarge the support set without changing the fields. -/
def enlargeSupport {K L : Set (Point n)} (u : SimonCompactJacobiTest A hs k K)
    (hKL : K ⊆ L) : SimonCompactJacobiTest A hs k L where
  translation := u.translation
  label := u.label
  height := u.height
  smoothTranslation := u.smoothTranslation
  smoothLabel := u.smoothLabel
  smoothHeight := u.smoothHeight
  high := u.high
  translationSupport := u.translationSupport.trans hKL
  labelSupport := u.labelSupport.trans hKL
  heightSupport p hp := u.heightSupport p (fun h => hp (hKL h))

omit [CompactSpace Γ] in
@[simp] theorem field_enlargeSupport {K L : Set (Point n)} (u : SimonCompactJacobiTest A hs k K)
    (hKL : K ⊆ L) : (u.enlargeSupport hKL).field = u.field := rfl

/-- The pure translation test with a scalar amplitude. -/
def translationAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (a : Vec d) :
    SimonCompactJacobiTest A hs k (tsupport φ) :=
  ofAmplitude φ hφ a 0 (zeroSection A) zeroSection_high

/-- The pure degree-one test with a scalar amplitude. -/
def labelAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (b : linkDegreeOneSubspace A k) :
    SimonCompactJacobiTest A hs k (tsupport φ) :=
  ofAmplitude φ hφ 0 b (zeroSection A) zeroSection_high

/-- The pure complementary test with a scalar amplitude. -/
def highAmplitude (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u)) :
    SimonCompactJacobiTest A hs k (tsupport φ) :=
  ofAmplitude φ hφ 0 0 u hu

end SimonCompactJacobiTest

/-- If the same mode action has two continuous densities against all smooth
compact amplitudes, the densities agree wherever their common weight is
nonzero. Fixed translation, label and smooth high directions give the
three individual mode tests by setting the other directions to zero. -/
theorem eqOn_of_simonModeAmplitudeTests
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) {weight E J : Point n → ℝ}
    (hw : ContinuousOn weight Ω) (hw₀ : ∀ p ∈ Ω, weight p ≠ 0)
    (hE : ContinuousOn E Ω) (hJ : ContinuousOn J Ω)
    (a : Vec d) (b : linkDegreeOneSubspace A k) (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hs 0 u))
    (action : ∀ {K : Set (Point n)}, SimonCompactJacobiTest A hs k K → ℝ)
    (hEtest : ∀ (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ),
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      action (SimonCompactJacobiTest.ofAmplitude φ hφ a b u hu) =
        ∫ p in Ω, φ p * (weight p * E p))
    (hJtest : ∀ (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ),
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      action (SimonCompactJacobiTest.ofAmplitude φ hφ a b u hu) =
        ∫ p in Ω, φ p * (weight p * J p)) :
    EqOn E J Ω := by
  let F (p : Point n) := weight p * (E p - J p)
  have hF : ContinuousOn F Ω := hw.mul (hE.sub hJ)
  have hae : ∀ᵐ p ∂(volume : Measure (Point n)), p ∈ Ω → F p = 0 := by
    apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      (hF.locallyIntegrableOn hΩ.measurableSet)
    intro φ hφ hc hφs
    let U : TopologicalSpace.Opens (Point n) := ⟨Ω, hΩ⟩
    let ψ : 𝓓(U, ℝ) := ⟨φ, hφ, hc, hφs⟩
    have iE : Integrable (fun p => φ p * (weight p * E p)) :=
      ψ.integrable_smul ((hw.mul hE).locallyIntegrableOn hΩ.measurableSet)
    have iJ : Integrable (fun p => φ p * (weight p * J p)) :=
      ψ.integrable_smul ((hw.mul hJ).locallyIntegrableOn hΩ.measurableSet)
    have restrict_eq (f : Point n → ℝ) :
        (∫ p in Ω, φ p * f p) = ∫ p, φ p * f p :=
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun p hp => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hφs h)), zero_mul])
    have he := (hEtest φ hφ hc hφs).symm.trans (hJtest φ hφ hc hφs)
    rw [restrict_eq _, restrict_eq _] at he
    simp only [F, smul_eq_mul, mul_sub, integral_sub iE iJ, he, sub_self]
  have hzero : F =ᵐ[(volume : Measure (Point n)).restrict Ω] (fun _ => 0) :=
    (ae_restrict_iff' hΩ.measurableSet).mpr hae
  have heq := Measure.eqOn_open_of_ae_eq hzero hΩ hF continuousOn_const
  intro p hp
  exact sub_eq_zero.mp ((mul_eq_zero.mp (heq hp)).resolve_left (hw₀ p hp))

end
end Schauder.Analyticity
