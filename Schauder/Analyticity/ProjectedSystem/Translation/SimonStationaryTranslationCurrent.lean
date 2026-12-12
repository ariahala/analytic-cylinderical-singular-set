import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPhysicalBaseTest
import Schauder.Analyticity.ProjectedSystem.Translation.SimonPrecompactTranslationCurrent

/-! # The translation equation of the stationary physical Simon slice -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
variable {σ τ ε R C : ℝ} {Cs : ℕ → ℝ} {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
variable {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
variable {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The integral translation equation on any relatively compact open physical
base, for all smooth compactly supported scalar tests and all translations. -/
theorem precompactWeightedTranslationCurrent_weak (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (p₀ : SimonAnnularCenter n τ)
    {B K : Set (Point n)} (hB : IsOpen B) (hBK : B ⊆ K) (hK : IsCompact K)
    (hsub : K ⊆ Ioo 0 (τ/16) ×ˢ ball 0 τ)
    (w : Vec d) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ B) :
    (∫ p in B, ∑ j, dirDeriv (coordDir n j) φ p * P.precompactWeightedTranslationCurrent D hk w j p) = 0 := by
  rw [← E.sum_integral_precompactTranslationTestDensity_eq hk w hB.measurableSet hBK hK hsub φ hφ]
  exact E.precompactTranslationVariations_sum_eq_zero hM hk p₀ hB (hBK.trans hsub) w φ hφ hc hs

/-- The divergence of the actual weighted translation current vanishes at
every positive physical base point. -/
theorem divergence_precompactWeightedTranslationCurrent_eq_zero (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (w : Vec d) (p : SimonAnnularCenter n τ) :
    ∑ j, dirDeriv (coordDir n j) (P.precompactWeightedTranslationCurrent D hk w j) p.val = 0 := by
  let U : Set (Point n) := Ioo 0 (τ/16) ×ˢ ball 0 τ
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  obtain ⟨r,hr,hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds p.property)
  have hBU := ball_subset_closedBall.trans hsub
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  apply sum_directionalDerivative_eq_of_weak_divergence (coordDir n) (isOpen_ball (x := p.val) (ε := r))
    (P.precompactWeightedTranslationCurrent D hk w) (fun j =>
      ((E.contDiffOn_precompactWeightedTranslationCurrent hk w j).of_le (by simp)).mono hBU)
    (fun _ => 0) continuousOn_const _ p.val (mem_ball_self hr)
  intro φ hφ hc hs
  simpa [dirDeriv] using E.precompactWeightedTranslationCurrent_weak hM hk p isOpen_ball
    ball_subset_closedBall (isCompact_closedBall p.val r) hsub w φ hφ hc hs

end SimonPhysicalSlice.EmbeddedRegularSlice
end Schauder.Analyticity
