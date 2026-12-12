import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiAmplitudeIntegral
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxRegularity

/-! # The weak amplitude action in a full neighborhood of the reference fields -/

namespace Schauder.Analyticity
open Set MeasureTheory Filter
open scoped ContDiff Topology
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set ↥(linkDegreeOneSubspace A k)} {K : Set (Point n)}

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- The nonlinear physical weak test and its source and flux contractions agree
for all sufficiently small times. Only the support of the scalar test needs
uniform rank and chart bounds. -/
theorem HasSimonGaugeModelGeometry.eventually_simonPhysicalWeakAreaVariation_eq_amplitudeCoefficients
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k=l+1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    (w : Vec d) (β : linkDegreeOneSubspace A k) (η : C(Γ,Vec d))
    (hη : ∀ i : Fin A.count, ContDiffOn ℝ ∞ (fun x => η (A.param i x)) (A.param i).source)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ 1 φ) (hc : HasCompactSupport φ)
    {V : Set (Point n)} (hV : MeasurableSet V) (hφV : tsupport φ ⊆ V) (hr : ∀ p ∈ V, 0 < p.1) :
    ∀ᶠ s : ℝ in 𝓝 0,
      let C := simonPhysicalAmplitudeCoefficient A D v hk (s • u.translation) (s • u.label) (s • u.field) w β η
      simonPhysicalWeakAreaVariation A D v V (s • u.translation) (fun q => φ q • w)
        (s • u.label) (fun q => φ q • β) (s • u.field) (fun q => φ q • η) =
      ∫ p in V, φ p * C 0 p + ∑ j, dirDeriv (coordDir n j) φ p * C j.succ p := by
  have hpos (p) (hp : p ∈ tsupport φ) := hr p (hφV hp)
  have hcont := hg.eventually_continuousOn_simonPhysicalAmplitudeChartCoefficient hU h₀ hv hk D u w β η hη hc.isCompact hpos
  have hreg := hg.eventually_regular_simonPhysicalAmplitudeTests hU h₀ hv hk D u hc.isCompact hpos
  filter_upwards [hcont,hreg] with s hsmooth hregular
  intro C
  have hH (i : Fin A.count) (p : Point n) (x : Vec l) (hx : x ∈ (A.param i).source) :
      DifferentiableAt ℝ (fun z : Point n × Vec l => (s • u.field) z.1 (A.param i z.2)) (p,x) :=
    (((u.smoothHeight i).contDiffAt ((isOpen_univ.prod (A.param i).open_source).mem_nhds
      (show (p,x) ∈ univ ×ˢ (A.param i).source from ⟨mem_univ _,hx⟩))).differentiableAt (by simp)).const_smul s
  have he := hg.simonPhysicalWeakAreaVariation_eq_amplitudeCoefficients hU hk D (s • u.translation)
    (s • u.label) (s • u.field) w β η φ hφ hc.isCompact.measurableSet Subset.rfl hc.isCompact hpos hregular.1
    (fun p _ => (u.smoothTranslation.differentiable (by simp) p).const_smul s)
    (fun p _ => (u.smoothLabel.differentiable (by simp) p).const_smul s) (fun i p _ x hx => hH i p x hx)
    (fun i x hx => ((hη i).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by simp)) hregular.2 hsmooth
  rw [simonPhysicalWeakAreaVariation_eq_on_tsupport D _ _ _ w β η φ hV hφV,he]
  have htest := integral_simonBaseTestJet_eq_on_tsupport φ C hV hφV
  change (∫ p in tsupport φ, ∑ c, simonBaseTestJet φ c p * C c p) = _
  rw [← htest]
  simp only [Fin.sum_univ_succ,simonBaseTestJet,Fin.cases_zero,Fin.cases_succ]

end
end Schauder.Analyticity
