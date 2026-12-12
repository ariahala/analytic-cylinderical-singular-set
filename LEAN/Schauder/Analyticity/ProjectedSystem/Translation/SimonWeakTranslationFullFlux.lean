import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationCurrent
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceRealization
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceMomentIdentity

/-! # The full physical translation current on real Sobolev jets -/
namespace Schauder.Analyticity
open BesselPotentialSpace MeasureTheory Metric Module Set
open scoped BesselPotentialSpace
noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {ι P : Type*} [Fintype ι]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Integral of the original area covector in a translation base slot on
the angular cells. The radial volume weight is external to this current. -/
def simonWeakTranslationFullMoment (D : AnnularChartCover A) (v : P → NormalSection Γ)
    (hk : k=l+1) (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → SimonAreaFirstJet P n d l)
    (j : Fin (n+1)) (w : Vec d) (u : SimonFluxChartInputs D ι m) : ℝ :=
  ∑ i, ∫ x in simonPrecompactAngularCell D i, Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
    fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x)
      (chartBesselRealJet hm (Nat.cast_nonneg m) ξ (u i) x) (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1800000

theorem exists_weakTranslationFullMoment_affinePart (D : AnnularChartCover A)
    (v : P → NormalSection Γ) (hk : k=l+1) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (ξ : ι → SimonAreaFirstJet P n d l) (j : Fin (n+1)) (w : Vec d)
    {r : ℝ} (hr : 0 < r) (F : Fin D.count → SimonAreaFirstJet P n d l → H^{(m:ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (heval : ∀ i z, z ∈ ball (0 : SimonAreaFirstJet P n d l) r →
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet P n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a) :
    ∃ t > (0:ℝ), ∃ (c : ℝ) (L : SimonFluxChartInputs D ι m →L[ℝ] ℝ), ∀ u, ‖u‖ < t →
      (∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ a,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i a)) →
      simonWeakTranslationFullMoment D v hk hm ξ j w u = c + L u + simonTranslationChartMoment D v hk hm ξ j w u := by
  obtain ⟨t,ht,c,L,h⟩ := exists_translationFlux_affinePart D v hk hm ξ j w hr F hF heval
  exact ⟨t,ht,c,L,fun u hu hreal => h u _ hu (fun i x hx => ⟨hreal i x hx,rfl⟩)⟩

/-- On any represented trial the unexpanded angular integral is precisely the
physical first-area coefficient for translation, at every amplitude. -/
theorem translationAmplitudeCoefficient_eq_fullMoment_of_rep (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (ξ : ι → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (p : Point n) (u : SimonFluxChartInputs D ι m)
    (hrep : RepresentsTranslationJet D hm ξ u (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x))
    (j : Fin (n+1)) (w : Vec d) (t : ℝ) :
    simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H) w 0 0 j.succ p =
      p.1^(k-1) * simonWeakTranslationFullMoment D v hk hm ξ j w (t • u) := by
  unfold simonPhysicalAmplitudeCoefficient simonWeakTranslationFullMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  rw [simonPhysicalAmplitudeChartCoefficient_translation_smul,mul_assoc]
  exact congrArg (fun z => p.1^(k-1) * (Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
    fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z
      (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0)))
    ((hrep.smul t) i x (simonPrecompactAngularCell_subset_closedBall D i hx)).2.symm

theorem SimonTranslationTrial.amplitudeCoefficient_eq_fullMoment {s b₀ : ℕ} [CompactSpace Γ]
    {hs : ∀ θ : Γ, ‖θ.val‖=1} {R : ℝ} (T : SimonTranslationTrial A hs k n R)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1)
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ)) (ξ)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    {p : Point n} (hp : p ∈ cylinder n R) (j : Fin (n+1)) (w : Vec d) (t : ℝ) :
    simonPhysicalAmplitudeCoefficient A D v hk (t • T.center) (t • T.label) (t • T.field) w 0 0 j.succ p =
      p.1^(k-1) * simonWeakTranslationFullMoment D v hk hm ξ j w (t • T.jetInput D e hm p) :=
  translationAmplitudeCoefficient_eq_fullMoment_of_rep D v hk hm ξ T.center T.label T.field p _
    (T.represents_jetInput D e hm ξ hξ hp) j w t

end
end Schauder.Analyticity
