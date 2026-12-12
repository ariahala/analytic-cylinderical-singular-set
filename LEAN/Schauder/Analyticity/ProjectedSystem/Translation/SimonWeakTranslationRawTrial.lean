import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationRepresentative
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHighLimit

/-! # Realization of raw distributional data as weak mixed-space trials -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}

open private continuousOn_of_cylHolder_weighted continuousOn_of_simonBaseCoordinates
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationRepresentative
open private AngularChartEquations angularChartEquations_iff
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationTensorLinear
open private tensorValueCLM scalarJetCLM cellRestrict axialMixedCoefficient
  from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionTensor

/-- A raw locally integrable field and chosen representatives of its two
distributional base derivatives. -/
structure WeakBaseDerivativeData (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (R : ℝ) where
  value : Point n → E
  first : Point n → Point n →L[ℝ] E
  second : Point n → Point n →L[ℝ] Point n →L[ℝ] E
  weakFirst : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) value first
  weakSecond : TauCeti.HasWeakFDerivOn volume (cylinderOpens n R) first second

namespace WeakBaseDerivativeData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (W : WeakBaseDerivativeData E n R)

/-- Coordinate finiteness of the two weighted derivative fields. -/
def FiniteWeightedDerivatives (α : ℝ≥0) (a b : ℕ) : Prop :=
  (∀ i, cylHolder α R (fun p => p.1 ^ a • W.first p (coordDir n i)) < ⊤) ∧
    ∀ i j, cylHolder α R (fun p => p.1 ^ b • W.second p (coordDir n i) (coordDir n j)) < ⊤

/-- The representative agrees almost everywhere in value and its two classical
derivatives agree everywhere in the open cylinder with the chosen weak jets. -/
def Represents (u : Point n → E) : Prop :=
  W.value =ᵐ[volume.restrict (cylinder n R)] u ∧
    ∀ p ∈ cylinder n R, fderiv ℝ u p = W.first p ∧
      fderiv ℝ (fderiv ℝ u) p = W.second p

theorem exists_representative {α : ℝ≥0} (hα : 0 < α) {a b : ℕ}
    (hW : W.FiniteWeightedDerivatives α a b) :
    ∃ u, HasContinuousWeakBaseTwoJet u R ∧ W.Represents u := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  have hg := continuousOn_of_simonBaseCoordinates fun i =>
    continuousOn_of_cylHolder_weighted hα a (hW.1 i)
  have hh := continuousOn_of_simonBaseCoordinates fun i => continuousOn_of_simonBaseCoordinates fun j =>
    continuousOn_of_cylHolder_weighted hα b (hW.2 i j)
  obtain ⟨u,hu,he⟩ := exists_hasContinuousWeakBaseTwoJet_of_weak_fderiv W.weakFirst W.weakSecond hg hh
  have hd p (hp : p ∈ cylinder n R) := (W.weakFirst.congr_ae he).fderiv_eq_of_continuousOn hu.1 hg hp
  refine ⟨u,hu,he,fun p hp => ⟨hd p hp,?_⟩⟩
  have hnear : fderiv ℝ u =ᶠ[𝓝 p] W.first :=
    Filter.mem_of_superset ((cylinderOpens n R).isOpen.mem_nhds hp) hd
  exact hnear.fderiv_eq.trans (W.weakSecond.fderiv_eq_of_continuousOn hg hh hp)

end WeakBaseDerivativeData

/-- The conical chart equations evaluated on a supplied weak base derivative.
The tensor fields and height values are angular Sobolev classes. -/
def HasWeakConeAngularFiber (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hs₂ : 2 ≤ s) (q : LinkSobolev A s) (g : Point n →L[ℝ] LinkSobolev A s)
    (U : LinkTensorSobolev A 1 s) (M : PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : LinkTensorSobolev A 2 s) : Prop :=
  AngularChartEquations A hs hs₂ q (fun j => g (coordDir n j)) (g (radialDir n)) U M H

set_option maxHeartbeats 1400000 in
private theorem weakConeAngularFiber_of_ae (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    {q : Point n → LinkSobolev A s} {g : Point n → Point n →L[ℝ] LinkSobolev A s}
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hq : ContinuousOn q (cylinder n R)) (hg : ContinuousOn g (cylinder n R))
    (hU : ContinuousOn U (cylinder n R)) (hM : ContinuousOn M (cylinder n R))
    (hH : ContinuousOn H (cylinder n R))
    (he : ∀ᵐ p ∂volume.restrict (cylinder n R), HasWeakConeAngularFiber A hs hs₂
      (q p) (g p) (U p) (M p) (H p)) :
    ∀ p ∈ cylinder n R, HasWeakConeAngularFiber A hs hs₂ (q p) (g p) (U p) (M p) (H p) := by
  intro p hp i
  let Ω := cylinder n R
  have hop : IsOpen Ω := (cylinderOpens n R).isOpen
  have hc {f g' : Point n → Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict (A.integrationCell i))}
      (h : f =ᵐ[volume.restrict Ω] g') (h₁ : ContinuousOn f Ω) (h₂ : ContinuousOn g' Ω) :
      f p = g' p := Measure.eqOn_open_of_ae_eq h hop h₁ h₂ hp
  have hcM j : ContinuousOn (fun x => (M x) j) Ω :=
    (PiLp.proj (𝕜 := ℝ) 2 _ j).continuous.comp_continuousOn hM
  have hcg (v : Point n) : ContinuousOn (fun x => g x v) Ω := hg.clm_apply continuousOn_const
  constructor
  · intro a
    apply hc (f := fun x => cellRestrict A i (tensorValueCLM A 1 s i a (U x)))
      (g' := fun x => cellRestrict A i (scalarJetCLM A (show 1 ≤ s by omega) i a (q x)))
      (he.mono fun x hx => (hx i).1 a)
    · exact (cellRestrict A i).continuous.comp_continuousOn
        ((tensorValueCLM A 1 s i a).continuous.comp_continuousOn hU)
    · exact (cellRestrict A i).continuous.comp_continuousOn
        ((scalarJetCLM A (show 1 ≤ s by omega) i a).continuous.comp_continuousOn hq)
  constructor
  · intro j a
    apply hc (f := fun x => cellRestrict A i (tensorValueCLM A 1 s i a (M x j)))
      (g' := fun x => cellRestrict A i (scalarJetCLM A (show 1 ≤ s by omega) i a (g x (coordDir n j)) -
        axialMixedCoefficient j • scalarJetCLM A (show 1 ≤ s by omega) i a (q x)))
      (he.mono fun x hx => (hx i).2.1 j a)
    · exact (cellRestrict A i).continuous.comp_continuousOn
        ((tensorValueCLM A 1 s i a).continuous.comp_continuousOn (hcM j))
    · let J := scalarJetCLM A (show 1 ≤ s by omega) i a
      let c := axialMixedCoefficient j
      let t (x : Point n) := g x (coordDir n j) - c • q x
      have ht : ContinuousOn t Ω := (hcg (coordDir n j)).sub (hq.const_smul c)
      have ht' := ((cellRestrict A i).comp J).continuous.comp_continuousOn ht
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply, t, map_sub, map_smul] using ht'
  · intro a
    apply hc (f := fun x => cellRestrict A i (tensorValueCLM A 2 s i a (H x)))
      (g' := fun x => cellRestrict A i (scalarJetCLM A hs₂ i a (q x) +
        tensorValueCLM A 2 s i a (metricLinkTensorCLM A hs s (g x (radialDir n)))))
      (he.mono fun x hx => (hx i).2.2 a)
    · exact (cellRestrict A i).continuous.comp_continuousOn
        ((tensorValueCLM A 2 s i a).continuous.comp_continuousOn hH)
    · let J := scalarJetCLM A hs₂ i a
      let T := tensorValueCLM A 2 s i a
      let G := metricLinkTensorCLM A hs s
      let P := cellRestrict A i
      let L := (P.comp T).comp G
      have h₁ := (P.comp J).continuous.comp_continuousOn hq
      have h₂ := L.continuous.comp_continuousOn (hcg (radialDir n))
      have h₃ := h₁.add h₂
      simpa only [Function.comp_def, Pi.add_def, ContinuousLinearMap.comp_apply, map_add, L, P, T, J, G, Ω] using h₃

private theorem high_on_of_ae {z : Point n → LinkSobolev A s}
    (hz : ContinuousOn z (cylinder n R))
    (he : ∀ᵐ p ∂volume.restrict (cylinder n R), is_high_link_section A k (z p)) :
    ∀ p ∈ cylinder n R, is_high_link_section A k (z p) := by
  intro p hp
  have hd := (volume : Measure (Point n)).dense_of_ae (ae_imp_of_ae_restrict he)
  have hf := mem_closure_iff_frequently.mp (hd p)
  have hopen := (cylinderOpens n R).isOpen.mem_nhds hp
  exact (isClosed_setOf_is_high_link_section A k).mem_of_frequently_of_tendsto
    (hf.and_eventually hopen |>.mono fun _ h => h.1 h.2) (hz.continuousAt hopen)

/-- Every raw weak triple with finite componentwise Hölder representatives and
almost-everywhere high and angular equations admits an interior representative.
Its value, two base derivatives, divided height, label and all three angular
tensors are identified with the input data. The center needs no value bound. -/
theorem exists_weakTranslationTrial_of_raw {α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    (z : WeakBaseDerivativeData (LinkSobolev A s) n R)
    (a : WeakBaseDerivativeData (Vec d) n R)
    (b : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R)
    (hz : z.FiniteWeightedDerivatives α 0 1) (ha : a.FiniteWeightedDerivatives α 0 1)
    (hb : b.FiniteWeightedDerivatives α 1 2)
    (q : Point n → LinkSobolev A s) (B : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (hq : cylHolder α R q < ⊤) (hB : cylHolder α R B < ⊤)
    (hU : cylHolder α R U < ⊤) (hM : cylHolder α R M < ⊤) (hH : cylHolder α R H < ⊤)
    (hqe : (fun p : Point n => p.1⁻¹ • z.value p) =ᵐ[volume.restrict (cylinder n R)] q)
    (hbe : b.value =ᵐ[volume.restrict (cylinder n R)] B)
    (hhigh : ∀ᵐ p ∂volume.restrict (cylinder n R), is_high_link_section A k (z.value p))
    (hblocks : ∀ᵐ p ∂volume.restrict (cylinder n R), HasWeakConeAngularFiber A hs hs₂
      (q p) (z.first p) (U p) (M p) (H p)) :
    ∃ T : SimonWeakTranslationTrial A k n s R,
      z.Represents T.height ∧ a.Represents T.center ∧ b.Represents T.label ∧
      EqOn T.divided q (cylinder n R) ∧ EqOn T.label B (cylinder n R) ∧
      T.angularGradient = U ∧ T.mixedHessian = M ∧ T.angularHessian = H := by
  let Ω := cylinder n R
  have hop : IsOpen Ω := (cylinderOpens n R).isOpen
  obtain ⟨u,hu,heu⟩ := z.exists_representative hα hz
  obtain ⟨v,hv,hev⟩ := a.exists_representative hα ha
  obtain ⟨w,hw,hew⟩ := b.exists_representative hα hb
  have hqu : ContinuousOn (fun p : Point n => p.1⁻¹ • u p) Ω :=
    (continuous_fst.continuousOn.inv₀ fun p (hp : p ∈ Ω) => hp.1.1.ne').smul hu.1
  have huq : (fun p : Point n => p.1⁻¹ • u p) =ᵐ[volume.restrict Ω] q := by
    filter_upwards [heu.1,hqe] with p he he'
    exact (congrArg (fun x => p.1⁻¹ • x) he.symm).trans he'
  have eqQ : EqOn (fun p : Point n => p.1⁻¹ • u p) q Ω := Measure.eqOn_open_of_ae_eq
    huq hop hqu (uniformContinuousOn_of_cylHolder hα hq).continuousOn
  have eqB : EqOn w B Ω := Measure.eqOn_open_of_ae_eq (hew.1.symm.trans hbe)
    hop hw.1 (uniformContinuousOn_of_cylHolder hα hB).continuousOn
  have hgf := continuousOn_of_simonBaseCoordinates fun i =>
    continuousOn_of_cylHolder_weighted hα 0 (hz.1 i)
  have hf := weakConeAngularFiber_of_ae hs hs₂ (uniformContinuousOn_of_cylHolder hα hq).continuousOn
    hgf (uniformContinuousOn_of_cylHolder hα hU).continuousOn
    (uniformContinuousOn_of_cylHolder hα hM).continuousOn (uniformContinuousOn_of_cylHolder hα hH).continuousOn hblocks
  have hi : ∀ p ∈ Ω, is_high_link_section A k (u p) := by
    apply high_on_of_ae hu.1
    filter_upwards [hhigh,heu.1] with p hh he
    exact he ▸ hh
  have hblocks' (t : 2 ≤ s) (p) (hp : p ∈ Ω) :
      has_cone_angular_blocks A t u (fun y => y.1⁻¹ • u y) p (U p) (M p) (H p) := by
    apply (angularChartEquations_iff A hs t _ _ p _ _ _).mp
    change AngularChartEquations A hs t _ (fun j => fderiv ℝ u p (coordDir n j))
      (fderiv ℝ u p (radialDir n)) _ _ _
    have hdq : p.1⁻¹ • u p = q p := eqQ hp
    rw [(heu.2 p hp).1,hdq]
    exact hf p hp
  exact ⟨⟨u,v,w,U,M,H,hi,hu,hv,hw,hblocks'⟩,heu,hev,hew,eqQ,eqB,rfl,rfl,rfl⟩

end
end Schauder.Analyticity
