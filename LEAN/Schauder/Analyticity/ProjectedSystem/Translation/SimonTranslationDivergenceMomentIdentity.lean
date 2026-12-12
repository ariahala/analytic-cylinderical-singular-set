import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceChart
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceFullMoment
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentity

/-! # The physical weighted translation remainder on actual trial jets -/
namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace Topology
noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {ι : Type*} [Fintype ι]

private theorem amplitude_remainder_eq {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : X) (f : ℝ → ℝ) (M : X → ℝ) (c t a : ℝ) (δ : ℝ)
    (hδ : 0 < δ) (hu : ‖u‖ < δ) (h₀ : M 0 = 0) (hd : HasFDerivAt (𝕜 := ℝ) M 0 0)
    (hf : ∀ s : ℝ, ‖s • u‖ < δ → f s = a * (c + s*t + M (s • u))) :
    f 1 - f 0 - deriv f 0 = a * M u := by
  have hd' : HasDerivAt (fun s : ℝ => M (s • u)) 0 0 := by
    have hline : HasDerivAt (fun s : ℝ => s • u) u 0 := by
      simpa using (hasDerivAt_id (0:ℝ)).smul_const u
    have hM' : HasFDerivAt (𝕜 := ℝ) M 0 ((fun s : ℝ => s • u) 0) := by simpa using hd
    simpa [Function.comp_def] using hM'.comp_hasDerivAt 0 hline
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ‖s • u‖ < δ :=
    (isOpen_lt (continuous_id.smul continuous_const).norm continuous_const).mem_nhds
      (by change ‖(0:ℝ) • u‖ < δ; simpa using hδ)
  have hlin : HasDerivAt (fun s : ℝ => a * (c+s*t+M (s • u))) (a*t) 0 := by
    convert (((((hasDerivAt_id (0:ℝ)).mul_const t).const_add c).add hd').const_mul a) using 1 <;> simp
  have hder := (hlin.congr_of_eventuallyEq (hnear.mono hf)).deriv
  rw [hder,hf 1 (by simpa only [one_smul] using hu),hf 0 (by simpa only [zero_smul,norm_zero] using hδ)]
  simp only [one_smul,one_mul,zero_mul,add_zero,zero_smul,h₀]
  ring

set_option maxSynthPendingDepth 5 in
set_option maxHeartbeats 2150000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Agreement of the chart inputs on their closed cores identifies the
amplitude-subtracted physical flux, including its factor of radial volume.
The input may be any representative of the trial jet on the cells. -/
theorem exists_radius_translationWeightedFluxRemainder_eq
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k=l+1) (hm : finrank ℝ (Vec l) < 2*(m:ℝ))
    (e : ι → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) (j : Fin (n+1)) (w : Vec d)
    {r : ℝ} (hr : 0 < r)
    (F : Fin D.count → SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l → H^{(m:ℝ)}(Vec l))
    (hF : ∀ i, AnalyticOnNhd ℝ (fderiv ℝ (F i)) (ball 0 r))
    (hEval : ∀ i z, z ∈ ball (0 : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) r →
      ∀ x ∈ closedBall (D.center i) (D.radius i), ∀ a : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l,
        (chartBesselPointEvalL hm (Nat.cast_nonneg m) x (fderiv ℝ (F i) z a)).re =
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) z a)
    (M : SimonFluxChartInputs D ι m → ℝ) {η : ℝ} (hη : 0 < η) (h₀ : M 0 = 0)
    (hd : HasFDerivAt (𝕜 := ℝ) M 0 0)
    (hM : ∀ u, ‖u‖ < η →
      (∀ i x, x ∈ closedBall (D.center i) (D.radius i) → ∀ t,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i t)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg m) x (u i t)) →
      M u = simonTranslationTaylorMoment D v hk j w
        (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x)) :
    ∃ δ > (0:ℝ), ∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
      (H : Point n → C(Γ,Vec d)) (p : Point n) (u : SimonFluxChartInputs D ι m),
      ‖u‖ < δ → RepresentsTranslationJet D hm e u
        (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x) →
      simonTranslationWeightedFluxRemainder D v hk a b H j w p = p.1^(k-1) * M u := by
  obtain ⟨δ,hδ,c,L,hL⟩ := exists_translationFlux_affinePart D v hk hm e j w hr F hF hEval
  refine ⟨min δ η,lt_min hδ hη,?_⟩
  intro a b H p u hu hReal
  let Z i x := simonTranslationCovariantTrialJet A a b H p (D.index i) x
  let f (s : ℝ) := simonPhysicalAmplitudeCoefficient A D v hk (s • a) (s • b) (s • H) w 0 0 j.succ p
  change f 1 - f 0 - deriv f 0 = _
  apply amplitude_remainder_eq u f M c (L u) _ _ (lt_min hδ hη) hu h₀ hd
  intro t ht
  let zt i x := t • Z i x
  have hrep := hReal.smul t
  have he := hL (t • u) zt (ht.trans_le (min_le_left _ _)) hrep
  have hM' := hM (t • u) (ht.trans_le (min_le_right _ _)) (fun i x hx => (hrep i x hx).1)
  have hmoment : M (t • u) = simonTranslationTaylorMoment D v hk j w zt :=
    hM'.trans (simonTranslationTaylorMoment_congr D v hk j w (fun i x hx => (hrep i x hx).2))
  rw [map_smul,smul_eq_mul] at he
  refine Eq.trans ?_ (congrArg (p.1^(k-1) * ·) (he.trans (congrArg (c + t * L u + ·) hmoment.symm)))
  unfold f simonPhysicalAmplitudeCoefficient
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x _
  rw [simonPhysicalAmplitudeChartCoefficient_translation_smul,mul_assoc]

end
end Schauder.Analyticity
