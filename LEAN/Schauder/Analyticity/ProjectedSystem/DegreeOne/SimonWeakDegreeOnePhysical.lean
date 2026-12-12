import Schauder.Analyticity.ProjectedSystem.DegreeOne.SimonWeakDegreeOneMomentCore
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiPointwise
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedEulerFluxRemainder

/-! # The radial normalization of the physical degree-one Euler balance -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {ι : Type*} [Fintype ι]

local notation "V₁" => linkDegreeOneSubspace A k
local notation "𝒥" => SimonAreaFirstJet V₁ n d l

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1900000
set_option cleanup.letToHave false

private theorem degreeOneAmplitudeDirection_zero_height (u : V₁) (c : Fin ((n+1)+1)) :
    (simonDegreeOneAmplitudeDirection (n := n) (d := d) (l := l) u c).2.2.2.1 = 0 := by
  refine Fin.cases ?_ (fun _ => ?_) c
  · rfl
  · rfl

private theorem simonTranslationJetShear_eq_of_zero_height
    (L : Vec d →L[ℝ] (Vec l →L[ℝ] Vec d)) (w : 𝒥) (hw : w.2.2.2.1 = 0) :
    simonTranslationJetShear L w = w := by
  rcases w with ⟨a,b,c,q,g,J⟩
  change q = 0 at hw
  simp [simonTranslationJetShear, hw]

private theorem fderiv_comp_right_apply_fixed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E ≃L[ℝ] E) (F : E → ℝ) (z w : E) (h : T w = w) :
    fderiv ℝ F (T z) w = fderiv ℝ (F ∘ T) z w := by
  rw [T.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ F (T z)) h.symm

private theorem degreeOneCovector_chart (v : V₁ → NormalSection Γ) (hk : k = l+1)
    (i : Fin A.count) (x : Vec l) (z : 𝒥) (u : V₁) (c : Fin ((n+1)+1)) :
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonTranslationChartShear A i x z)
        (simonDegreeOneAmplitudeDirection u c) =
      fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) z
        (simonDegreeOneAmplitudeDirection u c) := by
  let T := simonTranslationChartShear (E := V₁) (n := n) A i x
  let w : 𝒥 := simonDegreeOneAmplitudeDirection u c
  let F : 𝒥 → ℝ := simonAreaFirstJetDensity A v hk i x
  let G : 𝒥 → ℝ := simonCovariantAreaFirstJetDensity A v hk i x
  have h : T w = w := simonTranslationJetShear_eq_of_zero_height
    (fderiv ℝ (fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection) x).flip
    w (degreeOneAmplitudeDirection_zero_height u c)
  have hFG : F ∘ T = G := rfl
  exact (fderiv_comp_right_apply_fixed T F z w h).trans
    (congrArg (fun f : 𝒥 → ℝ => fderiv ℝ f z w) hFG)

set_option maxHeartbeats 2500000 in
/-- The area variation in the degree-one label slot carries radial weight
`r^(k-1)`, and its label-gradient slot carries `r^k`. -/
theorem simonPhysicalAmplitudeChartCoefficient_degreeOne_eq
    (v : V₁ → NormalSection Γ) (hk : k = l+1)
    (a : Point n → Vec d) (b : Point n → V₁) (H : Point n → C(Γ,Vec d))
    (p : Point n) (i : Fin A.count) (x : Vec l) (u : V₁) (c : Fin ((n+1)+1)) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 u 0 c i p x =
      p.1 ^ (Fin.cases (k-1) (fun _ => k) c) *
        (Real.sqrt (linkChartMetric (A.param i) x).det *
          fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
            (simonTranslationCovariantTrialJet A a b H p i x) (simonDegreeOneAmplitudeDirection u c)) := by
  let T := simonTranslationChartShear (E := V₁) (n := n) A i x
  let z := simonTranslationCovariantTrialJet A a b H p i x
  have he : T z = simonPhysicalFieldJet A a b H p i x := T.apply_symm_apply _
  have hzero : simonAmplitudeValueJet A u (0 : C(Γ,Vec d)) p i x =
      simonDegreeOneAmplitudeDirection u 0 := by
    have hη : fderiv ℝ (fun y : Vec l => (0 : C(Γ,Vec d)) (A.param i y)) x = 0 := by
      change fderiv ℝ (fun _ : Vec l => (0 : Vec d)) x = 0
      exact fderiv_const_apply _
    rw [simonAmplitudeValueJet, hη]
    simp only [ContinuousMap.zero_apply, smul_zero]
    rfl
  have hgrad (j : Fin (n+1)) : simonAmplitudeGradientJet A 0 u (0 : C(Γ,Vec d)) p i x
      (simonBaseCoordinate n j) = p.1 • simonDegreeOneAmplitudeDirection u j.succ := by
    simp only [simonAmplitudeGradientJet, ContinuousMap.zero_apply, ContinuousLinearMap.smulRight_zero]
    change ((0,0,p.1 • (simonBaseCoordinate n j).smulRight u,0,0,0) : 𝒥) =
      p.1 • ((0,0,(simonBaseCoordinate n j).smulRight u,0,0,0) : 𝒥)
    simp only [Prod.smul_mk, smul_zero]
  have hpow : p.1 ^ (k-1) * p.1 = p.1 ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ k)]
  have hCov (c : Fin ((n+1)+1)) :
      fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (T z) (simonDegreeOneAmplitudeDirection u c) =
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
          (simonTranslationCovariantTrialJet A a b H p i x) (simonDegreeOneAmplitudeDirection u c) :=
    degreeOneCovector_chart v hk i x z u c
  refine Fin.cases ?_ (fun j => ?_) c
  · simp only [simonPhysicalAmplitudeChartCoefficient, Fin.cases_zero, hzero, ← he, hCov, mul_assoc]
  · simp only [simonPhysicalAmplitudeChartCoefficient, Fin.cases_succ, hgrad, ← he,
      map_smul, smul_eq_mul, hCov]
    rw [← hpow]
    ring

/-- On a represented jet, the physical coefficient is the chart moment
with its exact radial weight. The background triple may be any three fields. -/
theorem degreeOneAmplitudeCoefficient_eq_moment_of_rep (D : AnnularChartCover A)
    (v : V₁ → NormalSection Γ) (hk : k = l+1)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥)
    (a : Point n → Vec d) (b : Point n → V₁) (H : Point n → C(Γ,Vec d))
    (p : Point n) (z : SimonFluxChartInputs D ι m)
    (hrep : RepresentsTranslationJet D hm ξ z
      (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x))
    (u : V₁) (c : Fin ((n+1)+1)) :
    simonPhysicalAmplitudeCoefficient A D v hk a b H 0 u 0 c p =
      p.1 ^ (Fin.cases (k-1) (fun _ => k) c) * simonWeakDegreeOneMoment D v hk hm ξ u c z := by
  unfold simonPhysicalAmplitudeCoefficient simonWeakDegreeOneMoment
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  rw [simonPhysicalAmplitudeChartCoefficient_degreeOne_eq]
  exact congrArg (fun J : 𝒥 => p.1 ^ (Fin.cases (k-1) (fun _ => k) c) *
    (Real.sqrt (linkChartMetric (A.param (D.index i)) x).det *
      fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (D.index i) x) J
        (simonDegreeOneAmplitudeDirection u c)))
    (hrep i x (simonPrecompactAngularCell_subset_closedBall D i hx)).2.symm

/-- Scalar-amplitude backgrounds use the same test and weights, with the
represented chart jet multiplied by the background amplitude. -/
theorem degreeOneAmplitudeCoefficient_smul_eq_moment_of_rep (D : AnnularChartCover A)
    (v : V₁ → NormalSection Γ) (hk : k = l+1)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥)
    (a : Point n → Vec d) (b : Point n → V₁) (H : Point n → C(Γ,Vec d))
    (p : Point n) (z : SimonFluxChartInputs D ι m)
    (hrep : RepresentsTranslationJet D hm ξ z
      (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x))
    (u : V₁) (c : Fin ((n+1)+1)) (t : ℝ) :
    simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H) 0 u 0 c p =
      p.1 ^ (Fin.cases (k-1) (fun _ => k) c) * simonWeakDegreeOneMoment D v hk hm ξ u c (t • z) := by
  apply degreeOneAmplitudeCoefficient_eq_moment_of_rep
  intro i x hx
  obtain ⟨hreal,hjet⟩ := (hrep.smul t) i x hx
  refine ⟨hreal, hjet.trans ?_⟩
  let T := simonTranslationChartShear (E := V₁) (n := n) A (D.index i) x
  change t • T.symm (simonPhysicalFieldJet A a b H p (D.index i) x) =
    T.symm (simonPhysicalFieldJet A (t • a) (t • b) (t • H) p (D.index i) x)
  exact (T.symm.map_smul _ _).symm.trans
    (congrArg T.symm (simonPhysicalFieldJet_smul a b H t p (D.index i) x).symm)

/-- Differentiating the flux identity as a germ at an interior base point
adds the radial coefficient `k`, one weighted derivative per base direction,
and the negative label-value term. -/
theorem normalizedDegreeOneBalance_eq_scaledEulerFlux (D : AnnularChartCover A)
    (v : V₁ → NormalSection Γ) (hk : k = l+1)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥)
    (a : Point n → Vec d) (b : Point n → V₁) (H : Point n → C(Γ,Vec d)) (u : V₁)
    (z : Point n → SimonFluxChartInputs D ι m) (p : Point n) (dz : Fin (n+1) → SimonFluxChartInputs D ι m)
    (hp : 0 < p.1) (hz : DifferentiableAt ℝ z p)
    (hdz : ∀ j, dz j = p.1 • dirDeriv (coordDir n j) z p)
    (M : Fin ((n+1)+1) → SimonFluxChartInputs D ι m → ℝ)
    (hDiff : ∀ j : Fin (n+1), DifferentiableAt ℝ (M j.succ) (z p))
    (hRep : ∀ᶠ q in 𝓝 p, RepresentsTranslationJet D hm ξ (z q)
      (fun i x => simonTranslationCovariantTrialJet A a b H q (D.index i) x) ∧
      ∀ c, M c (z q) = simonWeakDegreeOneMoment D v hk hm ξ u c (z q)) :
    simonPhysicalTestedBalance A D v hk a b H 0 u 0 p / p.1^(k-1) =
      simonScaledEulerFlux k (fun j => M j.succ) (M 0) (z p,dz) := by
  let C := simonPhysicalAmplitudeCoefficient A D v hk a b H 0 u 0
  let W (j : Fin (n+1)) (q : Point n) := q.1^k * M j.succ (z q)
  have hWeight (c : Fin ((n+1)+1)) : C c =ᶠ[𝓝 p] fun q =>
      q.1^(Fin.cases (k-1) (fun _ => k) c) * M c (z q) := by
    filter_upwards [hRep] with q hq
    rw [hq.2 c]
    exact degreeOneAmplitudeCoefficient_eq_moment_of_rep D v hk hm ξ a b H q _ hq.1 u c
  have hVal : C 0 p = p.1^(k-1) * M 0 (z p) := (hWeight 0).self_of_nhds
  have hD (j : Fin (n+1)) : dirDeriv (coordDir n j) (C j.succ) p = dirDeriv (coordDir n j) (W j) p :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hWeight j.succ).fderiv_eq
  have hScale :
      p.1 ^ k * simonScaledEulerFlux k (fun j => M j.succ) (M 0) (z p,dz) =
        p.1 * (∑ j, dirDeriv (coordDir n j) (W j) p) - p.1 ^ k * M 0 (z p) := by
    calc
      _ = p.1 ^ k * simonScaledEulerFlux k (fun j => M j.succ) (M 0)
          (z p, fun j => p.1 • dirDeriv (coordDir n j) z p) :=
        congrArg (fun f : Fin (n+1) → SimonFluxChartInputs D ι m =>
          p.1 ^ k * simonScaledEulerFlux k (fun j => M j.succ) (M 0) (z p,f)) (funext hdz)
      _ = _ := radialPower_mul_simonScaledEulerFlux k (fun j => M j.succ) (M 0) z hz hDiff
  have hpow : p.1 * p.1^(k-1) = p.1^k := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ k)]
  change ((∑ j, dirDeriv (coordDir n j) (C j.succ) p) - C 0 p) / p.1^(k-1) = _
  apply (div_eq_iff (pow_ne_zero _ hp.ne')).2
  simp only [hVal, hD]
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = p.1 * (∑ j, dirDeriv (coordDir n j) (W j) p) - p.1^k * M 0 (z p) := by
      rw [mul_sub, ← mul_assoc, hpow]
    _ = p.1^k * simonScaledEulerFlux k (fun j => M j.succ) (M 0) (z p,dz) := hScale.symm
    _ = _ := by rw [← hpow]; ring

end
end Schauder.Analyticity
