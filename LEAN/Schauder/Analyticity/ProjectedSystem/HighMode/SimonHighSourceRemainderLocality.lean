import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighBaseCurrentEstimate

/-! # Locality of the normalized high Euler amplitude components -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The base divergence part of the normalized high Euler amplitude. -/
def simonHighEulerBaseAmplitude (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (η : SmoothNormalSection A) (t : ℝ) : ℝ :=
  (∑ j : Fin (n + 1), dirDeriv (coordDir n j) (simonPhysicalAmplitudeCoefficient A D v hk
    (t • a) (t • b) (t • H) 0 0 (simonJacobiFixedField A η) j.succ) p) / p.1 ^ (k - 2)

/-- The zero column of the normalized high Euler amplitude. -/
def simonHighEulerZeroAmplitude (A : LinkAtlas l Γ) (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (η : SmoothNormalSection A) (t : ℝ) : ℝ :=
  simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H) 0 0
    (simonJacobiFixedField A η) 0 p / p.1 ^ (k - 2)

section Germ

variable {a a' : Point n → Vec d} {b b' : Point n → linkDegreeOneSubspace A k}
  {H H' : Point n → C(Γ, Vec d)} {p : Point n}

/-- The chart jet and its local regularity tests depend only on the germs of
the three background fields at the base point. -/
theorem simonPhysicalFieldJet_eventuallyEq (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b')
    (hH : H =ᶠ[𝓝 p] H') :
    ∀ᶠ q in 𝓝 p, ∀ i x, simonPhysicalFieldJet A a b H q i x = simonPhysicalFieldJet A a' b' H' q i x := by
  filter_upwards [ha.eventually_nhds, hb.eventually_nhds, hH.eventually_nhds] with q haq hbq hHq
  change a =ᶠ[𝓝 q] a' at haq
  change b =ᶠ[𝓝 q] b' at hbq
  change H =ᶠ[𝓝 q] H' at hHq
  intro i x
  have he : (fun y => H y (A.param i x)) =ᶠ[𝓝 q] fun y => H' y (A.param i x) :=
    hHq.mono fun y hy => congrArg (fun f : C(Γ, Vec d) => f (A.param i x)) hy
  simp only [simonPhysicalFieldJet, haq.fderiv_eq, hbq.fderiv_eq, hbq.eq_of_nhds,
    hHq.eq_of_nhds, he.fderiv_eq]

/-- The covariant trial jet is local in all three base fields. -/
theorem simonTranslationCovariantTrialJet_eventuallyEq (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b')
    (hH : H =ᶠ[𝓝 p] H') :
    ∀ᶠ q in 𝓝 p, ∀ i x, simonTranslationCovariantTrialJet A a b H q i x =
      simonTranslationCovariantTrialJet A a' b' H' q i x :=
  (simonPhysicalFieldJet_eventuallyEq (A := A) ha hb hH).mono fun _ he i x =>
    congrArg (simonTranslationChartShear A i x).symm (he i x)

/-- The differentiated base remainder depends only on the germs of the
background trial data at the base point. -/
theorem simonHighBaseDivergenceRemainder_congr_germ (hk : k = l + 1)
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H')
    (i : Fin A.count) (x : Vec l) (w : Vec d) :
    simonHighBaseDivergenceRemainder v hk a b H p i x w =
      simonHighBaseDivergenceRemainder v hk a' b' H' p i x w := by
  have hC (j : Fin (n + 1)) : (fun q => simonHighBaseCurrentRemainder v hk j i x
      (simonTranslationCovariantTrialJet A a b H q i x) w) =ᶠ[𝓝 p]
      fun q => simonHighBaseCurrentRemainder v hk j i x
        (simonTranslationCovariantTrialJet A a' b' H' q i x) w :=
    (simonTranslationCovariantTrialJet_eventuallyEq (A := A) ha hb hH).mono fun _ he =>
      congrArg (fun z => simonHighBaseCurrentRemainder v hk j i x z w) (he i x)
  simp only [simonHighBaseDivergenceRemainder, dirDeriv, (hC 0).eq_of_nhds, (hC _).fderiv_eq]

/-- Passing to a compact cutoff equal to the trial near the base point
preserves each normalized Euler amplitude as a function of amplitude. -/
theorem simonHighEulerAmplitudeComponents_congr_germ (D : AnnularChartCover A) (hk : k = l + 1)
    (ha : a =ᶠ[𝓝 p] a') (hb : b =ᶠ[𝓝 p] b') (hH : H =ᶠ[𝓝 p] H') (η : SmoothNormalSection A) :
    simonHighEulerBaseAmplitude A D v hk a b H p η = simonHighEulerBaseAmplitude A D v hk a' b' H' p η ∧
    simonHighEulerZeroAmplitude A D v hk a b H p η = simonHighEulerZeroAmplitude A D v hk a' b' H' p η := by
  have hCoeff (t : ℝ) (c : Fin ((n + 1) + 1)) :
      simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H) 0 0 (simonJacobiFixedField A η) c =ᶠ[𝓝 p]
        simonPhysicalAmplitudeCoefficient A D v hk (t • a') (t • b') (t • H') 0 0 (simonJacobiFixedField A η) c := by
    apply (simonPhysicalFieldJet_eventuallyEq (A := A)
      (ha.mono fun _ he => congrArg (t • ·) he) (hb.mono fun _ he => congrArg (t • ·) he)
      (hH.mono fun _ he => congrArg (t • ·) he)).mono
    intro q hq
    change ∀ i x, simonPhysicalFieldJet A (t • a) (t • b) (t • H) q i x =
      simonPhysicalFieldJet A (t • a') (t • b') (t • H') q i x at hq
    simp only [simonPhysicalAmplitudeCoefficient, simonPhysicalAmplitudeChartCoefficient, hq]
  constructor
  · funext t
    simp only [simonHighEulerBaseAmplitude, dirDeriv, (hCoeff t _).fderiv_eq]
  · funext t
    simp only [simonHighEulerZeroAmplitude, (hCoeff t 0).eq_of_nhds]

end Germ

private theorem differentiableAt_dirDeriv_spaceSlice {f : ℝ × Point n → ℝ} {p : Point n}
    (hf : ContDiffAt ℝ 2 f (0, p)) (e : Point n) :
    DifferentiableAt ℝ (fun t => dirDeriv e (fun q => f (t,q)) p) 0 := by
  let g (t : ℝ) := fderiv ℝ f (t,p) ((0 : ℝ), e)
  have hg : ContDiffAt ℝ 1 g 0 := by
    have hD : ContDiffAt ℝ 1 (fderiv ℝ f) ((0 : ℝ), p) := hf.fderiv_right (by norm_num)
    exact (hD.comp 0 (f := fun t : ℝ => (t,p))
      (contDiffAt_id.prodMk contDiffAt_const)).clm_apply contDiffAt_const
  apply (hg.differentiableAt one_ne_zero).congr_of_eventuallyEq
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ContDiffAt ℝ 2 f (t,p) :=
    (continuous_id.prodMk continuous_const).continuousAt.tendsto (hf.eventually (by simp))
  filter_upwards [hnear] with t ht
  change fderiv ℝ (fun q => f (t,q)) p e = g t
  have hd := (ht.differentiableAt (by simp)).hasFDerivAt.comp p
    (hasFDerivAt_prodMk_right (𝕜 := ℝ) t p)
  exact congrArg (fun L : Point n →L[ℝ] ℝ => L e) hd.fderiv

variable [CompactSpace Γ]

/-- Both parts of the high Euler amplitude are differentiable at zero for any
local trial agreeing near the point with a smooth compact test. -/
theorem HasSimonGaugeModelGeometry.differentiableAt_highEulerAmplitudeComponents_of_germ
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hk : k = l + 1) (D : AnnularChartCover A) (u : SimonCompactJacobiTest A hs k K)
    {a : Point n → Vec d} {b : Point n → linkDegreeOneSubspace A k} {H : Point n → C(Γ, Vec d)}
    {p : Point n} (hp : 0 < p.1) (η : SmoothNormalSection A)
    (ha : u.translation =ᶠ[𝓝 p] a) (hb : u.label =ᶠ[𝓝 p] b) (hH : u.field =ᶠ[𝓝 p] H) :
    DifferentiableAt ℝ (simonHighEulerBaseAmplitude A D v hk a b H p η) 0 ∧
    DifferentiableAt ℝ (simonHighEulerZeroAmplitude A D v hk a b H p η) 0 := by
  obtain ⟨hB, hC⟩ := simonHighEulerAmplitudeComponents_congr_germ (v := v) D hk ha hb hH η
  rw [← hB, ← hC]
  let F (c : Fin ((n + 1) + 1)) (z : ℝ × Point n) := simonPhysicalAmplitudeCoefficient A D v hk
    (z.1 • u.translation) (z.1 • u.label) (z.1 • u.field) 0 0 (simonJacobiFixedField A η) c z.2
  have hF (c : Fin ((n + 1) + 1)) : ContDiffAt ℝ 2 (F c) (0,p) := by
    have hη (i : Fin A.count) : ContDiffOn ℝ ∞ (fun x => simonJacobiFixedField A η (A.param i x))
        (A.param i).source := contDiffOn_infty.mpr (η.property i)
    exact (hg.contDiffAt_simonPhysicalAmplitudeCoefficient hU h₀ hv hk D u 0 0
      (simonJacobiFixedField A η) hη c p hp).of_le (by simp)
  have hBdiff (j : Fin (n + 1)) : DifferentiableAt ℝ
      (fun t => dirDeriv (coordDir n j) (fun q => F j.succ (t,q)) p) 0 :=
    differentiableAt_dirDeriv_spaceSlice (hF j.succ) (coordDir n j)
  constructor
  · exact (DifferentiableAt.fun_sum fun j _ => hBdiff j).div_const _
  · have hinc : DifferentiableAt ℝ (fun t : ℝ => (t,p)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const p)
    have hzero : DifferentiableAt ℝ (fun t : ℝ => F 0 (t,p)) 0 :=
      ((hF 0).differentiableAt (by simp)).fun_comp' 0 hinc
    exact hzero.div_const _

end
end Schauder.Analyticity
