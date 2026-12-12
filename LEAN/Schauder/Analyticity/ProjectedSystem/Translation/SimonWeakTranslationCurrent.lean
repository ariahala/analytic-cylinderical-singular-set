import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceVector
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityLocal
import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence

/-! # Weak divergence of the integrated translation Taylor current -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff Distributions InnerProductSpace Topology

noncomputable section

variable {n : ℕ}

/-- Integration by parts on an open subset of the positive-radius base, with
one current for each radial or axial coordinate. -/
private theorem integral_test_mul_coordinate_divergence {Ω : Set (Point n)} (hΩ : IsOpen Ω)
    (J : Fin (n+1) → Point n → ℝ) (hJ : ∀ j, ContDiffOn ℝ 1 (J j) Ω)
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ p in Ω, ∑ j, dirDeriv (coordDir n j) φ p * J j p) =
      -(∫ p in Ω, φ p * ∑ j, dirDeriv (coordDir n j) (J j) p) := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let O : TopologicalSpace.Opens (Point n) := ⟨Ω,hΩ⟩
  let ψ : 𝓓(O, ℝ) := ⟨φ,hφ,hc,hs⟩
  have hcoe : (ψ : Point n → ℝ) = φ := TestFunction.coe_mk
  have hw (j) : TauCeti.HasWeakLineDerivOn volume O (J j)
      (fun p => dirDeriv (coordDir n j) (J j) p) (coordDir n j) :=
    TauCeti.hasWeakFDerivOn_iff.mp ((hJ j).hasWeakFDerivOn_fderiv (μ := volume) (Ω := O)) _
  have hleft (j) : Integrable (fun p => dirDeriv (coordDir n j) φ p * J j p) :=
    TauCeti.integrable_fderiv_smul_of_locallyIntegrableOn (hw j).locallyIntegrableOn ψ _
  have hright (j) : Integrable (fun p => φ p * dirDeriv (coordDir n j) (J j) p) :=
    ψ.integrable_smul (hw j).locallyIntegrableOn_deriv
  have hline (j) (p : Point n) : lineDeriv ℝ φ p (coordDir n j) = dirDeriv (coordDir n j) φ p :=
    (hφ.differentiable (by simp) p).lineDeriv_eq_fderiv
  have hparts (j) : (∫ p in Ω, dirDeriv (coordDir n j) φ p * J j p) =
      -(∫ p in Ω, φ p * dirDeriv (coordDir n j) (J j) p) := by
    have h := (hw j).integral_lineDeriv_smul_eq_neg_integral_smul ψ
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul,
      ← TauCeti.setIntegral_smul_eq_integral_smul] at h
    simpa only [hcoe,hline,smul_eq_mul,O,TopologicalSpace.Opens.coe_mk] using h
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => (hleft j).integrableOn),
    integral_finsetSum _ (fun j _ => (hright j).integrableOn)]
  simp only [hparts,Finset.sum_neg_distrib]

variable {l d k m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {P ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [Fintype ι]

/-- The literal angular area Taylor remainder evaluated on the real
representatives of the chart Sobolev array. -/
def simonTranslationChartMoment (D : AnnularChartCover A) (v : P → NormalSection Γ)
    (hk : k = l+1) (hm : finrank ℝ (Vec l) < 2*(m : ℝ))
    (e : ι → SimonAreaFirstJet P n d l) (j : Fin (n+1)) (w : Vec d)
    (u : SimonFluxChartInputs D ι m) : ℝ :=
  simonTranslationTaylorMoment D v hk j w
    (fun i x => chartBesselRealJet hm (Nat.cast_nonneg m) e (u i) x)

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 1600000

/-- At each positive radius, the independently evaluated scaled Euler expression is the
distributional divergence of the integrated geometric Taylor remainder with its conical
volume weight. The angular fields enter only through their real Sobolev representatives. -/
theorem simonTranslationTaylorMoment_weak
    (D : AnnularChartCover A) (v : P → NormalSection Γ) (hk : k = l+1) (hl : 0 < l)
    (hm : finrank ℝ (Vec l) < 2*(m : ℝ)) (e : ι → SimonAreaFirstJet P n d l) (w : Vec d)
    {δ : ℝ} (M : Fin (n+1) → SimonFluxChartInputs D ι m → ℝ)
    (hM : ∀ j, AnalyticOnNhd ℝ (M j) (ball 0 δ))
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) (hpos : ∀ p ∈ Ω, 0 < p.1)
    (u : Point n → SimonFluxChartInputs D ι m)
    (du : Point n → Fin (n+1) → SimonFluxChartInputs D ι m)
    (hu : ContDiffOn ℝ 1 u Ω) (hsmall : ∀ p ∈ Ω, ‖u p‖ < δ)
    (hdu : ∀ p ∈ Ω, ∀ j, du p j = p.1 • dirDeriv (coordDir n j) u p)
    (hvalue : ∀ p ∈ Ω, ∀ j, M j (u p) = simonTranslationChartMoment D v hk hm e j w (u p))
    (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    (∫ p in Ω, ∑ j, dirDeriv (coordDir n j) φ p *
      (p.1^(k-1) * simonTranslationChartMoment D v hk hm e j w (u p))) =
      -(∫ p in Ω, φ p * (p.1^(k-2) *
        simonScaledEulerFlux (k-1) M (fun _ => 0) (u p,du p))) := by
  let J j (p : Point n) := p.1^(k-1) * M j (u p)
  have hMJ j : ContDiffOn ℝ 1 (fun p => M j (u p)) Ω := by
    intro p hp
    exact (((hM j _ (mem_ball_zero_iff.mpr (hsmall p hp))).contDiffAt (n := 1)).comp
      p (hu.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt
  have hJ j : ContDiffOn ℝ 1 (J j) Ω := (contDiff_fst.contDiffOn.pow _).mul (hMJ j)
  have hid (p : Point n) (hp : p ∈ Ω) :
      (∑ j, dirDeriv (coordDir n j) (J j) p) =
        p.1^(k-2) * simonScaledEulerFlux (k-1) M (fun _ => 0) (u p,du p) := by
    have hd j := ((hMJ j).contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero
    have h := scaled_weighted_divergence_eq_radial_add (hpos p hp) hl hk J
      (fun j q => M j (u q)) (fun j => by simp only [J,show k-1=l by omega]; rfl) hd
    have hE := simonScaledEulerFlux_eq_weightedMomentDivergence (E := SimonFluxChartInputs D ι m) (k-1) M u
      (fun j q => M j (u q)) ((hu.contDiffAt (hΩ.mem_nhds hp)).differentiableAt one_ne_zero)
      (fun j => (hM j _ (mem_ball_zero_iff.mpr (hsmall p hp))).differentiableAt)
      (fun _ => Filter.EventuallyEq.rfl)
    rw [show du p = fun j => p.1 • dirDeriv (coordDir n j) u p from funext (hdu p hp), mul_comm]
    apply (div_eq_iff (pow_ne_zero _ (hpos p hp).ne')).mp
    refine h.trans (Eq.trans ?_ hE.symm)
    rw [show k-1=l by omega]
  calc
    _ = ∫ p in Ω, ∑ j, dirDeriv (coordDir n j) φ p * J j p := by
      apply setIntegral_congr_fun hΩ.measurableSet
      intro p hp
      simp only [J,hvalue p hp]
    _ = _ := (integral_test_mul_coordinate_divergence hΩ J hJ φ hφ hc hs).trans
      (congrArg Neg.neg (setIntegral_congr_fun hΩ.measurableSet (fun p hp => congrArg (φ p * ·) (hid p hp))))

/-- The Gram pairing of the signed source with a basis translation is the negative
scalar Euler divergence in that direction. -/
theorem simonTranslationDivergenceGram_pairing (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hl : 0 < l) (hc : is_minimal_cone_link A) (c : Fin (finrank ℝ (Vec d)) → ℝ)
    (i : Fin (finrank ℝ (Vec d))) :
    ⟪stdOrthonormalBasis ℝ (Vec d) i,
      simonTranslationGramOperator A hs (simonTranslationDivergenceGram A hs hl hc c)⟫_ℝ = -c i := by
  let E := stdOrthonormalBasis ℝ (Vec d)
  let y : EuclideanSpace ℝ (Fin (finrank ℝ (Vec d))) := WithLp.toLp 2 c
  rw [simonTranslationDivergenceGram_apply, ← simonTranslationGramEquiv_apply A hs hl hc,
    map_neg, ContinuousLinearEquiv.apply_symm_apply, inner_neg_right]
  apply congrArg Neg.neg
  change ⟪E i, ∑ j, y j • E j⟫_ℝ = y i
  rw [E.sum_repr_symm, ← E.repr_apply_apply, LinearIsometryEquiv.apply_symm_apply]

/-- Testing the negative inverse-Gram source gives the weighted translation flux
with positive sign, as prescribed by the signed source convention. -/
theorem simonTranslationDivergenceGram_weak
    (D : AnnularChartCover A) (v : P → NormalSection Γ) (hk : k = l+1)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hm : finrank ℝ (Vec l) < 2*(m : ℝ)) (e : ι → SimonAreaFirstJet P n d l)
    {δ : ℝ} (M : Fin (n+1) → Fin (finrank ℝ (Vec d)) → SimonFluxChartInputs D ι m → ℝ)
    (hM : ∀ j i, AnalyticOnNhd ℝ (M j i) (ball 0 δ))
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) (hpos : ∀ p ∈ Ω, 0 < p.1)
    (u : Point n → SimonFluxChartInputs D ι m)
    (du : Point n → Fin (n+1) → SimonFluxChartInputs D ι m)
    (hu : ContDiffOn ℝ 1 u Ω) (hsmall : ∀ p ∈ Ω, ‖u p‖ < δ)
    (hdu : ∀ p ∈ Ω, ∀ j, du p j = p.1 • dirDeriv (coordDir n j) u p)
    (hvalue : ∀ p ∈ Ω, ∀ j i,
      M j i (u p) = simonTranslationChartMoment D v hk hm e j (stdOrthonormalBasis ℝ (Vec d) i) (u p))
    (i : Fin (finrank ℝ (Vec d))) (φ : Point n → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ω) :
    let Q (p : Point n) := simonTranslationDivergenceGram A hsphere hl hcone
      (fun a => simonScaledEulerFlux (k-1) (fun j => M j a) (fun _ => 0) (u p,du p))
    (∫ p in Ω, ∑ j, dirDeriv (coordDir n j) φ p *
      (p.1^(k-1) * simonTranslationChartMoment D v hk hm e j (stdOrthonormalBasis ℝ (Vec d) i) (u p))) =
      ∫ p in Ω, φ p * (p.1^(k-2) * ⟪stdOrthonormalBasis ℝ (Vec d) i,
        simonTranslationGramOperator A hsphere (Q p)⟫_ℝ) := by
  intro Q
  have hp p : ⟪stdOrthonormalBasis ℝ (Vec d) i, simonTranslationGramOperator A hsphere (Q p)⟫_ℝ =
      -simonScaledEulerFlux (k-1) (fun j => M j i) (fun _ => 0) (u p,du p) :=
    simonTranslationDivergenceGram_pairing hsphere hl hcone _ i
  simp only [hp,mul_neg,integral_neg]
  exact simonTranslationTaylorMoment_weak D v hk hl hm e _ (fun j => M j i) (fun j => hM j i)
    hΩ hpos u du hu hsmall hdu (fun p hp j => hvalue p hp j i) φ hφ hc hs

/-- The weighted Gram pairings against compact smooth tests determine every
continuous translation source on the positive-radius base. -/
theorem eqOn_of_weak_translationGram_tests
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hl : 0 < l) (hc : is_minimal_cone_link A)
    {Ω : Set (Point n)} (hΩ : IsOpen Ω) (hpos : ∀ p ∈ Ω, 0 < p.1)
    {Q Q' : Point n → Vec d} (hQ : ContinuousOn Q Ω) (hQ' : ContinuousOn Q' Ω)
    (hTest : ∀ (i : Fin (finrank ℝ (Vec d))) (φ : Point n → ℝ), ContDiff ℝ ∞ φ →
      HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ p in Ω, φ p * (p.1^(k-2) * ⟪stdOrthonormalBasis ℝ (Vec d) i,
        simonTranslationGramOperator A hs (Q p)⟫_ℝ)) =
      ∫ p in Ω, φ p * (p.1^(k-2) * ⟪stdOrthonormalBasis ℝ (Vec d) i,
        simonTranslationGramOperator A hs (Q' p)⟫_ℝ)) : EqOn Q Q' Ω := by
  let B := stdOrthonormalBasis ℝ (Vec d)
  let L := simonTranslationGramEquiv A hs hl hc
  let f (i : Fin (finrank ℝ (Vec d))) (V : Point n → Vec d) (p : Point n) :=
    p.1^(k-2) * ⟪B i,L (V p)⟫_ℝ
  have hcont (i) (V : Point n → Vec d) (hV : ContinuousOn V Ω) : ContinuousOn (f i V) Ω :=
    (continuous_fst.pow _).continuousOn.mul (continuousOn_const.inner (L.continuous.comp_continuousOn hV))
  have heq (i) : EqOn (f i Q) (f i Q') Ω := by
    let F := f i Q - f i Q'
    have hF : ContinuousOn F Ω := (hcont i Q hQ).sub (hcont i Q' hQ')
    have hae : ∀ᵐ p ∂(volume : Measure (Point n)), p ∈ Ω → F p = 0 := by
      apply hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hF.locallyIntegrableOn hΩ.measurableSet)
      intro φ hφ hcompact hsupp
      let O : TopologicalSpace.Opens (Point n) := ⟨Ω,hΩ⟩
      let ψ : 𝓓(O,ℝ) := ⟨φ,hφ,hcompact,hsupp⟩
      have hint (V : Point n → Vec d) (hV : ContinuousOn V Ω) : Integrable (fun p => φ p * f i V p) :=
        ψ.integrable_smul ((hcont i V hV).locallyIntegrableOn hΩ.measurableSet)
      have hres (V : Point n → Vec d) : (∫ p in Ω, φ p * f i V p) = ∫ p, φ p * f i V p :=
        setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by
          rw [image_eq_zero_of_notMem_tsupport (fun h => hp (hsupp h)),zero_mul]
      have ht : (∫ p in Ω, φ p * f i Q p) = ∫ p in Ω, φ p * f i Q' p := hTest i φ hφ hcompact hsupp
      rw [hres,hres] at ht
      simp only [F,Pi.sub_apply,smul_eq_mul,mul_sub,integral_sub (hint Q hQ) (hint Q' hQ'),ht,sub_self]
    have hz : F =ᵐ[volume.restrict Ω] (fun _ => 0) := (ae_restrict_iff' hΩ.measurableSet).mpr hae
    intro p hp
    exact sub_eq_zero.mp (Measure.eqOn_open_of_ae_eq hz hΩ hF continuousOn_const hp)
  intro p hp
  apply L.injective
  apply B.repr.injective
  apply PiLp.ext
  intro i
  rw [B.repr_apply_apply,B.repr_apply_apply]
  exact mul_left_cancel₀ (pow_ne_zero (k-2) (hpos p hp).ne') (heq i hp)

end
end Schauder.Analyticity
