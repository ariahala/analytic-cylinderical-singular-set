import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationFullFlux
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityCutoff

/-! # The affine translation current on smooth admissible trials -/

namespace Schauder.Analyticity
open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff InnerProductSpace Topology
noncomputable section

variable {l d k n s b₀ : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖=1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 768
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2300000

private theorem affine_amplitude_small {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {δ : ℝ} (hδ : 0 < δ) (x : X) : ∀ᶠ t : ℝ in 𝓝 0, ‖t • x‖ < δ :=
  (isOpen_lt (continuous_id.smul continuous_const).norm continuous_const).mem_nhds
    (by change ‖(0:ℝ) • x‖ < δ; simpa only [zero_smul,norm_zero] using hδ)

private theorem affine_zero_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (x : X) :
    (0:ℝ) • x = 0 := zero_smul ℝ x

private theorem affine_amplitude_deriv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (x : X) (C a : ℝ) (L : X →L[ℝ] ℝ) (M : X → ℝ) (hM : HasFDerivAt (𝕜 := ℝ) M 0 0)
    (F : ℝ → ℝ) (hF : F =ᶠ[𝓝 0] fun t : ℝ => a * (C + L (t • x) + M (t • x))) :
    deriv F 0 = a * L x := by
  have h : HasDerivAt (fun t : ℝ => t • x) x 0 := by
    simpa only [id_eq,one_smul] using (hasDerivAt_id (0:ℝ)).smul_const x
  have hM' : HasFDerivAt (𝕜 := ℝ) M 0 ((0:ℝ) • x) := by simpa only [zero_smul] using hM
  have hD := ((((L.hasFDerivAt.comp_hasDerivAt 0 h).const_add C).add
    (hM'.comp_hasDerivAt 0 h)).const_mul a)
  simpa only [Function.comp_def,zero_apply,add_zero] using (hD.congr_of_eventuallyEq hF).deriv

open private translationCoefficient_congr_germ translationOp_congr_germ
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationDivergenceIdentityLocal

/-- The affine angular area current recovers the model translation operator
under normalized weighted divergence. The identity is local and holds at
any amplitude of the trial. -/
theorem HasSimonGaugeModelGeometry.weakTranslationAffine_smooth
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (chart : NormalizedLinkChart A k) (D : AnnularChartCover A) (hk : k=l+1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (hm : finrank ℝ (Vec l) < 2*((s+1:ℕ):ℝ))
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ t, simonFluxJetCoordinates e z t • ξ t = z)
    (i : Fin (finrank ℝ (Vec d))) (c : Fin (n+1) → ℝ)
    (L : Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) →L[ℝ] ℝ)
    (M : Fin (n+1) → SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1) → ℝ)
    (hM₀ : ∀ j, M j 0 = 0) (hM' : ∀ j, HasFDerivAt (𝕜 := ℝ) (M j) 0 0)
    {δ : ℝ} (hδ : 0 < δ)
    (hfull : ∀ j x, ‖x‖ < δ →
      (∀ a y, y ∈ closedBall (D.center a) (D.radius a) → ∀ t,
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)).re : ℂ) =
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) y (x a t)) →
      simonWeakTranslationFullMoment D v hk hm ξ j (stdOrthonormalBasis ℝ (Vec d) i) x =
        c j + L j x + M j x)
    {R : ℝ} (T : SimonTranslationTrial A hs k n R) {p : Point n} (hp : p ∈ cylinder n R) :
    (l : ℝ) * (c 0 + L 0 (T.jetInput D e hm p)) + ∑ j, L j (T.baseInput D e hm p j) =
      ⟪stdOrthonormalBasis ℝ (Vec d) i,
        simonTranslationGramOperator A hs (p.1 • translationOp k T.center p)⟫_ℝ := by
  let B := stdOrthonormalBasis ℝ (Vec d)
  let w := B i
  let X := SimonFluxChartInputs D (SimonFluxCoordinate b₀ n d l) (s+1)
  let u := T.jetInput D e hm
  let C (j : Fin (n+1)) (q : Point n) (t : ℝ) := simonPhysicalAmplitudeCoefficient A D v hk
    (t • T.center) (t • T.label) (t • T.field) w 0 0 j.succ q
  have hop : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hexp j q (hq : q ∈ cylinder n R) t (ht : ‖t • u q‖ < δ) :
      C j q t = q.1^(k-1) * (c j + L j (t • u q) + M j (t • u q)) := by
    have hrep := (T.represents_jetInput D e hm ξ hξ hq).smul t
    exact (T.amplitudeCoefficient_eq_fullMoment D v hk e hm ξ hξ hq j w t).trans
      (congrArg (q.1^(k-1) * ·) (hfull j _ ht (fun a x hx => (hrep a x hx).1)))
  have hd j q (hq : q ∈ cylinder n R) : deriv (C j q) 0 = q.1^(k-1) * L j (u q) := by
    apply affine_amplitude_deriv (u q) (c j) _ (L j) (M j) (hM' j)
    exact (affine_amplitude_small (X := X) hδ (u q)).mono (hexp j q hq)
  have hconst : c 0 = 0 := by
    let z : chart.domain := ⟨0,chart.zero_mem⟩
    have h₀v : v z.val = (chart.height z).val := hv.trans chart.height_zero.symm
    have hz : C 0 p 0 = 0 := by
      change simonPhysicalAmplitudeCoefficient A D v hk ((0:ℝ) • T.center) ((0:ℝ) • T.label)
        ((0:ℝ) • T.field) w 0 0 (0 : Fin (n+1)).succ p = 0
      simp only [zero_smul]
      exact hg.translationCoefficient_constantCylinder hU D hk (by omega) 0 z.val h₀ (chart.height z)
        (chart.minimal z) h₀v w _ p
    have hux : (0:ℝ) • u p = 0 := affine_zero_smul (X := X) (u p)
    have he := hexp 0 p hp 0 (by simpa only [hux,norm_zero] using hδ)
    simp only [hux,map_zero,hM₀,add_zero,hz] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (pow_ne_zero _ hp.1.1.ne')
  obtain ⟨K,hK,hKR,V,ha,hb,hH⟩ := exists_simonCompactJacobiTest_germ hop T.center T.label T.field
    T.heightSection T.smoothCenter T.smoothLabel T.smoothFieldChart T.heightSection_eq T.high hp
  let W (j : Fin (n+1)) (w' : Vec d) (q : Point n) := deriv (fun t =>
    simonTranslationTrialFlux D v hk V j w' t q) 0
  have hnear j : W j w =ᶠ[𝓝 p] fun q => q.1^l * L j (u q) := by
    filter_upwards [hop.mem_nhds hp,ha.eventually_nhds,hb.eventually_nhds,hH.eventually_nhds]
      with q hq hqa hqb hqH
    have he (t : ℝ) : simonTranslationTrialFlux D v hk V j w t q = C j q t :=
      translationCoefficient_congr_germ D hk (hqa.mono fun _ h => congrArg (t • ·) h)
        (hqb.mono fun _ h => congrArg (t • ·) h) (hqH.mono fun _ h => congrArg (t • ·) h) w j
    change deriv _ 0 = _
    simp only [he,hd j q hq,show k-1=l by omega]
  obtain ⟨_,hlin⟩ := hg.divergence_translationTrialFlux_deriv_zero hU h₀ hv hcone (by omega) hk
    R hK hKR D V p hp
  let a (w' : Vec d) := (∑ j, dirDeriv (coordDir n j) (W j w') p) / p.1^(k-2)
  let G := simonTranslationGramEquiv A hs hl hcone
  change G.symm (simonJacobiCurrentVector a) = p.1 • translationOp k V.translation p at hlin
  rw [translationOp_congr_germ ha] at hlin
  have hvect := congrArg (fun z => G z) hlin
  rw [G.apply_symm_apply] at hvect
  have hei : ⟪w,G (p.1 • translationOp k T.center p)⟫_ℝ = a w := by
    rw [← hvect]
    let y : EuclideanSpace ℝ (Fin (finrank ℝ (Vec d))) := WithLp.toLp 2 (fun j => a (B j))
    change ⟪B i, ∑ j, y j • B j⟫_ℝ = y i
    rw [B.sum_repr_symm,← B.repr_apply_apply,LinearIsometryEquiv.apply_symm_apply]
  have hu : DifferentiableAt ℝ u p := (T.jetInput_derivative D e hm hp 0).1
  have htest := scaled_weighted_divergence_eq_radial_add hp.1.1 hl hk (fun j => W j w)
    (fun j q => L j (u q)) hnear (fun j => (L j).differentiableAt.comp p hu)
  change a w = _ at htest
  have hcol j : L j (T.baseInput D e hm p j) =
      p.1 * dirDeriv (coordDir n j) (fun q => L j (u q)) p := by
    rw [(T.jetInput_derivative D e hm hp j).2, map_smul,smul_eq_mul]
    exact congrArg (p.1 * ·) (congrArg (fun F : Point n →L[ℝ] ℝ => F (coordDir n j))
      (((L j).hasFDerivAt.comp p hu.hasFDerivAt).fderiv)).symm
  change _ = ⟪w,G (p.1 • translationOp k T.center p)⟫_ℝ
  rw [hei,htest,hconst,zero_add]
  simp only [hcol,Finset.mul_sum,u]

end
end Schauder.Analyticity
