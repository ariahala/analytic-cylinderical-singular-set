import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceEquation

/-! # The translation balance of the current Taylor remainder -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

open private hasDerivAt_timeSlice hasDerivAt_spaceSlice_fderiv
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
open private timeDerivative_contDiffAt from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiWeakDerivative
open private translationOp_clm_comp from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiGreen

/-- The translation flux of a compact smooth trial scaled by an amplitude,
including the conical volume factor. -/
def simonTranslationTrialFlux (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (u : SimonCompactJacobiTest A hs k K) (j : Fin (n+1)) (w : Vec d)
    (s : ℝ) (p : Point n) : ℝ :=
  simonPhysicalAmplitudeCoefficient A D v hk (s • u.translation)
    (s • u.label) (s • u.field) w 0 0 j.succ p

/-- The trial flux minus its constant and linear terms in the amplitude. -/
def simonTranslationTrialFluxRemainder (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (u : SimonCompactJacobiTest A hs k K) (j : Fin (n+1)) (w : Vec d)
    (s : ℝ) (p : Point n) : ℝ :=
  let F := simonTranslationTrialFlux D v hk u j w
  F s p - F 0 p - s * deriv (fun t => F t p) 0

private theorem physicalTranslationValueCoefficient_eq_zero (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (w : Vec d) (p : Point n) :
    simonPhysicalAmplitudeCoefficient A D v hk a b H w 0 0 0 p = 0 := by
  have hz : p.1⁻¹ • (0 : Vec l →L[ℝ] Vec d) = 0 := by
    ext x : 1
    simp only [smul_apply, zero_apply, smul_zero]
  have hzero (L : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l →L[ℝ] ℝ) :
      L (0,0,0,0,0,0) = 0 := L.map_zero
  simp [simonPhysicalAmplitudeCoefficient, simonPhysicalAmplitudeChartCoefficient,
    simonAmplitudeValueJet, hz, hzero]

variable [CompactSpace Γ]

set_option maxHeartbeats 800000 in
/-- Along a compact trial, subtracting the constant and linear terms of the
physical translation flux gives the complete signed source increment after
taking the scaled divergence and applying the inverse link Gram operator. -/
theorem HasSimonGaugeModelGeometry.eventually_translationSource_sub_model_eq_fluxRemainder
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n)
    (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R) :
    ∀ᶠ s : ℝ in 𝓝 0,
      simonTranslationSource A hs D v hkl (by omega) hcone
          (s • u.translation) (s • u.label) (s • u.field) p =
        simonTranslationSource A hs D v hkl (by omega) hcone
          (0 : Point n → Vec d) (0 : Point n → linkDegreeOneSubspace A k)
          (0 : Point n → C(Γ,Vec d)) p -
        (simonTranslationGramEquiv A hs (by omega) hcone).symm
          (simonJacobiCurrentVector fun w =>
            (∑ j, dirDeriv (coordDir n j) (simonTranslationTrialFluxRemainder D v hkl u j w s) p) /
              p.1^(k-2)) := by
  let F := simonTranslationTrialFlux D v hkl u
  let T (j) (w) (q) := deriv (fun t => F j w t q) 0
  let V (X : Vec d → ℝ) := (simonTranslationGramEquiv A hs (by omega) hcone).symm
    (simonJacobiCurrentVector X)
  let J (C : Fin (n+1) → Vec d → Point n → ℝ) w :=
    (∑ j, dirDeriv (coordDir n j) (C j w) p) / p.1^(k-2)
  have hF (j : Fin (n+1)) (w : Vec d) (q : Point n) (hq : 0 < q.1) :
      ContDiffAt ℝ 2 (F j w).uncurry (0,q) := by
    have hz (i : Fin A.count) :
        ContDiffOn ℝ ∞ (fun x => (0 : C(Γ,Vec d)) (A.param i x)) (A.param i).source :=
      contDiffOn_const
    exact (hg.contDiffAt_simonPhysicalAmplitudeCoefficient hU h₀ hv hkl D u w 0 0 hz j.succ q
      hq).of_le (by simp)
  have hT (j : Fin (n+1)) (w : Vec d) :
      DifferentiableAt ℝ (T j w) p :=
    (timeDerivative_contDiffAt (hF j w p hp.1.1)).differentiableAt (by norm_num)
  have htime (j : Fin (n+1)) (w : Vec d) :
      HasDerivAt (fun t => dirDeriv (coordDir n j) (F j w t) p)
        (dirDeriv (coordDir n j) (T j w) p) 0 := by
    apply hasDerivAt_spaceSlice_fderiv (hF j w p hp.1.1) _ (coordDir n j)
    have hpos : IsOpen {q : Point n | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hpos.mem_nhds (show p ∈ {q : Point n | 0 < q.1} from hp.1.1)] with q hq
    exact (hasDerivAt_timeSlice ((hF j w q hq).differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  have htest (s : ℝ) (w : Vec d) :
      simonPhysicalTestedBalance A D v hkl (s • u.translation) (s • u.label) (s • u.field)
        w 0 0 p / p.1^(k-2) = J (fun j w => F j w s) w := by
    rw [simonPhysicalTestedBalance, physicalTranslationValueCoefficient_eq_zero]
    exact congrArg (fun x : ℝ => x / p.1^(k-2)) (sub_zero _)
  have hscalar (w : Vec d) : HasDerivAt (fun s => J (fun j w => F j w s) w) (J T w) 0 :=
    ((HasDerivAt.fun_sum fun j _ => htime j w).div_const _)
  have hvec : HasDerivAt
      (fun s => simonJacobiCurrentVector (J (fun j w => F j w s)))
      (simonJacobiCurrentVector (J T)) 0 := by
    simpa only [simonJacobiCurrentVector] using
      (HasDerivAt.fun_sum fun i _ => (hscalar (stdOrthonormalBasis ℝ (Vec d) i)).smul_const
        (stdOrthonormalBasis ℝ (Vec d) i))
  have hlin : V (J T) = p.1 • translationOp k u.translation p := by
    have hh := (hg.hasDerivAt_normalizedPhysicalLowBalances hU h₀ hv hcone hk hkl R hK hKR D u p hp).1
    let G := (simonTranslationGramEquiv A hs (by omega) hcone).symm.toContinuousLinearMap
    have he := G.hasFDerivAt.comp_hasDerivAt 0 hvec
    apply he.unique
    change HasDerivAt (fun s => V (J (fun j w => F j w s))) (p.1 • translationOp k u.translation p) 0
    simpa only [htest] using! hh
  let e := stdOrthonormalBasis ℝ (Vec d)
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, ∀ i j, DifferentiableAt ℝ (F j (e i) s) p := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    have hcont : ContinuousAt (fun s : ℝ => (s,p)) 0 := continuousAt_id.prodMk continuousAt_const
    filter_upwards [hcont.tendsto ((hF j (e i) p hp.1.1).eventually (by norm_num))] with s hsm
    change ContDiffAt ℝ 2 (F j (e i)).uncurry (s,p) at hsm
    exact (hsm.differentiableAt (by norm_num)).comp p
      (differentiableAt_const s |>.prodMk differentiableAt_id)
  filter_upwards [hnear] with s hsd
  have hOp : translationOp k (s • u.translation) p = s • translationOp k u.translation p :=
    congrFun (translationOp_clm_comp (k := k) (s • ContinuousLinearMap.id ℝ (Vec d))
      u.translation (u.smoothTranslation.of_le (by simp))) p
  have hOp₀ : translationOp k (0 : Point n → Vec d) p = 0 := by
    have h := congrFun (translationOp_clm_comp (k := k) (0 : Vec d →L[ℝ] Vec d)
      u.translation (u.smoothTranslation.of_le (by simp))) p
    simpa only [Function.comp_def, zero_apply, Pi.zero_def] using h
  have htest₀ (w : Vec d) :
      simonPhysicalTestedBalance A D v hkl (0 : Point n → Vec d)
        (0 : Point n → linkDegreeOneSubspace A k) (0 : Point n → C(Γ,Vec d)) w 0 0 p /
          p.1^(k-2) = J (fun j w => F j w 0) w := by
    have hH : (0 : ℝ) • u.field = (0 : Point n → C(Γ,Vec d)) := by
      funext q
      ext θ : 1
      simp only [Pi.smul_apply, Pi.zero_apply, ContinuousMap.smul_apply, ContinuousMap.zero_apply,
        zero_smul]
    simpa only [hH, zero_smul] using htest 0 w
  have hrecon : simonJacobiCurrentVector (J (fun j w => simonTranslationTrialFluxRemainder D v hkl u j w s)) =
      simonJacobiCurrentVector (J (fun j w => F j w s)) -
        simonJacobiCurrentVector (J (fun j w => F j w 0)) - s • simonJacobiCurrentVector (J T) := by
    simp only [simonJacobiCurrentVector, Finset.smul_sum, ← Finset.sum_sub_distrib, smul_smul]
    apply Finset.sum_congr rfl
    intro i _
    change J (fun j w => simonTranslationTrialFluxRemainder D v hkl u j w s) (e i) • e i =
      J (fun j w => F j w s) (e i) • e i - J (fun j w => F j w 0) (e i) • e i -
        (s * J T (e i)) • e i
    rw [← sub_smul, ← sub_smul]
    congr 1
    have hderiv (j : Fin (n+1)) :
        dirDeriv (coordDir n j) (simonTranslationTrialFluxRemainder D v hkl u j (e i) s) p =
          dirDeriv (coordDir n j) (F j (e i) s) p - dirDeriv (coordDir n j) (F j (e i) 0) p -
            s * dirDeriv (coordDir n j) (T j (e i)) p := by
      have hd₀ : DifferentiableAt ℝ (F j (e i) 0) p :=
        ((hF j (e i) p hp.1.1).differentiableAt (by norm_num)).comp p
          (differentiableAt_const (0 : ℝ) |>.prodMk differentiableAt_id)
      change dirDeriv _ (fun q => F j (e i) s q - F j (e i) 0 q - s * T j (e i) q) p = _
      have hf : F j (e i) s - F j (e i) 0 - (fun q => s * T j (e i) q) =
          fun q => F j (e i) s q - F j (e i) 0 q - s * T j (e i) q := by
        funext q
        simp only [Pi.sub_apply]
      rw [← hf]
      have hd := ((hsd i j).hasFDerivAt.sub hd₀.hasFDerivAt).sub
        ((hT j (e i)).hasFDerivAt.const_mul s)
      simpa only [dirDeriv, sub_apply, smul_apply, smul_eq_mul] using
        congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) hd.fderiv
    simp only [J, hderiv, Finset.sum_sub_distrib, ← Finset.mul_sum, sub_div, mul_div_assoc]
  simp only [simonTranslationSource, htest, htest₀, hOp, hOp₀, smul_zero, zero_sub]
  rw [hrecon, map_sub, map_sub, map_smul, smul_comm p.1]
  change s • (p.1 • translationOp k u.translation p) - V (J (fun j w => F j w s)) =
    -V (J (fun j w => F j w 0)) -
      (V (J (fun j w => F j w s)) - V (J (fun j w => F j w 0)) - s • V (J T))
  rw [hlin]
  abel

end
end Schauder.Analyticity
