import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylor

/-! # Local affine cancellation for the signed translation source -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {U : Set (linkDegreeOneSubspace A k)} {K : Set (Point n)}

/-- The physical center flux at amplitude one minus its affine Taylor polynomial at zero,
including the radial volume factor. -/
def simonTranslationWeightedFluxRemainder (D : AnnularChartCover A)
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hkl : k = l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (j : Fin (n+1)) (w : Vec d) (p : Point n) : ℝ :=
  let F (s : ℝ) := simonPhysicalAmplitudeCoefficient A D v hkl
    (s • a) (s • b) (s • H) w 0 0 j.succ p
  F 1 - F 0 - deriv F 0

open private hasDerivAt_timeSlice hasDerivAt_spaceSlice_fderiv
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation
open private timeDerivative_contDiffAt from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiWeakDerivative
open private physicalTranslationValueCoefficient_eq_zero
  from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceTaylorBalance

variable [CompactSpace Γ]

set_option maxHeartbeats 900000 in
/-- Differentiation of the integrated physical translation flux at the reference cylinder
recovers the translation operator under weighted divergence. -/
theorem HasSimonGaugeModelGeometry.divergence_translationTrialFlux_deriv_zero
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkl : k = l+1) (R : ℝ)
    (hK : IsCompact K) (hKR : K ⊆ Ioo 0 R ×ˢ ball 0 R) (D : AnnularChartCover A)
    (u : SimonCompactJacobiTest A hs k K) (p : Point n)
    (hp : p ∈ Ioo (0 : ℝ) R ×ˢ ball (0 : Vec n) R) :
    let T j w q := deriv (fun t => simonTranslationTrialFlux D v hkl u j w t q) 0
    (∀ j w, DifferentiableAt ℝ (T j w) p) ∧
      (simonTranslationGramEquiv A hs (by omega) hcone).symm
        (simonJacobiCurrentVector fun w =>
          (∑ j, dirDeriv (coordDir n j) (T j w) p) / p.1^(k-2)) =
        p.1 • translationOp k u.translation p := by
  intro T
  let F := simonTranslationTrialFlux D v hkl u
  have hF (j : Fin (n+1)) (w : Vec d) (q : Point n) (hq : 0 < q.1) :
      ContDiffAt ℝ 2 (F j w).uncurry (0,q) := by
    have hz (i : Fin A.count) :
        ContDiffOn ℝ ∞ (fun x => (0 : C(Γ,Vec d)) (A.param i x)) (A.param i).source :=
      contDiffOn_const
    exact (hg.contDiffAt_simonPhysicalAmplitudeCoefficient hU h₀ hv hkl D u w 0 0 hz j.succ q
      hq).of_le (by simp)
  refine ⟨fun j w => (timeDerivative_contDiffAt (hF j w p hp.1.1)).differentiableAt (by norm_num), ?_⟩
  have htime (j : Fin (n+1)) (w : Vec d) :
      HasDerivAt (fun t => dirDeriv (coordDir n j) (F j w t) p)
        (dirDeriv (coordDir n j) (T j w) p) 0 := by
    apply hasDerivAt_spaceSlice_fderiv (hF j w p hp.1.1) _ (coordDir n j)
    have hpos : IsOpen {q : Point n | 0 < q.1} := isOpen_lt continuous_const continuous_fst
    filter_upwards [hpos.mem_nhds (show p ∈ {q : Point n | 0 < q.1} from hp.1.1)] with q hq
    exact (hasDerivAt_timeSlice ((hF j w q hq).differentiableAt (by norm_num))).differentiableAt.hasDerivAt
  let G := (simonTranslationGramEquiv A hs (by omega) hcone).symm.toContinuousLinearMap
  let E (s : ℝ) (w : Vec d) := (∑ j, dirDeriv (coordDir n j) (F j w s) p) / p.1^(k-2)
  let L (w : Vec d) := (∑ j, dirDeriv (coordDir n j) (T j w) p) / p.1^(k-2)
  have hscalar (w : Vec d) : HasDerivAt (fun s => E s w) (L w) 0 :=
    (HasDerivAt.fun_sum fun j _ => htime j w).div_const _
  have hvec : HasDerivAt (fun s => simonJacobiCurrentVector (E s)) (simonJacobiCurrentVector L) 0 := by
    simpa only [simonJacobiCurrentVector] using
      (HasDerivAt.fun_sum fun i _ => (hscalar (stdOrthonormalBasis ℝ (Vec d) i)).smul_const
        (stdOrthonormalBasis ℝ (Vec d) i))
  apply (G.hasFDerivAt.comp_hasDerivAt 0 hvec).unique
  have htest (s : ℝ) (w : Vec d) :
      simonPhysicalTestedBalance A D v hkl (s • u.translation) (s • u.label) (s • u.field)
        w 0 0 p / p.1^(k-2) = E s w := by
    rw [simonPhysicalTestedBalance, physicalTranslationValueCoefficient_eq_zero,sub_zero]
    rfl
  simpa only [htest] using!
    (hg.hasDerivAt_normalizedPhysicalLowBalances hU h₀ hv hcone hk hkl R hK hKR D u p hp).1

end
end Schauder.Analyticity
