import Schauder.Analyticity.ProjectedSystem.WeakSpineEquations.WeakCoordinateDivergence
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAreaJacobi
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalBalanceJacobi

/-! # Differentiating a smooth scalar balance represented by weak physical tests -/

namespace Schauder.Analyticity
open MeasureTheory Filter Set
open scoped Distributions ContDiff Topology
noncomputable section

open private hasDerivAt_timeSlice hasDerivAt_spaceSlice_fderiv
  from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraphVariation

private theorem timeDerivative_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f.uncurry (0,p)) :
    ContDiffAt ℝ 1 (fun q => deriv (fun s => f s q) 0) p := by
  have h := ((hf.fderiv_right (m := 1) (by norm_num)).clm_apply
    (contDiffAt_const (c := ((1:ℝ),(0:E))))).comp p (f := fun q => ((0:ℝ),q))
    (contDiffAt_const.prodMk contDiffAt_id)
  apply h.congr_of_eventuallyEq
  filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.tendsto (hf.eventually (by norm_num))]
    with q hq
  change ContDiffAt ℝ 2 f.uncurry (0,q) at hq
  exact (hasDerivAt_timeSlice (hq.differentiableAt (by norm_num))).deriv

private theorem hasDerivAt_setIntegral_compact_base {n : ℕ} {F : ℝ → Point n → ℝ} {K : Set (Point n)}
    (hK : IsCompact K) (hF : ∀ p ∈ K, ContDiffAt ℝ 1 F.uncurry (0,p)) :
    HasDerivAt (fun s => ∫ p in K, F s p) (∫ p in K, deriv (fun s => F s p) 0) 0 := by
  let O := {z | ContDiffAt ℝ 1 F.uncurry z}
  have hO : IsOpen O := isOpen_iff_mem_nhds.mpr fun z hz =>
    (show ContDiffAt ℝ 1 F.uncurry z from hz).eventually (by decide)
  have hprod : ({0} : Set ℝ) ×ˢ K ⊆ O := by
    rintro ⟨t,z⟩ ⟨ht,hz⟩
    exact (show t = 0 from ht) ▸ hF z hz
  obtain ⟨u,w,hu,_,h₀,hw,huw⟩ := generalized_tube_lemma isCompact_singleton hK hO hprod
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := F)
    (hu.mem_nhds (h₀ (mem_singleton 0))) hK hK.measure_lt_top.ne Subset.rfl
    (fun z hz => (show ContDiffAt ℝ 1 F.uncurry z from huw ⟨hz.1,hw hz.2⟩).contDiffWithinAt)
  let T := fun p => fderiv ℝ (fun t => F t p) 0
  have he : (∫ p in K, T p) 1 = ∫ p in K, T p 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm T).symm
  exact h.hasDerivAt.congr_deriv he

/-- A classical divergence-minus-source balance has a unique linearization
on an open cylinder. It is enough to know the first variation of its weak
action on every smooth compact scalar amplitude. Smoothness of the actual
flux gives the required interchange of time and spatial derivatives. -/
theorem hasDerivAt_div_sub_source_of_compactTestActions {n : ℕ} {V : Set (Point n)} (hV : IsOpen V)
    (F : Fin (n+1) → ℝ → Point n → ℝ) (S : ℝ → Point n → ℝ) (M : Point n → ℝ)
    (hF : ∀ j p, p ∈ V → ContDiffAt ℝ 2 (F j).uncurry (0,p))
    (hS : ∀ p ∈ V, ContDiffAt ℝ 2 S.uncurry (0,p)) (hM : ContinuousOn M V)
    (hw : ∀ (φ : Point n → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      HasDerivAt (fun s => ∫ p in V, φ p * S s p + ∑ j, dirDeriv (coordDir n j) φ p * F j s p)
        (-(∫ p in V, φ p * M p)) 0) :
    ∀ p ∈ V, HasDerivAt (fun s => (∑ j, dirDeriv (coordDir n j) (F j s) p) - S s p) (M p) 0 := by
  let : (volume : Measure (Point n)).IsAddHaarMeasure := by
    change ((volume : Measure ℝ).prod (volume : Measure (Vec n))).IsAddHaarMeasure
    infer_instance
  let G j p := deriv (fun t => F j t p) 0
  let B p := deriv (fun t => S t p) 0
  have hg (j) : ContDiffOn ℝ 1 (G j) V :=
    fun p hp => (timeDerivative_contDiffAt (hF j p hp)).contDiffWithinAt
  have hb : ContinuousOn B V :=
    fun p hp => (timeDerivative_contDiffAt (hS p hp)).continuousAt.continuousWithinAt
  have ht {Y : ℝ → Point n → ℝ} {p : Point n} (hy : ContDiffAt ℝ 2 Y.uncurry (0,p)) :
      HasDerivAt (fun t => Y t p) (deriv (fun t => Y t p) 0) 0 := by
    have h : DifferentiableAt ℝ (fun t : ℝ => (t,p)) 0 :=
      differentiableAt_id.prodMk (differentiableAt_const p)
    exact ((hy.differentiableAt (by norm_num)).comp (0 : ℝ) h).hasDerivAt
  have he := sum_directionalDerivative_eq_of_weak_divergence (coordDir n) hV G hg (fun p => M p + B p) (hM.add hb) (by
      intro φ hφ hc hsupp
      let K := tsupport φ
      let D (j : Fin (n+1)) := dirDeriv (coordDir n j) φ
      let J (s : ℝ) (p : Point n) := φ p * S s p + ∑ j, D j p * F j s p
      have hD j : ContDiff ℝ 1 (D j) := (hφ.fderiv_right (by simp)).clm_apply contDiff_const
      have hJ (p) (hp : p ∈ K) : ContDiffAt ℝ 1 J.uncurry (0,p) := by
        apply (((hφ.contDiffAt.comp _ contDiffAt_snd).of_le (by simp)).mul ((hS p (hsupp hp)).of_le (by norm_num))).add
        exact ContDiffAt.sum fun j _ => ((hD j).contDiffAt.comp _ contDiffAt_snd).mul ((hF j p (hsupp hp)).of_le (by norm_num))
      have hzero {p} (hp : p ∉ K) : φ p = 0 ∧ ∀ j, D j p = 0 :=
        ⟨image_eq_zero_of_notMem_tsupport hp,fun j => by simp [D,dirDeriv,fderiv_of_notMem_tsupport ℝ hp]⟩
      have hres {f : Point n → ℝ} (hf : ∀ p ∉ K, f p = 0) :
          (∫ p in V, f p) = ∫ p in K, f p := setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
            hV.measurableSet hsupp (fun p hp => hf p hp.2)
      have hcut (s) : (∫ p in V, J s p) = ∫ p in K, J s p := hres fun p hp => by simp [J,(hzero hp).1,(hzero hp).2]
      have hd (p) (hp : p ∈ K) : deriv (fun s => J s p) 0 = φ p * B p + ∑ j, D j p * G j p := by
        exact (((ht (hS p (hsupp hp))).const_mul (φ p)).add
          (HasDerivAt.fun_sum fun j _ => (ht (hF j p (hsupp hp))).const_mul (D j p))).deriv
      have h₁ := hasDerivAt_setIntegral_compact_base hc hJ
      have h₂ := hw φ hφ hc hsupp
      change HasDerivAt (fun s => ∫ p in V, J s p) _ 0 at h₂
      simp_rw [hcut] at h₂
      have eq := h₁.unique h₂
      rw [setIntegral_congr_fun hc.measurableSet hd] at eq
      have hInt {f : Point n → ℝ} (hf : ContinuousOn f K) : IntegrableOn f K :=
        hf.integrableOn_compact hc
      have iB : IntegrableOn (fun p => φ p * B p) K :=
        hInt (hφ.continuous.continuousOn.mul (hb.mono hsupp))
      have iM : IntegrableOn (fun p => φ p * M p) K :=
        hInt (hφ.continuous.continuousOn.mul (hM.mono hsupp))
      have iG : IntegrableOn (fun p => ∑ j, D j p * G j p) K :=
        hInt (continuousOn_finsetSum Finset.univ fun j _ =>
          (hD j).continuous.continuousOn.mul ((hg j).continuousOn.mono hsupp))
      change (∫ p in K, φ p * B p + ∑ j, D j p * G j p) = _ at eq
      rw [integral_add iB iG,hres (f := fun p => φ p * M p) (fun p hp => by simp [(hzero hp).1])] at eq
      change (∫ p in V, ∑ j, D j p * G j p) = -(∫ p in V, φ p * (M p + B p))
      rw [hres (fun p hp => by simp [(hzero hp).2]),hres (fun p hp => by simp [(hzero hp).1])]
      simp_rw [mul_add]
      rw [integral_add iM iB]
      linarith)
  intro p hp
  have hj (j) : HasDerivAt (fun s => dirDeriv (coordDir n j) (F j s) p)
      (dirDeriv (coordDir n j) (G j) p) 0 :=
    hasDerivAt_spaceSlice_fderiv (hF j p hp) (Filter.Eventually.mono (show ∀ᶠ q in 𝓝 p, q ∈ V from hV.mem_nhds hp)
      fun q hq => ht (hF j q hq)) _
  apply ((HasDerivAt.fun_sum fun j _ => hj j).sub (ht (hS p hp))).congr_deriv
  change (∑ j, fderiv ℝ (G j) p (coordDir n j)) - B p = M p
  rw [he p hp]; ring

/-- Dividing the fixed-point Euler balance by its radial density preserves
the classical linearization with the same weight removed. -/
theorem hasDerivAt_unweight_radialBalance {f : ℝ → ℝ} {r t L : ℝ}
    (hr : 0 < r) (m : ℕ) (h : HasDerivAt f (r^m * L) t) :
    HasDerivAt (fun s => f s / r^m) L t := by
  simpa only [mul_comm (r^m) L, mul_div_cancel_right₀ _ (pow_ne_zero m hr.ne')] using
    h.div_const (r^m)

end
end Schauder.Analyticity
