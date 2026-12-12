import Schauder.PDE.Heat.Representation.WeakPoissonPositiveTimeRepresentation
import Schauder.PDE.Heat.Representation.HeatConvolutionInitialTrace
import Schauder.PDE.Heat.Convolution.CompactSupportHeatTimeDifferentiation
import Schauder.PDE.Heat.Kernel.HeatKernel

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

private theorem integral_reflected_translate {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (f : Vec N → E) (x : Vec N) :
    (∫ y, f (x - y)) = ∫ z, f z := by
  calc
    (∫ y, f (x - y)) = ∫ y, f (-y + x) := by
      simp only [sub_eq_add_neg, add_comm]
    _ = ∫ y, f (y + x) :=
      integral_neg_eq_self (fun z : Vec N => f (z + x)) (volume : Measure (Vec N))
    _ = ∫ z, f z := by
      apply integral_add_right_eq_self

private theorem heatKernel_integral_one_all_dimensions {N : ℕ} {t : ℝ} (ht : 0 < t) :
    (∫ z : Vec N, heatKernel t z) = 1 := by
  by_cases hN : N = 0
  · subst N
    have hz (z : Vec 0) : z = 0 := by
      ext i
      exact Fin.elim0 i
    have huniv : (univ : Set (Vec 0)) = {0} := by
      ext z
      simp only [mem_univ, mem_singleton_iff, true_iff]
      exact hz z
    have hc : IsCompact (univ : Set (Vec 0)) := huniv.symm ▸ isCompact_singleton
    letI : IsFiniteMeasure (volume : Measure (Vec 0)) := ⟨hc.measure_lt_top⟩
    have hG (z : Vec 0) : heatGaussian z = 1 := by
      rw [hz z]
      simp [heatGaussian]
    have hGi : Integrable (heatGaussian (N := 0)) :=
      (integrable_const (1 : ℝ)).congr (Eventually.of_forall fun z => (hG z).symm)
    have hGp (z : Vec 0) : 0 < heatGaussian z := by rw [hG]; exact zero_lt_one
    have hsupport : Function.support (heatGaussian (N := 0)) = univ :=
      Set.eq_univ_of_forall fun z => (hGp z).ne'
    have hI : 0 < ∫ z : Vec 0, heatGaussian z := by
      rw [integral_pos_iff_support_of_nonneg (fun z => (hGp z).le) hGi, hsupport]
      exact isOpen_univ.measure_pos volume Set.univ_nonempty
    have hk (z : Vec 0) :
        heatKernel t z = (∫ w : Vec 0, heatGaussian w)⁻¹ * heatGaussian z := by
      simp only [heatKernel, pow_zero, one_mul, hG]
    simp_rw [hk]
    rw [integral_const_mul]
    exact inv_mul_cancel₀ hI.ne'
  · letI : NeZero N := ⟨hN⟩
    exact heatKernel_integral_one ht

/-- The weak Poisson heat representation extends to time zero for globally
Hölder initial data and bounded forcing. -/
theorem heatConvolution_sub_value_eq_intervalIntegral_of_weakPoisson
    {N M : ℕ} {u F : Vec N → Vec M}
    (hu : Integrable u) (hcu : HasCompactSupport u)
    (hF : Integrable F) (hcF : HasCompactSupport F)
    (hweak : ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
      (∫ y, (∑ i : Fin N, fderiv ℝ
        (fun z : Vec N => fderiv ℝ φ z (e i)) y (e i)) • u y) =
        ∫ y, φ y • F y)
    {α K : ℝ≥0} (hα : 0 < α) (hα₁ : α < 1) (huH : HolderWith K α u)
    {B : ℝ} (hB : 0 ≤ B) (hFB : ∀ y, ‖F y‖ ≤ B)
    (x : Vec N) {T : ℝ} (hT : 0 < T) :
    (∫ y, heatKernel T (x - y) • u y) - u x =
      ∫ s in 0..T, (∫ y, heatKernel s (x - y) • F y) := by
  let U (s : ℝ) := ∫ y, heatKernel s (x - y) • u y
  let G (s : ℝ) := ∫ y, heatKernel s (x - y) • F y
  have hGc : ContinuousOn G (Ioi 0) := by
    intro s hs
    exact (hasDerivAt_heatKernel_convolution_of_integrable_compactSupport
      hF hcF x hs).continuousAt.continuousWithinAt
  have hGbound {s : ℝ} (hs : 0 < s) : ‖G s‖ ≤ B := by
    let k (y : Vec N) := heatKernel s (x - y)
    have hmass : (∫ y, k y) = 1 :=
      (integral_reflected_translate (heatKernel s) x).trans
        (heatKernel_integral_one_all_dimensions hs)
    have hk : Integrable k := by
      by_contra h
      rw [integral_undef h] at hmass
      exact zero_ne_one hmass
    have hnonneg (y : Vec N) : 0 ≤ k y := by
      dsimp only [k, heatKernel, heatGaussian]
      positivity
    have hpoint (y : Vec N) : ‖k y • F y‖ ≤ B * k y := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hnonneg y), mul_comm B]
      exact mul_le_mul_of_nonneg_left (hFB y) (hnonneg y)
    have hi : Integrable (fun y => k y • F y) :=
      (hk.const_mul B).mono' (hk.aestronglyMeasurable.smul hF.aestronglyMeasurable)
        (Eventually.of_forall hpoint)
    calc
      ‖G s‖ ≤ ∫ y, ‖k y • F y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, B * k y :=
        integral_mono_ae hi.norm (hk.const_mul B) (Eventually.of_forall hpoint)
      _ = B := by rw [integral_const_mul, hmass, mul_one]
  have hvol (b : ℝ) : volume (Ioc (0 : ℝ) b) = ENNReal.ofReal b := by
    rw [Real.volume_Ioc, sub_zero]
  have hconst (b : ℝ) :
      Integrable (fun _ : ℝ => B) (volume.restrict (Ioc 0 b)) := by
    letI : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) b)) :=
      ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
    exact integrable_const B
  have hae (b : ℝ) : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) b)), ‖G s‖ ≤ B :=
    (ae_restrict_iff' measurableSet_Ioc).2
      (Eventually.of_forall fun _ hs => hGbound hs.1)
  have hGi (b : ℝ) : IntegrableOn G (Ioc 0 b) := by
    have hsubset : Ioc (0 : ℝ) b ⊆ Ioi 0 := fun _ hs => hs.1
    exact (hconst b).mono'
      ((hGc.mono hsubset).aestronglyMeasurable measurableSet_Ioc) (hae b)
  -- For a nonnegative upper endpoint, the interval integral uses `Ioc`, excluding zero.
  have hinterval {b : ℝ} (hb : 0 ≤ b) : IntervalIntegrable G volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).2 (hGi b)
  have hshort {b : ℝ} (hb : 0 ≤ b) : ‖∫ s in 0..b, G s‖ ≤ B * b := by
    rw [intervalIntegral.integral_of_le hb]
    calc
      ‖∫ s in Ioc 0 b, G s‖ ≤ ∫ s in Ioc 0 b, ‖G s‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ioc 0 b, B := integral_mono_ae (hGi b).norm (hconst b) (hae b)
      _ = B * b := by
        rw [setIntegral_const]
        change (volume (Ioc (0 : ℝ) b)).toReal • B = B * b
        rw [hvol, ENNReal.toReal_ofReal hb, smul_eq_mul, mul_comm]

  let C : ℝ := ∫ z : Vec N, heatKernel 1 z * ‖z‖ ^ (α : ℝ)
  let A (s : ℝ) := (K : ℝ) * (Real.sqrt s) ^ (α : ℝ) * C + B * s
  let D := U T - u x - ∫ s in 0..T, G s
  have herr {ε : ℝ} (hε : 0 < ε) (hεT : ε ≤ T) : ‖D‖ ≤ A ε := by
    have htail : IntervalIntegrable G volume ε T := by
      apply ContinuousOn.intervalIntegrable
      apply hGc.mono
      rw [uIcc_of_le hεT]
      exact fun s hs => hε.trans_le hs.1
    have hrep : U T - U ε = ∫ s in ε..T, G s :=
      heatConvolution_sub_eq_intervalIntegral_of_weakPoisson hu hcu hF hcF hweak x hε hεT
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (hinterval hε.le) htail
    have hD : D = (U ε - u x) - ∫ s in 0..ε, G s := by
      dsimp only [D]
      rw [← hsplit, ← hrep]
      abel
    have hshift : U ε = ∫ z : Vec N, heatKernel ε z • u (x - z) := by
      simpa only [U, sub_sub_cancel] using
        (integral_reflected_translate (fun z : Vec N => heatKernel ε z • u (x - z)) x)
    have htrace : ‖U ε - u x‖ ≤ (K : ℝ) * (Real.sqrt ε) ^ (α : ℝ) * C := by
      rw [hshift]
      exact norm_heatKernel_convolution_sub_le_initial_moment hα hα₁ huH x hε
    rw [hD]
    exact (norm_sub_le _ _).trans (add_le_add htrace (hshort hε.le))

  have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
  have hAc : Continuous A :=
    ((continuous_const.mul ((Real.continuous_rpow_const hαr.le).comp
      Real.continuous_sqrt)).mul continuous_const).add (continuous_const.mul continuous_id)
  have hA0 : A 0 = 0 := by
    simp only [A, Real.sqrt_zero, Real.zero_rpow hαr.ne', mul_zero, zero_mul, add_zero]
  have hlim : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hAt : ContinuousAt A (0 : ℝ) := hAc.continuousAt
    have hRight : Tendsto A (𝓝[>] (0 : ℝ)) (𝓝 (A 0)) :=
      hAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hA0] using hRight
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < T :=
    nhdsWithin_le_nhds (Iio_mem_nhds hT)
  have hAe : ∀ᶠ ε in 𝓝[>] (0 : ℝ), A ε ∈ Ici ‖D‖ := by
    filter_upwards [hpos, hlt] with ε hε hεT
    exact herr hε hεT.le
  have hzero : (0 : ℝ) ∈ Ici ‖D‖ := isClosed_Ici.mem_of_tendsto hlim hAe
  have hDle : ‖D‖ ≤ 0 := hzero
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hDle (norm_nonneg D)))

end Schauder
