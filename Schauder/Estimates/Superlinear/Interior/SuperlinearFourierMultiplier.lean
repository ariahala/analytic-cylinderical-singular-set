import Schauder.Estimates.Superlinear.Interior.SuperlinearFourierKernel
import TauCeti.Analysis.FunctionalSpaces.BesovSpace.FourierMultiplier
import TauCeti.MeasureTheory.Function.Lp.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! A Littlewood–Paley multiplier bound uniform in the number of angular modes. -/

namespace Schauder

open MeasureTheory ContinuousLinearMap TemperedDistribution TauCeti
open scoped ContDiff ENNReal FourierTransform SchwartzMap Convolution

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The angular truncation uses the Hilbert norm on its coefficients. -/
abbrev AngularModes (m : ℕ) := EuclideanSpace ℂ (Fin m)

def modeEval {m : ℕ} (i : Fin m) : AngularModes m →L[ℂ] ℂ :=
  PiLp.proj 2 _ i

private def modeInsert {m : ℕ} (i : Fin m) : ℂ →L[ℂ] AngularModes m :=
  (ContinuousLinearMap.id ℂ ℂ).smulRight (PiLp.single 2 i 1)

private theorem modeEval_modeInsert {m : ℕ} (i j : Fin m) (z : ℂ) :
    modeEval i (modeInsert j z) = if i = j then z else 0 := by
  by_cases hij : i = j
  · subst j
    simp [modeEval, modeInsert]
  · simp [modeEval, modeInsert, hij]

private theorem norm_diagonal_apply_le {m : ℕ} (c : Fin m → ℂ) (z : AngularModes m)
    {B : ℝ} (hB : 0 ≤ B) (hc : ∀ i, ‖c i‖ ≤ B) :
    ‖(WithLp.toLp 2 fun i => c i * z i : AngularModes m)‖ ≤ B * ‖z‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  rw [← Real.sqrt_sq hB, ← Real.sqrt_mul (sq_nonneg B)]
  refine Real.sqrt_le_sqrt ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  change ‖c i * z i‖ ^ 2 ≤ B ^ 2 * ‖z i‖ ^ 2
  rw [norm_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hc i) _) (sq_nonneg _)

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup G] [NormedSpace ℂ G]

/-- Apply a linear map to the values of a vector-valued tempered distribution. -/
def postcompTempered (L : F →L[ℂ] G) (u : 𝓢'(V, F)) : 𝓢'(V, G) :=
  L.comp u

omit [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
@[simp]
theorem postcompTempered_apply (L : F →L[ℂ] G) (u : 𝓢'(V, F)) (ψ : 𝓢(V, ℂ)) :
    postcompTempered L u ψ = L (u ψ) := rfl

theorem postcompTempered_littlewoodPaleyBlock (L : F →L[ℂ] G) (φ : ContDiffBump (0 : V))
    (j : ℕ) (u : 𝓢'(V, F)) :
    postcompTempered L (littlewoodPaleyBlock F φ j u) =
      littlewoodPaleyBlock G φ j (postcompTempered L u) := by
  rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM, littlewoodPaleyBlock_eq_fourierMultiplierCLM]
  ext ψ
  simp only [postcompTempered_apply, fourierMultiplierCLM_apply_apply]

theorem postcompTempered_coeLp [CompleteSpace F] [CompleteSpace G] (L : F →L[ℂ] G)
    (f : Lp F ∞ (volume : Measure V)) :
    postcompTempered L (f : 𝓢'(V, F)) = (L.compLp f : Lp G ∞ volume) := by
  ext ψ
  exact (Lp.toTemperedDistribution_compLp_apply L f ψ).symm

/-- Apply scalar Fourier multipliers in the angular eigenbasis. -/
def diagonalFourierMultiplier {m : ℕ} (g : Fin m → V → ℂ)
    (u : 𝓢'(V, AngularModes m)) : 𝓢'(V, AngularModes m) :=
  ∑ i, postcompTempered (modeInsert i) (fourierMultiplierCLM ℂ (g i) (postcompTempered (modeEval i) u))

theorem modeEval_diagonalFourierMultiplier {m : ℕ} (i : Fin m)
    (g : Fin m → V → ℂ) (u : 𝓢'(V, AngularModes m)) :
    postcompTempered (modeEval i) (diagonalFourierMultiplier g u) =
      fourierMultiplierCLM ℂ (g i) (postcompTempered (modeEval i) u) := by
  ext ψ
  simp [diagonalFourierMultiplier, map_sum, modeEval_modeInsert]

private theorem exists_diagonal_convolution_eq_and_norm_le {m : ℕ} (σ : Fin m → 𝓢(V, ℂ))
    (R : ℝ) (hR : 0 < R) (C : ℝ) (hC : 0 ≤ C)
    (hσ : ∀ i x, ‖(𝓕⁻ (σ i)) x‖ ≤ C * fourierKernelEnvelope R x)
    (f : Lp (AngularModes m) ∞ (volume : Measure V)) :
    ∃ h : Lp (AngularModes m) ∞ (volume : Measure V),
      (∀ i, postcompTempered (modeEval i) (h : 𝓢'(V, AngularModes m)) =
        fourierMultiplierCLM ℂ (σ i) (postcompTempered (modeEval i) (f : 𝓢'(V, AngularModes m)))) ∧
      ‖h‖ ≤ C * (∫ x : V, fourierKernelEnvelope 1 x) * ‖f‖ := by
  let K (i : Fin m) : 𝓢(V, ℂ) := 𝓕⁻ (σ i)
  obtain ⟨hᵢ, hhᵢ, hcᵢ⟩ : ∃ hᵢ : Fin m → Lp ℂ ∞ (volume : Measure V),
      (∀ i, fourierMultiplierCLM ℂ (σ i)
        ((modeEval i).compLp f : Lp ℂ ∞ volume) = (hᵢ i : 𝓢'(V, ℂ))) ∧
      ∀ i, (hᵢ i : V → ℂ) =ᵐ[volume] ⇑(K i) ⋆[lsmul ℂ ℂ] ((modeEval i).compLp f : Lp ℂ ∞ volume) := by
    have heach (i : Fin m) := exists_fourierMultiplierCLM_eq_and_norm_le (σ i) ((modeEval i).compLp f)
    choose hᵢ hhᵢ _ using heach
    exact ⟨hᵢ, hhᵢ, fun i => by
      rw [show (K i : V → ℂ) = 𝓕⁻ (σ i : V → ℂ) from SchwartzMap.fourierInv_coe _]
      exact ae_eq_fourierInv_convolution_of_fourierMultiplierCLM_eq (hhᵢ i)⟩
  let h : Lp (AngularModes m) ∞ (volume : Measure V) := ∑ i, (modeInsert i).compLp (hᵢ i)
  have hh (i : Fin m) :
      postcompTempered (modeEval i) (h : 𝓢'(V, AngularModes m)) = (hᵢ i : 𝓢'(V, ℂ)) := by
    ext ψ
    change modeEval i (Lp.toTemperedDistributionCLM _ volume ∞ h ψ) = _
    simp only [h, map_sum, _root_.sum_apply]
    simp only [Lp.toTemperedDistributionCLM_apply, Lp.toTemperedDistribution_compLp_apply,
      modeEval_modeInsert]
    simp
  refine ⟨h, fun i => (hh i).trans (by rw [postcompTempered_coeLp, hhᵢ]), ?_⟩
  have hcoord (i : Fin m) : (fun x => modeEval i (h x)) =ᵐ[volume] (hᵢ i : V → ℂ) := by
    have heq := Lp.toTemperedDistribution_injective (μ := (volume : Measure V))
      ((postcompTempered_coeLp (modeEval i) h).symm.trans (hh i))
    simpa only [heq] using Filter.EventuallyEq.symm ((modeEval i).coeFn_compLp h)
  have hconv (i : Fin m) : (fun x => modeEval i (h x)) =ᵐ[volume]
      fun x => ∫ y, K i (x - y) * modeEval i (f y) := by
    have hi := hcᵢ i
    rw [convolution_congr (lsmul ℂ ℂ) (Filter.EventuallyEq.refl _ _)
      ((modeEval i).coeFn_compLp f)] at hi
    refine ((hcoord i).trans hi).trans ?_
    apply Filter.EventuallyEq.of_eq
    funext x
    simp only [convolution_def, lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self _ volume x]
    simp only [sub_sub_self]
  let q (x y : V) : AngularModes m := WithLp.toLp 2 fun i => K i (x - y) * modeEval i (f y)
  have hqbound (x : V) : ∀ᵐ y ∂(volume : Measure V), ‖q x y‖ ≤
      (C * fourierKernelEnvelope R (x - y)) * ‖f‖ := by
    filter_upwards [Lp.ae_norm_le_norm_top f] with y hy
    have hnonneg : 0 ≤ C * fourierKernelEnvelope R (x - y) :=
      mul_nonneg hC (fourierKernelEnvelope_nonneg hR.le _)
    exact (norm_diagonal_apply_le (fun i => K i (x - y)) (f y) hnonneg
      (fun i => hσ i _)).trans (mul_le_mul_of_nonneg_left hy hnonneg)
  have hqi (x : V) : Integrable (q x) := by
    refine (((integrable_fourierKernelEnvelope hR).comp_sub_left x).const_mul C |>.mul_const ‖f‖).mono' ?_ (hqbound x)
    have hmeas (i : Fin m) : AEStronglyMeasurable (fun y => K i (x - y) * modeEval i (f y))
        (volume : Measure V) :=
      ((K i).continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul
        ((modeEval i).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
    exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
      ((aemeasurable_pi_iff.mpr fun i => (hmeas i).aemeasurable).aestronglyMeasurable)
  have hmass : 0 ≤ ∫ x : V, fourierKernelEnvelope 1 x :=
    integral_nonneg (fourierKernelEnvelope_nonneg zero_le_one)
  refine Lp.norm_top_le_of_ae_bound (mul_nonneg (mul_nonneg hC hmass) (norm_nonneg f)) ?_
  filter_upwards [Filter.eventually_all.mpr hconv] with x hx
  have hx' : h x = ∫ y, q x y := by
    apply PiLp.ext
    intro i
    change modeEval i (h x) = modeEval i (∫ y, q x y)
    rw [← (modeEval i).integral_comp_comm (hqi x)]
    exact hx i
  rw [hx']
  calc
    _ ≤ ∫ y, (C * fourierKernelEnvelope R (x - y)) * ‖f‖ :=
      norm_integral_le_of_norm_le
        ((((integrable_fourierKernelEnvelope hR).comp_sub_left x).const_mul C).mul_const ‖f‖)
        (hqbound x)
    _ = _ := by
      rw [integral_mul_const, integral_const_mul, integral_sub_left_eq_self,
        integral_fourierKernelEnvelope hR]

/-- An order-zero diagonal Fourier multiplier is bounded on inhomogeneous Besov space
with a constant independent of the number of angular modes and their eigenvalues. -/
theorem exists_uniform_diagonal_fourierMultiplier_besov_bound (φ : ContDiffBump (0 : V))
    (A : ℕ → ℝ) (hA : ∀ k, 0 ≤ A k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {m : ℕ} (g : Fin m → V → ℂ),
      (∀ i, ContDiff ℝ ∞ (g i)) →
      (∀ i k x, ‖iteratedFDeriv ℝ k (g i) x‖ ≤ A k * (1 + ‖x‖ ^ 2) ^ (-(k : ℝ) / 2)) →
      ∀ {s : ℝ} (u : BesovSpace (AngularModes m) φ s ∞ ∞),
        ∃ v : BesovSpace (AngularModes m) φ s ∞ ∞,
          v.toDistr = diagonalFourierMultiplier g u.toDistr ∧ ‖v‖ ≤ C * ‖u‖ := by
  obtain ⟨L, hL, C, hC, hK⟩ := exists_uniform_dyadic_fourier_kernel_bound φ A hA
  refine ⟨C * (∫ x : V, fourierKernelEnvelope 1 x),
    mul_nonneg hC (integral_nonneg (fourierKernelEnvelope_nonneg zero_le_one)), ?_⟩
  intro m g hg hgA s u
  have ht (i : Fin m) : (g i).HasTemperateGrowth :=
    .of_norm_iteratedFDeriv_le_one_add_norm_sq_rpow (hg i) (m := 0) fun k =>
      ⟨A k, fun x => by simpa only [zero_sub] using hgA i k x⟩
  have hblock (j : ℕ) :
      ∃ h : Lp (AngularModes m) ∞ (volume : Measure V),
        littlewoodPaleyBlock (AngularModes m) φ j (diagonalFourierMultiplier g u.toDistr) =
          (h : 𝓢'(V, AngularModes m)) ∧
        ‖h‖ ≤ C * (∫ x : V, fourierKernelEnvelope 1 x) * ‖u.block j‖ := by
    let χ := φ.enlargedLittlewoodPaley L j
    let σ (i : Fin m) : 𝓢(V, ℂ) := ((φ.hasCompactSupport_enlargedLittlewoodPaley L j).smul_right
      (f' := g i)).toSchwartzMap ((φ.contDiff_enlargedLittlewoodPaley L j).smul (hg i))
    have hσ (i : Fin m) : (σ i : V → ℂ) = fun ξ => χ ξ • g i ξ :=
      funext (HasCompactSupport.toSchwartzMap_toFun _ _)
    have hfactor (i : Fin m) :
        fourierMultiplierCLM ℂ (g i) ∘L littlewoodPaleyBlock ℂ φ j =
          fourierMultiplierCLM ℂ (σ i) ∘L littlewoodPaleyBlock ℂ φ j := by
      rw [littlewoodPaleyBlock_eq_fourierMultiplierCLM,
        fourierMultiplierCLM_compL_fourierMultiplierCLM
          (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (ht i),
        fourierMultiplierCLM_compL_fourierMultiplierCLM
          (φ.hasTemperateGrowth_ofReal_inhomogeneousLittlewoodPaley j) (σ i).hasTemperateGrowth]
      congr 1
      funext ξ
      have he : (χ ξ : ℂ) * (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) =
          (φ.inhomogeneousLittlewoodPaley j ξ : ℂ) := mod_cast hL j ξ
      simp only [Pi.mul_apply, hσ, Complex.real_smul]
      linear_combination (-g i ξ) * he
    obtain ⟨h, hh, hhn⟩ :=
      exists_diagonal_convolution_eq_and_norm_le σ (2 ^ j) (by positivity) C hC
        (fun i x => by rw [SchwartzMap.fourierInv_coe, hσ]; exact hK (hg i) (hgA i) j x)
        (u.block j)
    refine ⟨h, ?_, hhn⟩
    ext1 ψ
    apply PiLp.ext
    intro i
    have he :
        postcompTempered (modeEval i)
          (littlewoodPaleyBlock (AngularModes m) φ j (diagonalFourierMultiplier g u.toDistr)) =
        postcompTempered (modeEval i) (h : 𝓢'(V, AngularModes m)) := by
      rw [postcompTempered_littlewoodPaleyBlock, modeEval_diagonalFourierMultiplier,
        littlewoodPaleyBlock_fourierMultiplierCLM_comm φ (ht i), ← ContinuousLinearMap.comp_apply,
        hfactor, ContinuousLinearMap.comp_apply, ← postcompTempered_littlewoodPaleyBlock,
        ← u.coe_block, hh i]
    exact DFunLike.congr_fun he ψ
  choose f hf hfn using hblock
  refine BesovSpace.exists_toDistr_eq_and_norm_le_of_littlewoodPaleyBlock_eq_of_forall_le f hf (fun j => ?_)
  have h := mul_le_mul_of_nonneg_left (hfn j) (by positivity : 0 ≤ (2 : ℝ) ^ (s * j))
  rw [mul_left_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_left (u.rpow_mul_norm_block_le j)
    (mul_nonneg hC (integral_nonneg (fourierKernelEnvelope_nonneg zero_le_one))))

end

end Schauder
