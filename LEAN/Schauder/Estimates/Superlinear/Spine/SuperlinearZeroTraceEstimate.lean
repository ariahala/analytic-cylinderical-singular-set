import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineJets
import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralWeights

/-! The weighted zero-trace estimate for the positive diagonal angular operator. -/

namespace Schauder

open Set
open scoped ContDiff InnerProductSpace Laplacian NNReal Topology

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

local instance : InnerProductSpace ℝ CountableAngularModes :=
  InnerProductSpace.complexToReal

/-- A source vanishing to order α at the spine controls all weighted
spectral arrays, with joint Hölder increments and the same radial decay.
The bound on q is used for the barrier comparison, while only the bound
on r q enters the estimate. -/
theorem exists_uniform_superlinear_zero_trace_estimate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    {γ gap : ℝ} (hαγ : (α : ℝ) < γ) (hgap : gap = γ * (γ + k))
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let r := superlinearRadius (e i₀)
    let U := superlinearUnitCylinder (e i₀)
    let W := superlinearHalfCylinder (e i₀)
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, gap ≤ eigen i) →
      ∀ {q Aq f : V → CountableAngularModes} {M Mb : ℝ≥0},
        ContDiffOn ℝ 2 q U →
        (∀ x ∈ U, ‖q x‖ ≤ (Mb : ℝ)) →
        (∀ x ∈ U, r x * ‖q x‖ ≤ (M : ℝ)) →
        (∀ x ∈ U, ‖f x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
        HolderOnWith M α f U →
        (∀ x ∈ U, ∀ i, Aq x i = (eigen i : ℂ) * q x i) →
        (∀ x ∈ U, r x ^ 2 • Δ q x +
          fderiv ℝ q x ((((k : ℝ) + 1) * r x) • e i₀) = f x + Aq x) →
        ∀ j, ∃ H : V → CountableAngularModes,
          (∀ x ∈ W, ∀ i, H x i = superlinearWeightedSpectralTerm (terms j) eigen (e i₀) q x i) ∧
          (∀ x ∈ W, ‖H x‖ ≤ (↑(C * M) : ℝ) * r x ^ (α : ℝ)) ∧
          HolderOnWith (C * M) α H W := by
  intro r U W
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hγ : 0 < γ := α.coe_nonneg.trans_lt hαγ
  have hgap₀ : 0 < gap := by rw [hgap]; positivity
  obtain ⟨D, hD, hdecay⟩ := exists_superlinear_zero_trace_decay (V := V)
    (E := CountableAngularModes) hk α.coe_nonneg hαγ hgap (R := 7 / 8) (by norm_num) (by norm_num)
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_spine_jets φ k hα₀ hα₁ e i₀ terms
  let K : ℝ≥0 := ⟨D, hD⟩ + 1
  have hK : 1 ≤ K := le_add_of_nonneg_left zero_le
  refine ⟨C * K, ?_⟩
  intro eigen heigen q Aq f M Mb hq hbounded hanchor hforce hfHold hAq heq j
  let v := e i₀
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
      (contDiff_superlinearRadius v (m := 0)).continuous).inter
      ((isOpen_lt (contDiff_superlinearRadius v (m := 0)).continuous
        (continuous_const : Continuous (fun _ : V => (1 : ℝ)))).inter
        (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
          (contDiff_superlinearTentHeight v (m := 0)).continuous))
  have hangle (x : V) (hx : x ∈ U) : gap * ‖q x‖ ^ 2 ≤ ⟪q x, Aq x⟫_ℝ :=
    gap_mul_norm_sq_le_angular_inner heigen (hAq x hx)
  have hqAt (x : V) (hx : x ∈ U) : ContDiffAt ℝ 2 q x := hq.contDiffAt (hU.mem_nhds hx)
  have hqSize (x : V) (hx : x ∈ U) (hxl : ‖x - r x • v‖ ≤ 7 / 8) :
      ‖q x‖ ≤ (↑(K * M) : ℝ) * r x ^ (α : ℝ) := by
    refine (hdecay hv M.coe_nonneg Mb.coe_nonneg hqAt hbounded hanchor hforce hangle heq x hx hxl).trans ?_
    have hDK : D ≤ (K : ℝ) := by change D ≤ D + 1; linarith
    rw [NNReal.coe_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK M.coe_nonneg)
      (Real.rpow_nonneg hx.1.le _)
  have hM : M ≤ K * M := le_mul_of_one_le_left M.coe_nonneg hK
  have hfSize (x : V) (hx : x ∈ U) :
      ‖f x‖ ≤ (↑(K * M) : ℝ) * r x ^ (α : ℝ) :=
    (hforce x hx).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hM)
      (Real.rpow_nonneg hx.1.le _))
  have h := hC eigen (fun i => hgap₀.le.trans (heigen i)) hq hqSize hfSize
    (hfHold.mono_const hM) hAq heq j
  simpa only [mul_assoc] using h

end

end Schauder
