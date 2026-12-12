import Schauder.Analysis.Calculus.CutoffLaplacianProduct
import Schauder.PDE.Heat.Representation.WeakDivergenceHeatDifferentiation

namespace Schauder

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Topology

private theorem cutoff_tsupport_subset_of_zero {N : ℕ} {E F : Type*}
    [Zero E] [Zero F] {f : Vec N → E} {g : Vec N → F}
    (h : ∀ x, f x = 0 → g x = 0) : tsupport g ⊆ tsupport f :=
  closure_mono (fun x hx hz => hx (h x hz))

private theorem cutoff_tsupport_fderiv_subset {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : Vec N → E) :
    tsupport (fderiv ℝ f) ⊆ tsupport f := by
  refine closure_minimal ?_ isClosed_closure
  intro x hx
  by_contra h
  have he : f =ᶠ[𝓝 x] (fun _ : Vec N => (0 : E)) := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds
      (show x ∈ (tsupport f)ᶜ from h)] with y hy
    by_contra hn
    exact hy (subset_closure (show y ∈ Function.support f from hn))
  change fderiv ℝ f x ≠ 0 at hx
  apply hx
  rw [he.fderiv_eq (𝕜 := ℝ)]
  simp

private theorem cutoff_integrable_smul {N M : ℕ}
    {c : Vec N → ℝ} {v : Vec N → Vec M}
    (hc : Continuous c) (hcc : HasCompactSupport c) (hv : Integrable v) :
    Integrable (fun y => c y • v y) := by
  have hk : IsCompact (tsupport c) := hcc
  obtain ⟨R, hR⟩ :=
    (Metric.isBounded_iff_subset_ball (0 : ℝ)).mp (hk.image hc).isBounded
  refine (hv.norm.const_mul (max R 0)).mono'
    (hc.aestronglyMeasurable.smul hv.aestronglyMeasurable) ?_
  refine Eventually.of_forall fun y => ?_
  have hb : ‖c y‖ ≤ max R 0 := by
    by_cases hy : y ∈ tsupport c
    · have hm : c y ∈ ball (0 : ℝ) R := hR (mem_image_of_mem c hy)
      have hd : ‖c y‖ < R := by
        simpa only [mem_ball, dist_zero_right] using hm
      exact hd.le.trans (le_max_left _ _)
    · have hz : c y = 0 := by
        by_contra hn
        exact hy (subset_closure (show y ∈ Function.support c from hn))
      simpa only [hz, norm_zero] using (le_max_right R (0 : ℝ))
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

/-- Multiplying a vector-valued weak divergence equation by a smooth cutoff
produces an explicit divergence term and an explicit zeroth-order source. -/
theorem weakDivergence_cutoff_columns_eq_divergence_add_source
    {N M : ℕ} {Ω : Set (Vec N)} (_hΩ : IsOpen Ω)
    {u : Vec N → Vec M} {V : Fin N → Vec N → Vec M}
    (hu : Integrable u) (hV : ∀ i, Integrable (V i)) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    let D (f : Vec N → ℝ) (i : Fin N) (y : Vec N) := fderiv ℝ f y (e i)
    let Δ (f : Vec N → ℝ) (y : Vec N) :=
      ∑ i : Fin N, fderiv ℝ (fderiv ℝ f) y (e i) (e i)
    (∀ ψ : Vec N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ y, Δ ψ y • u y) = -(∫ y, ∑ i : Fin N, D ψ i y • V i y)) →
    ∀ χ : Vec N → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, Δ φ y • (χ y • u y)) =
        -(∫ y, ∑ i : Fin N, D φ i y •
          (χ y • V i y + (2 * D χ i y) • u y)) +
        ∫ y, φ y • (-(∑ i : Fin N, D χ i y • V i y) - Δ χ y • u y) := by
  intro e D Δ hweak χ hχ hχc hχΩ φ hφ hφc
  have hχ₂ : ContDiff ℝ 2 χ := hχ.of_le (by decide)
  have hφ₂ : ContDiff ℝ 2 φ := hφ.of_le (by decide)

  have hDcont {f : Vec N → ℝ} (hf : ContDiff ℝ 2 f) (i : Fin N) :
      Continuous (D f i) := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have hd : ContDiff ℝ 1 (D f i) := h₁.clm_apply contDiff_const
    exact hd.continuous
  have hDcomp {f : Vec N → ℝ} (hf : HasCompactSupport f) (i : Fin N) :
      HasCompactSupport (D f i) := by
    refine hf.of_isClosed_subset isClosed_closure
      ((cutoff_tsupport_subset_of_zero (f := fderiv ℝ f) (g := D f i) ?_).trans
        (cutoff_tsupport_fderiv_subset f))
    intro y hy
    simp only [D, hy, zero_apply]
  have hΔcont {f : Vec N → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
    have h₁ : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
    have h₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ f)) := h₁.fderiv_right (by norm_num)
    change Continuous (fun y : Vec N => ∑ i : Fin N,
      fderiv ℝ (fderiv ℝ f) y (e i) (e i))
    apply continuous_finsetSum
    intro i _
    have hd : ContDiff ℝ 0 (fun y : Vec N => fderiv ℝ (fderiv ℝ f) y (e i) (e i)) :=
      (h₂.clm_apply contDiff_const).clm_apply contDiff_const
    exact hd.continuous
  have hΔcomp {f : Vec N → ℝ} (hf : HasCompactSupport f) : HasCompactSupport (Δ f) := by
    refine hf.of_isClosed_subset isClosed_closure
      ((cutoff_tsupport_subset_of_zero (f := fderiv ℝ (fderiv ℝ f)) (g := Δ f) ?_).trans
        ((cutoff_tsupport_fderiv_subset (fderiv ℝ f)).trans
          (cutoff_tsupport_fderiv_subset f)))
    intro y hy
    simp only [Δ, hy, zero_apply, Finset.sum_const_zero]

  have hsumIntegrable (f : Fin N → Vec N → Vec M) (hf : ∀ i, Integrable (f i)) :
      Integrable (fun y => ∑ i : Fin N, f i y) := by
    have hsum : (fun y => ∑ i : Fin N, f i y) = ∑ i : Fin N, f i := by
      funext y
      simp only [Finset.sum_apply]
    rw [hsum]
    exact integrable_finsetSum' (Finset.univ : Finset (Fin N)) (fun i _ => hf i)
  let P (y : Vec N) := (χ y * Δ φ y) • u y
  let Q (y : Vec N) := ∑ i : Fin N, (2 * (D χ i y * D φ i y)) • u y
  let R (y : Vec N) := (φ y * Δ χ y) • u y
  let B (y : Vec N) := ∑ i : Fin N, (χ y * D φ i y) • V i y
  let C (y : Vec N) := ∑ i : Fin N, (φ y * D χ i y) • V i y
  have hP : Integrable P :=
    cutoff_integrable_smul (hχ.continuous.mul (hΔcont hφ₂)) (hΔcomp hφc).mul_left hu
  have hQ : Integrable Q := by
    refine hsumIntegrable (fun i y => (2 * (D χ i y * D φ i y)) • u y) fun i => ?_
    exact cutoff_integrable_smul
      (continuous_const.mul ((hDcont hχ₂ i).mul (hDcont hφ₂ i)))
      (show HasCompactSupport
        ((fun _ : Vec N => (2 : ℝ)) * (D χ i * D φ i)) from
        ((hDcomp hφc i).mul_left (f := D χ i)).mul_left) hu
  have hR : Integrable R :=
    cutoff_integrable_smul (hφ.continuous.mul (hΔcont hχ₂)) (hΔcomp hχc).mul_left hu
  have hB : Integrable B :=
    hsumIntegrable (fun i y => (χ y * D φ i y) • V i y) fun i =>
      cutoff_integrable_smul (hχ.continuous.mul (hDcont hφ₂ i))
        (hDcomp hφc i).mul_left (hV i)
  have hC : Integrable C :=
    hsumIntegrable (fun i y => (φ y * D χ i y) • V i y) fun i =>
      cutoff_integrable_smul (hφ.continuous.mul (hDcont hχ₂ i))
        (hDcomp hχc i).mul_left (hV i)

  let ψ : Vec N → ℝ := χ * φ
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hφc.mul_left
  have hψΩ : tsupport ψ ⊆ Ω :=
    (tsupport_mul_subset_left (f := χ) (g := φ)).trans hχΩ
  have hLap (y : Vec N) : Δ ψ y • u y = P y + Q y + R y := by
    have hp : Δ ψ y =
        χ y * Δ φ y + 2 * (∑ i : Fin N, D χ i y * D φ i y) + φ y * Δ χ y :=
      sum_secondFDeriv_mul_apply_eq_cutoff χ φ hχ₂ hφ₂ y
    simp only [hp, Finset.mul_sum, add_smul, Finset.sum_smul, P, Q, R]
  have hDprod (i : Fin N) (y : Vec N) :
      D ψ i y = χ y * D φ i y + φ y * D χ i y := by
    have hd := ((hχ₂.differentiable (by norm_num) y).hasFDerivAt).mul
      ((hφ₂.differentiable (by norm_num) y).hasFDerivAt)
    change HasFDerivAt ψ _ y at hd
    change fderiv ℝ ψ y (e i) = _
    rw [hd.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, D]
  have hGrad (y : Vec N) : (∑ i : Fin N, D ψ i y • V i y) = B y + C y := by
    simp only [hDprod, add_smul, Finset.sum_add_distrib, B, C]
  have htest : (∫ y, Δ ψ y • u y) = -(∫ y, ∑ i : Fin N, D ψ i y • V i y) :=
    hweak ψ hψ hψc hψΩ
  simp_rw [hLap, hGrad] at htest
  have hPQR : (∫ y, P y + Q y + R y) = (∫ y, P y + Q y) + (∫ y, R y) :=
    integral_add (hP.add hQ) hR
  have hPQ : (∫ y, P y + Q y) = (∫ y, P y) + (∫ y, Q y) :=
    integral_add hP hQ
  have hBC : (∫ y, B y + C y) = (∫ y, B y) + (∫ y, C y) :=
    integral_add hB hC
  rw [hPQR, hPQ, hBC] at htest

  have hmain (y : Vec N) : Δ φ y • (χ y • u y) = P y := by
    simp only [P, smul_smul, mul_comm (Δ φ y) (χ y)]
  have hflux (y : Vec N) :
      (∑ i : Fin N, D φ i y • (χ y • V i y + (2 * D χ i y) • u y)) =
        B y + Q y := by
    simp only [smul_add, smul_smul, Finset.sum_add_distrib, B, Q]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [mul_comm (D φ i y) (χ y)]
    · exact Finset.sum_congr rfl fun i _ => by
        rw [mul_comm (D φ i y) (2 * D χ i y), mul_assoc]
  have hsource (y : Vec N) :
      φ y • (-(∑ i : Fin N, D χ i y • V i y) - Δ χ y • u y) =
        -C y - R y := by
    simp only [smul_sub, smul_neg, Finset.smul_sum, smul_smul, C, R]
  change (∫ y, Δ φ y • (χ y • u y)) =
    -(∫ y, ∑ i : Fin N, D φ i y • (χ y • V i y + (2 * D χ i y) • u y)) +
    ∫ y, φ y • (-(∑ i : Fin N, D χ i y • V i y) - Δ χ y • u y)
  simp_rw [hmain, hflux, hsource]
  have hBQ : (∫ y, B y + Q y) = (∫ y, B y) + (∫ y, Q y) :=
    integral_add hB hQ
  have hCR : (∫ y, -C y - R y) = (∫ y, -C y) - (∫ y, R y) :=
    integral_sub hC.neg hR
  have hnegC : (∫ y, -C y) = -(∫ y, C y) := integral_neg C
  rw [hBQ, hCR, hnegC]
  calc
    (∫ y, P y) =
        -((∫ y, B y) + (∫ y, C y)) - (∫ y, Q y) - (∫ y, R y) := by
      rw [← htest]
      abel
    _ = _ := by abel

/-- Specialization of the column cutoff identity to an integrable operator-valued flux. -/
theorem weakDivergence_cutoff_eq_divergence_add_source
    {N M : ℕ} {Ω : Set (Vec N)} (_hΩ : IsOpen Ω)
    {u : Vec N → Vec M} {A : Vec N → (Vec N →L[ℝ] Vec M)}
    (hu : Integrable u) (hA : Integrable A) :
    let e : OrthonormalBasis (Fin N) ℝ (Vec N) := EuclideanSpace.basisFun (Fin N) ℝ
    let D (f : Vec N → ℝ) (i : Fin N) (y : Vec N) := fderiv ℝ f y (e i)
    let Δ (f : Vec N → ℝ) (y : Vec N) :=
      ∑ i : Fin N, fderiv ℝ (fderiv ℝ f) y (e i) (e i)
    (∀ ψ : Vec N → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      (∫ y, Δ ψ y • u y) = -(∫ y, ∑ i : Fin N, D ψ i y • A y (e i))) →
    ∀ χ : Vec N → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    ∀ φ : Vec N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∫ y, Δ φ y • (χ y • u y)) =
        -(∫ y, ∑ i : Fin N, D φ i y •
          (χ y • A y (e i) + (2 * D χ i y) • u y)) +
        ∫ y, φ y • (-(∑ i : Fin N, D χ i y • A y (e i)) - Δ χ y • u y) := by
  let e := EuclideanSpace.basisFun (Fin N) ℝ
  exact weakDivergence_cutoff_columns_eq_divergence_add_source _hΩ hu
    (V := fun i y => A y (e i))
    (fun i => (ContinuousLinearMap.apply ℝ (Vec M) (e i)).integrable_comp hA)

end Schauder
