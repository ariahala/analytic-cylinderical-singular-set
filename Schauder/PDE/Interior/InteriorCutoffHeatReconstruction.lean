import Schauder.PDE.Interior.InteriorSchauderCutoffGlobalTests
import Schauder.PDE.Heat.Representation.WeakDivergenceHeatRepresentative

namespace Schauder

open MeasureTheory Set Filter
open scoped BigOperators ContDiff NNReal

private theorem cutoffReconstruction_smul_data {n m : ℕ}
    {c : Vec n → ℝ} {v : Vec n → Vec m}
    (hc : Continuous c) (hcc : HasCompactSupport c)
    (hv : Integrable v) (B : ℝ≥0) (hb : ∀ x, ‖v x‖ ≤ (B : ℝ)) :
    Integrable (fun x => c x • v x) ∧ HasCompactSupport (fun x => c x • v x) ∧
      ∃ M : ℝ≥0, ∀ x, ‖c x • v x‖ ≤ (M : ℝ) := by
  obtain ⟨M, hM⟩ := hc.norm.bddAbove_range_of_hasCompactSupport hcc.norm
  let C : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  refine ⟨hv.locallyIntegrable.integrable_smul_left_of_hasCompactSupport hc hcc,
    hcc.smul_right, C * B, fun x => ?_⟩
  rw [norm_smul, NNReal.coe_mul]
  exact mul_le_mul ((hM ⟨x, rfl⟩).trans (le_max_left _ _)) (hb x)
    (norm_nonneg _) C.coe_nonneg

private theorem cutoffReconstruction_compact_sum {ι V : Type*} {n : ℕ}
    [AddCommMonoid V] (s : Finset ι) (f : ι → Vec n → V)
    (hf : ∀ i ∈ s, HasCompactSupport (f i)) :
    HasCompactSupport (fun x => ∑ i ∈ s, f i x) := by
  have hsum : (∑ i ∈ s, f i) = fun x => ∑ i ∈ s, f i x := by
    funext x
    simp only [Finset.sum_apply]
  rw [← hsum]
  exact HasCompactSupport.finset_sum hf

/-- The unit-time heat representation of the cutoff solution, with its flux and
scalar source determined by the unit-ball weak equation. -/
theorem ae_eq_unitTime_heat_reconstruction_of_unitBall_cutoff
    {n m : ℕ} {U : Vec n → Vec m} {A : Fin n → Vec n → Vec m}
    (hweak : UnitBallWeakDivergence U A) (BU BA : ℝ≥0)
    (hUbound : ∀ x, ‖U x‖ ≤ (BU : ℝ))
    (hAbound : ∀ i, ∀ x ∈ Metric.ball (0 : Vec n) 1, ‖A i x‖ ≤ (BA : ℝ)) :
    let Ω : Set (Vec n) := Metric.ball 0 1
    let U₀ : Vec n → Vec m := Ω.indicator U
    let A₀ (i : Fin n) : Vec n → Vec m := Ω.indicator (A i)
    Integrable U₀ → (∀ i, Integrable (A₀ i)) →
    ∀ χ : Vec n → ℝ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ Ω →
    let e : OrthonormalBasis (Fin n) ℝ (Vec n) := EuclideanSpace.basisFun (Fin n) ℝ
    let D (f : Vec n → ℝ) (i : Fin n) (x : Vec n) := fderiv ℝ f x (e i)
    let Δ (f : Vec n → ℝ) (x : Vec n) :=
      ∑ i : Fin n, fderiv ℝ (fderiv ℝ f) x (e i) (e i)
    let w (x : Vec n) := χ x • U₀ x
    let F (i : Fin n) (x : Vec n) := χ x • A₀ i x + (2 * D χ i x) • U₀ x
    let S (x : Vec n) := -(∑ i : Fin n, D χ i x • A₀ i x) - Δ χ x • U₀ x
    (fun x : Vec n =>
      (∫ y, heatKernel 1 (x - y) • w y) -
        (∫ s in (0 : ℝ)..1, (2 * s) •
          (∑ i : Fin n, ∫ y, fderiv ℝ (heatKernel (s ^ 2)) (x - y) (e i) • F i y)) -
        (∫ s in (0 : ℝ)..1, (2 * s) • (∫ y, heatKernel (s ^ 2) (x - y) • S y)))
      =ᵐ[(volume : Measure (Vec n))] w := by
  classical
  intro Ω U₀ A₀ hU hA χ hχ hc hΩ e D Δ w F S
  have boundU (x : Vec n) : ‖U₀ x‖ ≤ (BU : ℝ) := by
    change ‖Ω.indicator U x‖ ≤ _
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact hUbound x
    · rw [indicator_of_notMem hx, norm_zero]
      exact BU.coe_nonneg
  have boundA (i : Fin n) (x : Vec n) : ‖A₀ i x‖ ≤ (BA : ℝ) := by
    change ‖Ω.indicator (A i) x‖ ≤ _
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
      exact hAbound i x hx
    · rw [indicator_of_notMem hx, norm_zero]
      exact BA.coe_nonneg
  have hgrad (f : Vec n → ℝ) (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ 1 (fderiv ℝ f) := by
    have hf₂ : ContDiff ℝ 2 f := hf.of_le (by decide)
    exact hf₂.fderiv_right (by norm_num)
  have hD (i : Fin n) : Continuous (D χ i) :=
    ((hgrad χ hχ).clm_apply contDiff_const (g := fun _ : Vec n => e i)).continuous
  have hD₂ : ContDiff ℝ 0 (fderiv ℝ (fderiv ℝ χ)) :=
    (hgrad χ hχ).fderiv_right (by norm_num)
  have hL : Continuous (Δ χ) := by
    apply continuous_finsetSum
    intro i _
    exact ((hD₂.clm_apply contDiff_const (g := fun _ : Vec n => e i)).clm_apply
      contDiff_const (g := fun _ : Vec n => e i)).continuous
  have hLc : HasCompactSupport (Δ χ) :=
    cutoffReconstruction_compact_sum Finset.univ _ fun i _ => by
      let eval : (Vec n →L[ℝ] ℝ) → ℝ := fun L => L (e i)
      exact (hc.fderiv ℝ |>.fderiv_apply ℝ (e i)).comp_left (g := eval) rfl
  obtain ⟨hw, hwc, W, hW⟩ := cutoffReconstruction_smul_data hχ.continuous hc hU BU boundU
  have hFlux (i : Fin n) :
      Integrable (F i) ∧ HasCompactSupport (F i) ∧
        ∃ B : ℝ≥0, ∀ x, ‖F i x‖ ≤ (B : ℝ) := by
    obtain ⟨hp, hpc, P, hP⟩ :=
      cutoffReconstruction_smul_data hχ.continuous hc (hA i) BA (boundA i)
    have hqc : HasCompactSupport (fun x => 2 * D χ i x) :=
      (hc.fderiv_apply ℝ (e i)).mul_left
    obtain ⟨hq, hqc', Q, hQ⟩ := cutoffReconstruction_smul_data
      (continuous_const.mul (hD i)) hqc hU BU boundU
    refine ⟨hp.add hq, hpc.add hqc', P + Q, fun x => ?_⟩
    exact (norm_add_le _ _).trans (add_le_add (hP x) (hQ x))
  have hSrc (i : Fin n) := cutoffReconstruction_smul_data (hD i) (hc.fderiv_apply ℝ (e i))
    (hA i) BA (boundA i)
  choose Ms hMs using fun i => (hSrc i).2.2
  obtain ⟨hl, hlc, L, hLbound⟩ := cutoffReconstruction_smul_data hL hLc hU BU boundU
  have hsi : Integrable (fun x => ∑ i, D χ i x • A₀ i x) :=
    integrable_finsetSum _ fun i _ => (hSrc i).1
  have hsc : HasCompactSupport (fun x => ∑ i, D χ i x • A₀ i x) :=
    cutoffReconstruction_compact_sum _ _ fun i _ => (hSrc i).2.1
  have hSb (x : Vec n) : ‖S x‖ ≤ ((∑ i, Ms i) + L : ℝ≥0) := by
    change ‖-(∑ i, D χ i x • A₀ i x) - Δ χ x • U₀ x‖ ≤ _
    simp only [NNReal.coe_add, NNReal.coe_sum]
    calc
      _ ≤ ‖-(∑ i, D χ i x • A₀ i x)‖ + ‖Δ χ x • U₀ x‖ := norm_sub_le _ _
      _ ≤ _ := by
        rw [norm_neg]
        exact add_le_add ((norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => hMs i x)) (hLbound x)
  choose BF hBF using fun i => (hFlux i).2.2
  have htest := weakDivergence_interiorCutoff_global_tests hweak hU hA χ hχ hc hΩ
  refine ae_eq_weakDivergence_unitTime_heat_reconstruction
    (w := w) (g := S) (F := F) hw hwc (hsi.neg.sub hl) (hsc.neg.sub hlc)
    (fun i => (hFlux i).1) (fun i => (hFlux i).2.1) ?_
    (ae_of_all _ hW) (ae_of_all _ hSb) hBF
  intro φ hφ hφc
  have hphi := htest φ hφ hφc
  have heval (i : Fin n) (x : Vec n) :
      fderiv ℝ (D φ i) x (e i) = fderiv ℝ (fderiv ℝ φ) x (e i) (e i) := by
    have hconst : HasFDerivAt (fun _ : Vec n => e i) (0 : Vec n →L[ℝ] Vec n) x :=
      hasFDerivAt_const _ _
    have hd := (((hgrad φ hφ).differentiable one_ne_zero x).hasFDerivAt).clm_apply hconst
    change fderiv ℝ (fun z : Vec n => fderiv ℝ φ z (e i)) x (e i) = _
    simp [hd.fderiv]
  change (∫ x, (∑ i : Fin n, fderiv ℝ (D φ i) x (e i)) • w x) =
    (∫ x, φ x • S x) - ∑ i, ∫ x, D φ i x • F i x
  have hleft : (∫ x, (∑ i : Fin n, fderiv ℝ (D φ i) x (e i)) • w x) =
      ∫ x, Δ φ x • w x := by
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [heval, Δ]
  rw [hleft, hphi]
  abel

end Schauder
