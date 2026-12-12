import Schauder.Estimates.DegreeOne.Height.DegreeOneHeightWeakAll
import Schauder.Analysis.Holder.CylinderHolderAlgebra
import Schauder.PDE.Radial.Lifting.FlatRadialLiftRegularity
import Schauder.PDE.Interior.InteriorRepresentativeJetAgreement
import Schauder.PDE.Interior.Poisson.WeakPoissonRepresentativeRestriction

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology

private theorem continuousOn_degree_one_height {k n d : ℕ} (i : Fin k)
    (z : Point n → Vec d) (hz : ContDiffOn ℝ 2 z (cylinder n 1)) (hbound : cylSup 1 z < ⊤) :
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let W (x : Vec (k + n)) := (L x).1 i • z (‖(L x).1‖, (L x).2)
    ContinuousOn W (Metric.ball 0 1) := by
  intro L W
  let B : Set (Vec (k + n)) := Metric.ball 0 1
  let U : Set (Vec (k + n)) := B \ {x | (L x).1 = 0}
  let a (x : Vec (k + n)) : ℝ := (L x).1 i
  have ha : Continuous a := (EuclideanSpace.proj i).continuous.comp L.continuous.fst
  have hreg := flatRadialLift_contDiffOn_and_mem_cylinder (k := k) z hz
  have hU : IsOpen U := Metric.isOpen_ball.sdiff (isClosed_eq L.continuous.fst continuous_const)
  have hWU : ContinuousOn W U := ha.continuousOn.smul hreg.2.continuousOn
  intro x hx
  by_cases hx₀ : (L x).1 = 0
  · have hax : a x = 0 := by simp [a, hx₀]
    have hWx : W x = 0 := by simp [W, hx₀]
    change Tendsto W (𝓝[B] x) (𝓝 (W x))
    rw [hWx]
    have hlim : Tendsto (fun y => ‖a y‖ * (cylSup 1 z).toReal) (𝓝[B] x) (𝓝 0) := by
      have ht : Tendsto (fun y => ‖a y‖ * (cylSup 1 z).toReal) (𝓝[B] x)
          (𝓝 (‖a x‖ * (cylSup 1 z).toReal)) :=
        (ha.continuousWithinAt (s := B) (x := x)).norm.mul_const _
      simpa only [hax, norm_zero, zero_mul] using ht
    apply squeeze_zero_norm' _ hlim
    filter_upwards [self_mem_nhdsWithin (s := B) (a := x)] with y hy
    by_cases hy₀ : (L y).1 = 0
    · simp [W, a, hy₀]
    · rw [show W y = a y • z (‖(L y).1‖, (L y).2) from rfl, norm_smul]
      exact mul_le_mul_of_nonneg_left (norm_le_toReal_cylSup hbound (hreg.1 y ⟨hy, hy₀⟩))
        (norm_nonneg _)
  · exact (hWU.continuousAt (hU.mem_nhds ⟨hx, hx₀⟩)).continuousWithinAt

/-- Bounded degree-one heights with Hölder divergence data are continuously
differentiable across the flat spine, with a uniform Hölder gradient bound. -/
theorem exists_degree_one_height_interior_estimate
    (k n : ℕ) (hk : 1 ≤ k) (hn : 1 ≤ n) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ≥0, ∀ (d : ℕ) (M K : ℝ≥0) (z f : Point n → Vec d),
    ContDiffOn ℝ 2 z (cylinder n 1) → cylSup 1 z < ⊤ →
    (∀ p ∈ cylinder n 1, ‖p.1 • z p‖ ≤ (M : ℝ)) → cylHolder α 1 f < ⊤ →
    (∀ p ∈ cylinder n 1, degreeOneOp k z p = (p.1 ^ 2)⁻¹ • f p) →
    degree_one_weak k z f →
    let L : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let O : Set (Vec (k + n)) := Metric.ball 0 (3 / 4)
    let W (i : Fin k) (x : Vec (k + n)) := (L x).1 i • z (‖(L x).1‖, (L x).2)
    let F (i : Fin k) (x : Vec (k + n)) :=
      ((L x).1 i / ‖(L x).1‖ ^ 2) • f (‖(L x).1‖, (L x).2)
    (∀ i : Fin k, ∃ J : Fin (k + n) → Vec (k + n) → Vec d,
      (∀ j, HolderOnWith K α (J j) B ∧ ∀ x ∈ B, ‖J j x‖ ≤ (K : ℝ)) ∧
      ∀ φ : Vec (k + n) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
        (∫ x in B, φ x • F i x) =
          -(∫ x in B, ∑ j : Fin (k + n), fderiv ℝ φ x (EuclideanSpace.single j 1) • J j x)) →
    ∀ i : Fin k, ContDiffOn ℝ 1 (W i) O ∧ (∀ x ∈ O, ‖W i x‖ ≤ (M : ℝ)) ∧
      (∀ x ∈ O, ‖fderiv ℝ (W i) x‖ ≤ ((C * (M + K) : ℝ≥0) : ℝ)) ∧
      HolderOnWith (C * (M + K)) α (fderiv ℝ (W i)) O := by
  obtain ⟨C, hC⟩ := interior_schauder_weak_divergence (k + n) α (by omega) hα hα₁
  refine ⟨2 * C, ?_⟩
  intro d M K z f hz hzSup hzM hf hEq hw L B O W F hJ i
  obtain ⟨J, hJbounds, hJweak⟩ := hJ i
  obtain ⟨hWm, hWbound, hWweak⟩ :=
    degree_one_height_weakPoisson_all hk hn hα hα₁ M i z f hz hzSup hzM hf hEq hw
  let e (j : Fin (k + n)) : Vec (k + n) := EuclideanSpace.basisFun (Fin (k + n)) ℝ j
  have hweak (φ : Vec (k + n) → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφB : tsupport φ ⊆ B) :
      (∫ x in B, (∑ j : Fin (k + n), fderiv ℝ (fun z => fderiv ℝ φ z (e j)) x (e j)) • W i x) =
        -∑ j : Fin (k + n), ∫ x in B, fderiv ℝ φ x (e j) • J j x := by
    let a (j : Fin (k + n)) (x : Vec (k + n)) := fderiv ℝ φ x (e j) • J j x
    have hi (j : Fin (k + n)) : IntegrableOn (a j) B := by
      have hs : tsupport (a j) ⊆ tsupport φ :=
        (tsupport_smul_subset_left (fun x => fderiv ℝ φ x (e j)) (J j)).trans
          (tsupport_fderiv_apply_subset ℝ (e j))
      have hc : Continuous (fun x => fderiv ℝ φ x (e j)) :=
        (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hd : ContinuousOn (a j) B := hc.continuousOn.smul ((hJbounds j).1.continuousOn hα)
      exact ((integrableOn_iff_integrable_of_support_subset ((subset_tsupport (a j)).trans hs)).mp
        ((hd.mono hφB).integrableOn_compact hφc)).integrableOn
    have hLap (x : Vec (k + n)) (j : Fin (k + n)) :
        fderiv ℝ (fun z => fderiv ℝ φ z (e j)) x (e j) =
          fderiv ℝ (fderiv ℝ φ) x (e j) (e j) := by
      let E := ContinuousLinearMap.apply ℝ ℝ (e j)
      have h' := ((hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x).hasFDerivAt
      have hD : fderiv ℝ (fun z => fderiv ℝ φ z (e j)) x =
          E.comp (fderiv ℝ (fderiv ℝ φ) x) := (E.hasFDerivAt.comp x h').fderiv
      simp only [hD, ContinuousLinearMap.comp_apply, E, ContinuousLinearMap.apply_apply]
    simp_rw [hLap]
    rw [show (∑ j : Fin (k + n), ∫ x in B, fderiv ℝ φ x (e j) • J j x) =
        ∫ x in B, ∑ j : Fin (k + n), fderiv ℝ φ x (e j) • J j x from
      (integral_finsetSum Finset.univ (fun j _ => hi j)).symm]
    simpa only [e, EuclideanSpace.basisFun_apply] using
      (hWweak φ hφ hφc hφB).trans (hJweak φ hφ hφc hφB)
  obtain ⟨V, hVeq, hV, hVD, hVH⟩ :=
    hC d (W i) J M K K hWm hWbound (fun j => (hJbounds j).1) (fun j => (hJbounds j).2) hweak
  have hOB : O ⊆ B := Metric.ball_subset_ball (by norm_num)
  have hcont := (continuousOn_degree_one_height i z hz hzSup).mono hOB
  obtain ⟨hEqV, hEqD, _⟩ := eqOn_jets_of_ae_eq_on_open_subset
    Metric.isOpen_ball.measurableSet Metric.isOpen_ball Subset.rfl hVeq hV.continuousOn hcont
  have hsum : M + K + K ≤ 2 * (M + K) := by
    rw [two_mul]
    exact add_le_add le_rfl (le_add_of_nonneg_left zero_le)
  have hCD : C * (M + K + K) ≤ 2 * C * (M + K) := by
    calc
      _ ≤ C * (2 * (M + K)) := mul_le_mul_of_nonneg_left hsum zero_le
      _ = _ := by ring
  refine ⟨hV.congr (fun _ hx => (hEqV hx).symm), ?_, ?_, ?_⟩
  · apply norm_le_of_ae_norm_le_on_open Metric.isOpen_ball hcont
    exact ae_restrict_of_ae_restrict_of_subset hOB hWbound
  · intro x hx
    rw [← hEqD hx]
    exact (hVD x hx).trans (NNReal.coe_le_coe.mpr hCD)
  · intro x hx y hy
    rw [← hEqD hx, ← hEqD hy]
    exact (hVH.mono_const hCD).edist_le hx hy

end Schauder
