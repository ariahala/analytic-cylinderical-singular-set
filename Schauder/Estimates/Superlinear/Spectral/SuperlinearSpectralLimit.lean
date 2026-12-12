import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Topology.MetricSpace.Holder

/-!
# Passing angular truncation bounds to the full spectral Hilbert space

A uniform bound on the finite angular projections gives square summability
of each coefficient sequence. Applying the same bound to differences
preserves the Hölder constant.
-/

namespace Schauder

open scoped BigOperators ENNReal NNReal Laplacian Topology

private theorem sum_range_norm_sq_le_of_truncation_norm_le {z : ℕ → ℂ} {m : ℕ} {M : ℝ}
    (h : ‖(WithLp.toLp 2 (fun i : Fin m => z i) : EuclideanSpace ℂ (Fin m))‖ ≤ M) :
    ∑ i ∈ Finset.range m, ‖z i‖ ^ 2 ≤ M ^ 2 := by
  have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hsq
  change ∑ i : Fin m, ‖z i‖ ^ 2 ≤ M ^ 2 at hsq
  rwa [Fin.sum_univ_eq_sum_range (fun i => ‖z i‖ ^ 2)] at hsq

private theorem norm_lp_two_le_of_finite_projections (z : lp (fun _ : ℕ => ℂ) 2)
    {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ m, ‖(WithLp.toLp 2 (fun i : Fin m => z i) : EuclideanSpace ℂ (Fin m))‖ ≤ M) :
    ‖z‖ ≤ M := by
  refine lp.norm_le_of_tsum_le (by norm_num : 0 < (2 : ℝ≥0∞).toReal) hM ?_
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    Real.tsum_le_of_sum_range_le (fun i => sq_nonneg ‖z i‖)
      (fun m => sum_range_norm_sq_le_of_truncation_norm_le (h m))

/-- Uniform bounds on every finite truncation yield a map into the full angular
Hilbert space with the same sup and Hölder bounds. The map is defined on the
domain where the estimates hold and has exactly the specified coefficients. -/
theorem exists_lp_two_holderWith_of_finite_projections {X : Type*} [PseudoMetricSpace X]
    {s : Set X} (c : X → ℕ → ℂ) {α M H : ℝ≥0}
    (hsize : ∀ m x, x ∈ s →
      ‖(WithLp.toLp 2 (fun i : Fin m => c x i) : EuclideanSpace ℂ (Fin m))‖ ≤ M)
    (hhold : ∀ m, HolderOnWith H α
      (fun x => (WithLp.toLp 2 (fun i : Fin m => c x i) : EuclideanSpace ℂ (Fin m))) s) :
    ∃ f : s → lp (fun _ : ℕ => ℂ) 2,
      (∀ x i, f x i = c x i) ∧ (∀ x, ‖f x‖ ≤ M) ∧ HolderWith H α f := by
  have hmem (x : s) : Memℓp (c x) 2 := by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      summable_of_sum_range_le (fun i => sq_nonneg ‖c x i‖)
        (fun m => sum_range_norm_sq_le_of_truncation_norm_le (hsize m x x.property))
  let f (x : s) : lp (fun _ : ℕ => ℂ) 2 := ⟨c x, hmem x⟩
  refine ⟨f, fun x i => rfl, fun x => norm_lp_two_le_of_finite_projections (f x) M.coe_nonneg
    (fun m => hsize m x x.property), ?_⟩
  apply holderOnWith_univ.mp
  refine HolderOnWith.of_dist_le fun x _ y _ => ?_
  rw [dist_eq_norm]
  refine norm_lp_two_le_of_finite_projections (f x - f y)
    (mul_nonneg H.coe_nonneg (Real.rpow_nonneg dist_nonneg _)) fun m => ?_
  have hm := (hhold m).dist_le x.property y.property
  rw [dist_eq_norm] at hm
  exact hm

private theorem norm_initial_segment_le {m : ℕ} (z : lp (fun _ : ℕ => ℂ) 2) :
    ‖(WithLp.toLp 2 (fun i : Fin m => z i) : EuclideanSpace ℂ (Fin m))‖ ≤ ‖z‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have hnorm : ‖z‖ ^ 2 = ∑' i, ‖z i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum hp z
  have hsum : Summable (fun i => ‖z i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.memℓp z).summable hp
  rw [PiLp.norm_eq_of_L2, Real.sqrt_le_left (norm_nonneg _)]
  change ∑ i : Fin m, ‖z i‖ ^ 2 ≤ ‖z‖ ^ 2
  rw [Fin.sum_univ_eq_sum_range (fun i => ‖z i‖ ^ 2), hnorm]
  exact hsum.sum_le_tsum _ fun _ _ => sq_nonneg _

/-- The projection onto the first angular coefficients. -/
noncomputable def angularTruncate (m : ℕ) :
    lp (fun _ : ℕ => ℂ) 2 →L[ℂ] EuclideanSpace ℂ (Fin m) :=
  LinearMap.mkContinuous
    { toFun := fun z => WithLp.toLp 2 (fun i : Fin m => z i)
      map_add' := fun _ _ => PiLp.ext fun _ => rfl
      map_smul' := fun _ _ => PiLp.ext fun _ => rfl }
    1 (by
      intro z
      change ‖(WithLp.toLp 2 (fun i : Fin m => z i) : EuclideanSpace ℂ (Fin m))‖ ≤ 1 * ‖z‖
      rw [one_mul]
      exact norm_initial_segment_le z)

@[simp]
theorem angularTruncate_apply {m : ℕ} (z : lp (fun _ : ℕ => ℂ) 2) (i : Fin m) :
    angularTruncate m z i = z i := rfl

theorem norm_angularTruncate_apply_le (m : ℕ) (z : lp (fun _ : ℕ => ℂ) 2) :
    ‖angularTruncate m z‖ ≤ ‖z‖ :=
  norm_initial_segment_le z

theorem norm_angularTruncate_le_one (m : ℕ) : ‖angularTruncate m‖ ≤ 1 :=
  (angularTruncate m).opNorm_le_bound zero_le_one fun z =>
    (norm_angularTruncate_apply_le m z).trans_eq (one_mul _).symm

/-- Truncation preserves the Hölder bound with its original constant. -/
theorem HolderOnWith.angularTruncate {X : Type*} [PseudoMetricSpace X] {s : Set X}
    {f : X → lp (fun _ : ℕ => ℂ) 2} {H α : ℝ≥0} (h : HolderOnWith H α f s) (m : ℕ) :
    HolderOnWith H α (Schauder.angularTruncate m ∘ f) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy => ?_
  calc
    dist ((Schauder.angularTruncate m ∘ f) x) ((Schauder.angularTruncate m ∘ f) y)
        ≤ dist (f x) (f y) := by
      simp only [Function.comp_apply, dist_eq_norm, ← map_sub]
      exact norm_angularTruncate_apply_le _ _
    _ ≤ _ := h.dist_le hx hy

section Derivatives

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {u : V → lp (fun _ : ℕ => ℂ) 2} {x : V}

/-- First derivatives commute with finite angular projection. -/
theorem fderiv_angularTruncate (m : ℕ) (hu : DifferentiableAt ℝ u x) :
    fderiv ℝ (angularTruncate m ∘ u) x =
      ((angularTruncate m).restrictScalars ℝ).comp (fderiv ℝ u x) :=
  ((angularTruncate m).restrictScalars ℝ).fderiv_comp_left hu

theorem fderiv_angularTruncate_apply (m : ℕ) (hu : DifferentiableAt ℝ u x) (v : V) :
    fderiv ℝ (angularTruncate m ∘ u) x v = angularTruncate m (fderiv ℝ u x v) :=
  DFunLike.congr_fun (fderiv_angularTruncate m hu) v

/-- Iterated derivatives commute with finite angular projection at each smooth point. -/
theorem iteratedFDeriv_angularTruncate (m : ℕ) {k : ℕ} (hu : ContDiffAt ℝ k u x) :
    iteratedFDeriv ℝ k (angularTruncate m ∘ u) x =
      ((angularTruncate m).restrictScalars ℝ).compContinuousMultilinearMap
        (iteratedFDeriv ℝ k u x) :=
  ((angularTruncate m).restrictScalars ℝ).iteratedFDeriv_comp_left hu le_rfl

/-- Second directional derivatives commute with finite angular projection. -/
theorem fderiv_fderiv_angularTruncate_apply (m : ℕ) (hu : ContDiffAt ℝ 2 u x) (v w : V) :
    fderiv ℝ (fun y => fderiv ℝ (angularTruncate m ∘ u) y w) x v =
      angularTruncate m (fderiv ℝ (fun y => fderiv ℝ u y w) x v) := by
  have hnear : (fun y => fderiv ℝ (angularTruncate m ∘ u) y w) =ᶠ[𝓝 x]
      angularTruncate m ∘ fun y => fderiv ℝ u y w :=
    (hu.eventually (by norm_num)).mono fun _ hy =>
      fderiv_angularTruncate_apply m (hy.differentiableAt (by norm_num)) w
  rw [hnear.fderiv_eq]
  exact fderiv_angularTruncate_apply m
    (((hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      (by norm_num)) v

end Derivatives

/-- The Laplacian commutes with finite angular projection. -/
theorem laplacian_angularTruncate {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {u : V → lp (fun _ : ℕ => ℂ) 2} {x : V} (m : ℕ)
    (hu : ContDiffAt ℝ 2 u x) :
    Δ (angularTruncate m ∘ u) x = angularTruncate m (Δ u x) :=
  hu.laplacian_CLM_comp_left (l := (angularTruncate m).restrictScalars ℝ)

end Schauder
