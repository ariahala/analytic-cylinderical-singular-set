import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineInterior
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineJetRescale
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineLocalVariation
import Schauder.PDE.Radial.Coordinates.RadialScaleHolderPatching

/-! Patching the annular estimates into weighted Hölder estimates at the spine. -/

namespace Schauder

open Metric Set
open scoped ContDiff InnerProductSpace Laplacian NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- The cylinder of half radius used for the weighted estimates. -/
def superlinearHalfCylinder (e : V) : Set V :=
  {p | 0 < superlinearRadius e p ∧ superlinearRadius e p < 1 / 2 ∧
    ‖p - superlinearRadius e p • e‖ < 1 / 2}

private theorem abs_sub_superlinearRadius_le_dist {e : V} (he : ‖e‖ = 1) (p q : V) :
    |superlinearRadius e p - superlinearRadius e q| ≤ dist p q := by
  rw [superlinearRadius, superlinearRadius, ← inner_sub_right, dist_eq_norm]
  simpa only [he, one_mul] using abs_real_inner_le_norm e (p - q)

/-- The five arrays of the zero-trace estimate have joint Hölder bounds and
pointwise radial decay. The constant is independent of the eigenvalue sequence. -/
theorem exists_uniform_superlinear_spine_jets
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let r := superlinearRadius (e i₀)
    let U := superlinearUnitCylinder (e i₀)
    let W := superlinearHalfCylinder (e i₀)
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ {q Aq f : V → CountableAngularModes} {M : ℝ≥0},
        ContDiffOn ℝ 2 q U →
        (∀ x ∈ U, ‖x - r x • e i₀‖ ≤ 7 / 8 → ‖q x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
        (∀ x ∈ U, ‖f x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
        HolderOnWith M α f U →
        (∀ x ∈ U, ∀ i, Aq x i = (eigen i : ℂ) * q x i) →
        (∀ x ∈ U, r x ^ 2 • Δ q x +
          fderiv ℝ q x ((((k : ℝ) + 1) * r x) • e i₀) = f x + Aq x) →
        ∀ j, ∃ H : V → CountableAngularModes,
          (∀ x ∈ W, ∀ i, H x i = superlinearWeightedSpectralTerm (terms j) eigen (e i₀) q x i) ∧
          (∀ x ∈ W, ‖H x‖ ≤ (↑(C * M) : ℝ) * r x ^ (α : ℝ)) ∧
          HolderOnWith (C * M) α H W := by
  classical
  intro r U W
  let v := e i₀
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_spine_interior_estimate φ k hα₀ hα₁ e i₀ terms
  refine ⟨165 * C, ?_⟩
  intro eigen heigen q Aq f M hq hqSize hfSize hfHold hAq heq j
  let ϑ := terms j
  have horder : ϑ.baseOrder ≤ 2 := by cases ϑ <;> simp [SuperlinearResolventTerm.baseOrder]
  let S := ball (0 : V) (1 / 16)
  let z₀ : S := ⟨0, mem_ball_self (by norm_num)⟩
  let B (p : W) : ℝ≥0 := C * M * ⟨r p ^ (α : ℝ), Real.rpow_nonneg p.2.1.le _⟩
  let T (p : W) (x : V) := (p : V) + r p • x
  have hlocal (p : W) :
      ∃ F : S → CountableAngularModes,
        (∀ x i, F x i = superlinearSpectralTerm ϑ eigen (q ∘ T p) x i) ∧
        (∀ x, ‖F x‖ ≤ (B p : ℝ)) ∧ HolderWith (B p) α F :=
    hC eigen heigen hq hqSize hfSize hfHold hAq heq p.2.1 p.2.2.1 p.2.2.2 j
  let F (p : W) := (hlocal p).choose
  have hF (p : W) := (hlocal p).choose_spec
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
      (contDiff_superlinearRadius v (m := 0)).continuous).inter
      ((isOpen_lt (contDiff_superlinearRadius v (m := 0)).continuous
        (continuous_const : Continuous (fun _ : V => (1 : ℝ)))).inter
        (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
          (contDiff_superlinearTentHeight v (m := 0)).continuous))
  have hTmem (p : W) (x : S) : T p x ∈ U :=
    mapsTo_superlinearSpine_rescale hv rfl p.2.1 p.2.2.1 p.2.2.2
      (ball_subset_ball (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8) x.2)
  have hcoeff (p : W) (x : S) (i : ℕ) :
      superlinearWeightedSpectralTerm ϑ eigen v q (T p x) i =
        ((((1 + r x) ^ ϑ.baseOrder : ℝ)) : ℂ) * F p x i := by
    have hqAt := hq.contDiffAt (hU.mem_nhds (hTmem p x))
    have hradius : superlinearRadius v (T p x) / r p = 1 + r x := by
      change superlinearRadius v ((p : V) + r p • (x : V)) / r p = _
      rw [superlinearRadius_rescale v (p : V) (x : V) (r p)]
      change (r p + r p * r x) / r p = _
      exact (div_eq_iff (show r p ≠ 0 from p.2.1.ne')).mpr (by ring)
    have he := superlinearWeightedSpectralTerm_rescale ϑ eigen (e := v) p.2.1.ne' hqAt i
    change superlinearWeightedSpectralTerm ϑ eigen v q (T p x) i =
      (((superlinearRadius v (T p x) / r p) ^ ϑ.baseOrder : ℝ) : ℂ) *
        superlinearSpectralTerm ϑ eigen (q ∘ T p) x i at he
    rw [hradius, ← (hF p).1 x i] at he
    exact he
  let H (x : V) : CountableAngularModes := if hx : x ∈ W then F ⟨x, hx⟩ z₀ else 0
  have hH (p : W) : H p = F p z₀ := dif_pos p.2
  have hcenter (p : W) : T p z₀ = p := by simp [T, z₀]
  have hrep (p : W) (i : ℕ) :
      H p i = superlinearWeightedSpectralTerm ϑ eigen v q p i := by
    have h := hcoeff p z₀ i
    rw [hcenter p] at h
    change superlinearWeightedSpectralTerm ϑ eigen v q p i =
      (((1 + r (0 : V)) ^ ϑ.baseOrder : ℝ) : ℂ) * F p z₀ i at h
    simpa only [r, superlinearRadius, inner_zero_right, add_zero, one_pow, Complex.ofReal_one,
      one_mul, hH p] using h.symm
  have hsize₀ (p : W) : ‖H p‖ ≤ (C : ℝ) * M * r p ^ (α : ℝ) := by
    rw [hH p]
    exact (hF p).2.1 z₀
  have hsize (p : V) (hp : p ∈ W) : ‖H p‖ ≤ (5 * (C : ℝ) * M) * r p ^ (α : ℝ) :=
    (hsize₀ ⟨p, hp⟩).trans (by
      have hm : 0 ≤ (C : ℝ) * M * r p ^ (α : ℝ) := by
        exact mul_nonneg (mul_nonneg C.coe_nonneg M.coe_nonneg) (Real.rpow_nonneg hp.1.le _)
      linarith only [hm])
  have hnear (p : V) (hp : p ∈ W) (w : V) (hw : w ∈ W) (hd : 16 * dist p w < r p) :
      ‖H p - H w‖ ≤ (5 * (C : ℝ) * M) * dist p w ^ (α : ℝ) := by
    let x : V := (r p)⁻¹ • (w - p)
    have hnorm : ‖x‖ = dist p w / r p := by
      rw [show x = (r p)⁻¹ • (w - p) from rfl, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hp.1.le), ← dist_eq_norm, dist_comm w p,
        div_eq_mul_inv, mul_comm]
    have hx : x ∈ S := by
      rw [mem_ball, dist_zero_right, hnorm, div_lt_iff₀ hp.1]
      linarith only [hd]
    let y : S := ⟨x, hx⟩
    let pp : W := ⟨p, hp⟩
    let ww : W := ⟨w, hw⟩
    have hmap : T pp y = w := by
      change p + r p • ((r p)⁻¹ • (w - p)) = _
      rw [smul_smul, mul_inv_cancel₀ hp.1.ne', one_smul]
      abel
    have heqH : H w = (1 + r x) ^ ϑ.baseOrder • F pp y := by
      ext i
      have h := hcoeff pp y i
      rw [hmap, ← hrep ww i] at h
      simpa only [lp.coeFn_smul, Pi.smul_apply, Complex.real_smul] using h
    have hb := norm_sub_superlinearSpine_rescale_pow_smul_le hv hα₁.le
      (hF pp).2.1 (hF pp).2.2 horder y
    rw [hH pp, heqH]
    refine hb.trans_eq ?_
    change 5 * (B pp : ℝ) * ‖x‖ ^ (α : ℝ) = _
    have hB : (B pp : ℝ) = (C : ℝ) * M * r p ^ (α : ℝ) := rfl
    rw [hB, hnorm, Real.div_rpow dist_nonneg hp.1.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hp.1 (α : ℝ))] <;> ring
  refine ⟨H, fun p hp => hrep ⟨p, hp⟩, ?_, HolderOnWith.of_dist_le ?_⟩
  · intro p hp
    have h := hsize p hp
    push_cast
    nlinarith only [h, mul_nonneg (mul_nonneg C.coe_nonneg M.coe_nonneg)
      (Real.rpow_nonneg hp.1.le (α : ℝ))]
  · intro p hp w hw
    rw [dist_eq_norm]
    have h := holder_of_radial_scale_bounds H W r dist α hα₁.le
      (5 * (C : ℝ) * M) 16 (by positivity) (by norm_num)
      (fun _ h => h.1.le) (abs_sub_superlinearRadius_le_dist hv) hsize hnear p hp w hw
    simpa only [NNReal.coe_mul, NNReal.coe_ofNat, show ((2 : ℝ) * 16 + 1) = 33 by norm_num] using
      h.trans_eq (by ring)

end

end Schauder
