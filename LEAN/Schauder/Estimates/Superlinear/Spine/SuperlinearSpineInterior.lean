import Schauder.Estimates.Superlinear.Spectral.SuperlinearSpectralInterior
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineCoefficients
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescale
import Schauder.Estimates.Superlinear.Spine.SuperlinearSpineRescaledData

/-! The uniform interior estimate on balls at a fixed fraction of the spine distance. -/

namespace Schauder

open Metric Set
open scoped ContDiff Laplacian NNReal

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

/-- Rescaling by the center radius gives each of the five spectral quantities
a common size and Hölder bound of order ρ^α on the fixed inner ball. -/
theorem exists_uniform_superlinear_spine_interior_estimate
    {ι κ : Type*} [Fintype ι] [Fintype κ] (φ : ContDiffBump (0 : V)) (k : ℕ)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (e : OrthonormalBasis ι ℝ V) (i₀ : ι) (terms : κ → SuperlinearResolventTerm V) :
    let r := superlinearRadius (e i₀)
    let U := superlinearUnitCylinder (e i₀)
    ∃ C : ℝ≥0, ∀ (eigen : ℕ → ℝ), (∀ i, 0 ≤ eigen i) →
      ∀ {q Aq f : V → CountableAngularModes} {M : ℝ≥0},
        ContDiffOn ℝ 2 q U →
        (∀ x ∈ U, ‖x - r x • e i₀‖ ≤ 7 / 8 → ‖q x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
        (∀ x ∈ U, ‖f x‖ ≤ (M : ℝ) * r x ^ (α : ℝ)) →
        HolderOnWith M α f U →
        (∀ x ∈ U, ∀ i, Aq x i = (eigen i : ℂ) * q x i) →
        (∀ x ∈ U, r x ^ 2 • Δ q x +
          fderiv ℝ q x ((((k : ℝ) + 1) * r x) • e i₀) = f x + Aq x) →
        ∀ {p : V} (hp : 0 < r p), r p < 1 / 2 → ‖p - r p • e i₀‖ < 1 / 2 →
          let u := fun x => q (p + r p • x)
          let B : ℝ≥0 := C * M * ⟨r p ^ (α : ℝ), Real.rpow_nonneg hp.le _⟩
          ∀ j, ∃ F : ball (0 : V) (1 / 16) → CountableAngularModes,
            (∀ x i, F x i = superlinearSpectralTerm (terms j) eigen u x i) ∧
            (∀ x, ‖F x‖ ≤ (B : ℝ)) ∧ HolderWith B α F := by
  intro r U
  let v := e i₀
  have hv : ‖v‖ = 1 := e.orthonormal.norm_eq_one i₀
  let D : ℝ≥0 := 2 * (k + 1)
  let aMin : ℝ≥0 := 1 / 2
  have haMin : 0 < aMin := by norm_num [aMin]
  obtain ⟨C, hC⟩ := exists_uniform_superlinear_spectral_interior_estimate
    φ hα₀ hα₁ e i₀ terms haMin 8 D (r := 1 / 16) (R := 1 / 8)
    0 0 (by norm_num) (by norm_num)
  refine ⟨34 * C, ?_⟩
  intro eigen heigen q Aq f M hq hqsize hfsize hfhold hAq heq p hp hp₁ hpd u B j
  let ρ := r p
  let T (x : V) := p + ρ • x
  let S := ball (0 : V) (1 / 8)
  let a (x : V) := ((1 + r x) ^ 2)⁻¹
  let b (x : V) := ((k : ℝ) + 1) / (1 + r x)
  let H : ℝ≥0 := ⟨ρ ^ (α : ℝ), Real.rpow_nonneg hp.le _⟩
  have hT : MapsTo T S U := mapsTo_superlinearSpine_rescale hv rfl hp hp₁ hpd
  have hU : IsOpen U :=
    (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
      (contDiff_superlinearRadius v (m := 0)).continuous).inter
      ((isOpen_lt (contDiff_superlinearRadius v (m := 0)).continuous
        (continuous_const : Continuous (fun _ : V => (1 : ℝ)))).inter
        (isOpen_lt (continuous_const : Continuous (fun _ : V => (0 : ℝ)))
          (contDiff_superlinearTentHeight v (m := 0)).continuous))
  have hTdiff : ContDiff ℝ 2 T := contDiff_const.add (contDiff_id.const_smul ρ)
  have hu : ContDiffOn ℝ 2 u S := hq.comp hTdiff.contDiffOn hT
  have hscaled (x : V) (hx : x ∈ S) :
      r (T x) ^ (α : ℝ) ≤ 2 * ρ ^ (α : ℝ) := by
    have hgeom := superlinearSpine_rescale_geometry hv rfl hp hp₁ hpd hx
    have hα : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
    calc
      _ ≤ ((9 / 8) * ρ) ^ (α : ℝ) :=
        Real.rpow_le_rpow (hT hx).1.le hgeom.2.2.1 α.coe_nonneg
      _ = (9 / 8 : ℝ) ^ (α : ℝ) * ρ ^ (α : ℝ) := Real.mul_rpow (by norm_num) hp.le
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 9 / 8) hα).trans
          (by rw [Real.rpow_one]; norm_num)) H.coe_nonneg
  have huSize (x : V) (hx : x ∈ S) : ‖u x‖ ≤ (↑(2 * M * H) : ℝ) := by
    have hxnorm := (superlinearSpine_rescale_geometry hv rfl hp hp₁ hpd hx).2.2.2
    calc
      ‖u x‖ ≤ (M : ℝ) * r (T x) ^ (α : ℝ) := hqsize _ (hT hx) hxnorm
      _ ≤ (M : ℝ) * (2 * ρ ^ (α : ℝ)) := mul_le_mul_of_nonneg_left (hscaled x hx) M.coe_nonneg
      _ = _ := by push_cast; change (M : ℝ) * (2 * ρ ^ (α : ℝ)) = 2 * M * ρ ^ (α : ℝ); ring
  obtain ⟨hapos, hLip, ha, hb⟩ := superlinear_spine_coefficient_bounds hv k hα₁.le
  have hf : HolderBoundOn α S (f ∘ T) (2 * M * H) :=
    holderBoundOn_superlinearSpine_rescale hv rfl hp hp₁ hpd hα₁.le hfsize hfhold
  have hsrc : HolderBoundOn α S (fun x => a x • f (T x)) (32 * M * H) := by
    have hs := ha.smul hf
    change HolderBoundOn α S (fun x => a x • f (T x)) (2 * 8 * (2 * M * H)) at hs
    rw [show (2 : ℝ≥0) * 8 * (2 * M * H) = 32 * M * H by ring] at hs
    exact hs
  have hgraph (x : V) (hx : x ∈ S) (i : ℕ) : Aq (T x) i = (eigen i : ℂ) * u x i :=
    hAq _ (hT hx) i
  have hscaledEq (x : V) (hx : x ∈ S) :
      Δ u x + b x • fderiv ℝ u x (e i₀) - a x • Aq (T x) = a x • f (T x) :=
    superlinear_spine_rescaled_equation rfl (hT hx).1
      ((hq.contDiffAt (hU.mem_nhds (hT hx))).differentiableAt (by norm_num)) (heq _ (hT hx))
  obtain ⟨F, hF, hFsup, hFhold⟩ :=
    hC eigen heigen hapos hLip hb hu huSize hsrc hgraph hscaledEq j
  have hconst : C * (2 * M * H + 32 * M * H) = B := by
    change C * (2 * M * H + 32 * M * H) = (34 * C) * M * H
    ring
  rw [hconst] at hFsup hFhold
  exact ⟨F, hF, hFsup, hFhold⟩

end

end Schauder
