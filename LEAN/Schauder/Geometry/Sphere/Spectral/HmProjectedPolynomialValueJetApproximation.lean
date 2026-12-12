import Schauder.Geometry.Sphere.Spectral.HmProjectedPolynomialUniformDensity
import Schauder.Geometry.Sphere.Sobolev.HmUniformValueJetBound
import Schauder.Geometry.Sphere.Sobolev.HmSmoothTangentValueJetRealization
import Schauder.Geometry.Sphere.Spectral.HmAmbientGradientModeSmoothCore

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace Manifold Topology

noncomputable section

private theorem hm_polynomial_contDiffOn_coord {a : ℕ} {s : Set (Vec 3)}
    {f : Vec 3 → Vec 3} (hf : ContDiffOn ℝ a f s) (j : Fin 3) :
    ContDiffOn ℝ a (fun x => f x j) s := by
  let L : Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hf

private theorem hm_polynomial_contDiffOn_assemble {a : ℕ} {s : Set (Vec 3)}
    {f : Vec 3 → Fin 3 → ℝ} (hf : ∀ j, ContDiffOn ℝ a (fun x => f x j) s) :
    ContDiffOn ℝ a (fun x => WithLp.toLp 2 (f x)) s := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

private theorem hm_polynomial_contDiffOn_eval (a : ℕ) (s : Set (Vec 3))
    (q : MvPolynomial (Fin 3) ℝ) :
    ContDiffOn ℝ a (fun x : Vec 3 => MvPolynomial.eval (fun j => x j) q) s := by
  have hid : ContDiffOn ℝ a (fun x : Vec 3 => x) s := contDiffOn_id
  induction q using MvPolynomial.induction_on
  · rename_i r
    simpa only [MvPolynomial.eval_C] using
      (contDiffOn_const : ContDiffOn ℝ a (fun _ : Vec 3 => r) s)
  · rename_i p q hp hq
    simpa only [MvPolynomial.eval_add] using hp.add hq
  · rename_i p j hp
    simpa only [MvPolynomial.eval_mul, MvPolynomial.eval_X] using
      hp.mul (hm_polynomial_contDiffOn_coord hid j)

theorem LinkAtlas.exists_hmProjectedPolynomial_valueJet_norm_sub_lt
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : Continuous u) (htan : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (v : LinkJetL2 P 0)
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (c : Fin 3 → MvPolynomial (Fin 3) ℝ) (w : LinkJetL2 P 0),
      (∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (w t) p = hmWeightedJet P
          (fun θ => hmTangentProjection θ
            (WithLp.toLp 2 (fun a : Fin 3 =>
              MvPolynomial.eval (fun b : Fin 3 => θ.val b) (c a)))) t p) ∧
      ‖v - w‖ < ε := by
  obtain ⟨C, hC, hbound⟩ := P.exists_hmValueJet_norm_sub_le_uniform
  let δ : ℝ := ε / (C + 1)
  have hden : 0 < C + 1 := add_pos_of_nonneg_of_pos hC zero_lt_one
  have hδ : 0 < δ := div_pos hε hden
  have hδmul : δ * (C + 1) = ε := (eq_div_iff hden.ne').mp rfl
  have hCδ : C * δ < ε := by
    calc
      C * δ < (C + 1) * δ := mul_lt_mul_of_pos_right (lt_add_one C) hδ
      _ = ε := (mul_comm _ _).trans hδmul
  obtain ⟨c, hc⟩ := hm_exists_uniform_approx_projected_polynomial u hu htan δ hδ
  let f (x : Vec 3) : Vec 3 :=
    WithLp.toLp 2 (fun j : Fin 3 => MvPolynomial.eval (fun k : Fin 3 => x k) (c j))
  let U (θ : hmSphere) : Vec 3 := hmTangentProjection θ (f θ.val)
  let F (x : Vec 3) : Vec 3 := f x - ⟪f x, x⟫_ℝ • x
  have hF (a : ℕ) : ContDiff ℝ a F := by
    have hf : ContDiffOn ℝ a f Set.univ :=
      hm_polynomial_contDiffOn_assemble
        (fun j => hm_polynomial_contDiffOn_eval a Set.univ (c j))
    have hid : ContDiffOn ℝ a (fun x : Vec 3 => x) Set.univ := contDiffOn_id
    apply contDiffOn_univ.mp
    exact hf.sub ((hf.inner ℝ hid).smul hid)
  have hUcont : Continuous U := by
    change Continuous (fun θ : hmSphere => F θ.val)
    exact (hF 0).continuous.comp continuous_subtype_val
  have hUtan (θ : hmSphere) : ⟪U θ, θ.val⟫_ℝ = 0 := by
    have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    have hunit : ‖θ.val‖ = 1 := by
      simpa only [dist_zero_right] using Metric.mem_sphere.mp hθ
    have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hunit, one_pow]
    change ⟪hmTangentProjection θ (f θ.val), θ.val⟫_ℝ = 0
    rw [hmTangentProjection, inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
  have hUsmooth (i : Fin P.count) (a : ℕ) :
      ContDiffOn ℝ a (fun p => U ((P.param i) p)) (P.param i).source := by
    let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
    have hx : ContDiffOn ℝ a x (P.param i).source := by
      letI := P.chartedSpace
      intro p hp
      have hm : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ x p :=
        (P.contMDiff_subtype_val ((P.param i) p)).comp p (P.contMDiffAt_param hp)
      exact (contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hm) a).contDiffWithinAt
    change ContDiffOn ℝ a (fun p => F (x p)) (P.param i).source
    exact (hF a).comp_contDiffOn hx
  obtain ⟨w, _, hw⟩ := P.exists_hmTangentSobolev_valueJet U hUcont hUtan hUsmooth
  refine ⟨c, w, hw, ?_⟩
  have huniform (θ : hmSphere) : ‖u θ - U θ‖ ≤ δ := by
    rw [norm_sub_rev]
    exact (hc θ).le
  exact (hbound u U v w δ hδ.le huniform hv hw).trans_lt hCδ

end

end Schauder
