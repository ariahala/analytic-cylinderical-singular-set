import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge
import Schauder.HarmonicMapFixedEstimate
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FinCases

namespace Schauder

open scoped ContDiff InnerProductSpace Manifold Topology

noncomputable section

private theorem hm_contDiffOn_coord {a : ℕ} {s : Set (Vec 2)}
    {f : Vec 2 → Vec 3} (hf : ContDiffOn ℝ a f s) (j : Fin 3) :
    ContDiffOn ℝ a (fun p => f p j) s := by
  let L : Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hf

private theorem hm_contDiffOn_assemble {a : ℕ} {s : Set (Vec 2)}
    {f : Vec 2 → Fin 3 → ℝ} (hf : ∀ j, ContDiffOn ℝ a (fun p => f p j) s) :
    ContDiffOn ℝ a (fun p => WithLp.toLp 2 (f p)) s := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

private theorem hm_rotation_inner_radial (c : Vec 3) (θ : hmSphere) :
    ⟪hmRotationMode c θ, θ.val⟫_ℝ = 0 := by
  let w := hmRotationMode c θ
  have h₀ : w 0 = c 1 * θ.val 2 - c 2 * θ.val 1 := rfl
  have h₁ : w 1 = c 2 * θ.val 0 - c 0 * θ.val 2 := rfl
  have h₂ : w 2 = c 0 * θ.val 1 - c 1 * θ.val 0 := rfl
  change ⟪w, θ.val⟫_ℝ = 0
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h₀, h₁, h₂, Real.inner_apply]
  ring

theorem hm_ambient_gradient_modes_tangent_and_chart_smooth
    (P : LinkAtlas 2 hmSphere) (F : Vec 3 → ℝ)
    (hF : ∀ a : ℕ, ContDiff ℝ a F) :
    let u : hmSphere → Vec 3 := fun θ => hmTangentProjection θ
      (WithLp.toLp 2 (fun a : Fin 3 => fderiv ℝ F θ.val (EuclideanSpace.single a 1)))
    let v : hmSphere → Vec 3 := fun θ => hmRotationMode (u θ) θ
    (∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0 ∧ ⟪v θ, θ.val⟫_ℝ = 0) ∧
    (∀ (i : Fin P.count) (a : ℕ),
      ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source ∧
      ContDiffOn ℝ a (fun p => v ((P.param i) p)) (P.param i).source) := by
  let grad (x : Vec 3) : Vec 3 :=
    WithLp.toLp 2 (fun j : Fin 3 => fderiv ℝ F x (EuclideanSpace.single j 1))
  change
    (∀ θ : hmSphere,
      ⟪hmTangentProjection θ (grad θ.val), θ.val⟫_ℝ = 0 ∧
      ⟪hmRotationMode (hmTangentProjection θ (grad θ.val)) θ, θ.val⟫_ℝ = 0) ∧ _
  constructor
  · intro θ
    have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
    have hn : ‖θ.val‖ = 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using hθ
    have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, hn, one_pow]
    refine ⟨?_, hm_rotation_inner_radial _ θ⟩
    rw [hmTangentProjection, inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
  · intro i a
    let s := (P.param i).source
    let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
    have hx : ContDiffOn ℝ a x s := by
      letI := P.chartedSpace
      intro p hp
      have hm : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞ x p :=
        (P.contMDiff_subtype_val ((P.param i) p)).comp p (P.contMDiffAt_param hp)
      exact (contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hm) a).contDiffWithinAt
    have hD : ContDiff ℝ a (fderiv ℝ F) :=
      (hF (a + 1)).fderiv_right (by exact_mod_cast (le_refl (a + 1)))
    have hDx : ContDiffOn ℝ a (fun p => fderiv ℝ F (x p)) s :=
      hD.comp_contDiffOn hx
    have hg : ContDiffOn ℝ a (fun p => grad (x p)) s := by
      apply hm_contDiffOn_assemble
      intro j
      exact hDx.clm_apply contDiffOn_const
    let U (p : Vec 2) : Vec 3 := hmTangentProjection ((P.param i) p) (grad (x p))
    have hU : ContDiffOn ℝ a U s := by
      change ContDiffOn ℝ a (fun p => grad (x p) - ⟪grad (x p), x p⟫_ℝ • x p) s
      exact hg.sub ((hg.inner ℝ hx).smul hx)
    change ContDiffOn ℝ a U s ∧
      ContDiffOn ℝ a (fun p => hmRotationMode (U p) ((P.param i) p)) s
    refine ⟨hU, ?_⟩
    change ContDiffOn ℝ a (fun p => WithLp.toLp 2
      (![U p 1 * x p 2 - U p 2 * x p 1,
         U p 2 * x p 0 - U p 0 * x p 2,
         U p 0 * x p 1 - U p 1 * x p 0] : Fin 3 → ℝ)) s
    apply hm_contDiffOn_assemble
    intro j
    have huCoord (k : Fin 3) := hm_contDiffOn_coord hU k
    have hxCoord (k : Fin 3) := hm_contDiffOn_coord hx k
    fin_cases j
    · exact ((huCoord 1).mul (hxCoord 2)).sub ((huCoord 2).mul (hxCoord 1))
    · exact ((huCoord 2).mul (hxCoord 0)).sub ((huCoord 0).mul (hxCoord 2))
    · exact ((huCoord 0).mul (hxCoord 1)).sub ((huCoord 1).mul (hxCoord 0))

end

end Schauder
