import Schauder.Geometry.Sphere.Spectral.HmAmbientGradientModeSmoothCore

namespace Schauder

open scoped ContDiff InnerProductSpace Manifold Topology

private theorem hm_low_contDiffOn_coord {a : ℕ} {s : Set (Vec 2)}
    {f : Vec 2 → Vec 3} (hf : ContDiffOn ℝ a f s) (j : Fin 3) :
    ContDiffOn ℝ a (fun p => f p j) s := by
  let L : Vec 3 →ₗ[ℝ] ℝ :=
    { toFun := fun x => x j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn hf

private theorem hm_low_contDiffOn_assemble {a : ℕ} {s : Set (Vec 2)}
    {f : Vec 2 → Fin 3 → ℝ} (hf : ∀ j, ContDiffOn ℝ a (fun p => f p j) s) :
    ContDiffOn ℝ a (fun p => WithLp.toLp 2 (f p)) s := by
  let L : (Fin 3 → ℝ) →ₗ[ℝ] Vec 3 :=
    { toFun := WithLp.toLp 2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact L.toContinuousLinearMap.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hf)

private theorem hm_low_contDiffOn_chart (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (a : ℕ) :
    ContDiffOn ℝ a (fun p => ((P.param i) p).val) (P.param i).source := by
  letI := P.chartedSpace
  intro p hp
  have hm : ContMDiffAt (𝓘(ℝ, Vec 2)) (𝓘(ℝ, Vec 3)) ∞
      (fun q => ((P.param i) q).val) p :=
    (P.contMDiff_subtype_val ((P.param i) p)).comp p (P.contMDiffAt_param hp)
  exact (contDiffAt_infty.mp (contMDiffAt_iff_contDiffAt.mp hm) a).contDiffWithinAt

private theorem hm_low_rotation_inner_radial (c : Vec 3) (θ : hmSphere) :
    ⟪hmRotationMode c θ, θ.val⟫_ℝ = 0 := by
  let w := hmRotationMode c θ
  have h₀ : w 0 = c 1 * θ.val 2 - c 2 * θ.val 1 := rfl
  have h₁ : w 1 = c 2 * θ.val 0 - c 0 * θ.val 2 := rfl
  have h₂ : w 2 = c 0 * θ.val 1 - c 1 * θ.val 0 := rfl
  change ⟪w, θ.val⟫_ℝ = 0
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h₀, h₁, h₂, Real.inner_apply]
  ring

private theorem hm_low_rotation_contDiffOn (P : LinkAtlas 2 hmSphere)
    (c : Vec 3) (i : Fin P.count) (a : ℕ) :
    ContDiffOn ℝ a (fun p => hmRotationMode c ((P.param i) p)) (P.param i).source := by
  let s := (P.param i).source
  let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
  have hx : ContDiffOn ℝ a x s := hm_low_contDiffOn_chart P i a
  change ContDiffOn ℝ a (fun p => WithLp.toLp 2
    (![c 1 * x p 2 - c 2 * x p 1,
       c 2 * x p 0 - c 0 * x p 2,
       c 0 * x p 1 - c 1 * x p 0] : Fin 3 → ℝ)) s
  apply hm_low_contDiffOn_assemble
  intro j
  have hcCoord (k : Fin 3) : ContDiffOn ℝ a (fun _ : Vec 2 => c k) s :=
    contDiffOn_const
  have hxCoord (k : Fin 3) := hm_low_contDiffOn_coord hx k
  fin_cases j
  · exact ((hcCoord 1).mul (hxCoord 2)).sub ((hcCoord 2).mul (hxCoord 1))
  · exact ((hcCoord 2).mul (hxCoord 0)).sub ((hcCoord 0).mul (hxCoord 2))
  · exact ((hcCoord 0).mul (hxCoord 1)).sub ((hcCoord 1).mul (hxCoord 0))

/-- The represented translation and rotation jets belong to the order-zero tangent completion. -/
theorem hmLowJets_subset_hmTangentSobolevSubspace (P : LinkAtlas 2 hmSphere) :
    hmLowJets P ⊆ (hmTangentSobolevSubspace P 0 : Set (LinkJetL2 P 0)) := by
  intro v hv
  unfold hmLowJets at hv
  obtain ⟨u, hu, hjet⟩ := hv
  have hfield :
      (∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0) ∧
      (∀ (i : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun p => u ((P.param i) p)) (P.param i).source) := by
    rcases hu with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · constructor
      · intro θ
        have hθ : θ.val ∈ Metric.sphere (0 : Vec 3) 1 := θ.property
        have hn : ‖θ.val‖ = 1 := by
          simpa only [Metric.mem_sphere, dist_zero_right] using hθ
        have hself : ⟪θ.val, θ.val⟫_ℝ = 1 := by
          rw [real_inner_self_eq_norm_sq, hn, one_pow]
        change ⟪c - ⟪c, θ.val⟫_ℝ • θ.val, θ.val⟫_ℝ = 0
        rw [inner_sub_left, real_inner_smul_left, hself, mul_one, sub_self]
      · intro i a
        let s := (P.param i).source
        let x (p : Vec 2) : Vec 3 := ((P.param i) p).val
        have hx : ContDiffOn ℝ a x s := hm_low_contDiffOn_chart P i a
        have hc : ContDiffOn ℝ a (fun _ : Vec 2 => c) s := contDiffOn_const
        change ContDiffOn ℝ a (fun p => c - ⟪c, x p⟫_ℝ • x p) s
        exact hc.sub ((hc.inner ℝ hx).smul hx)
    · exact ⟨hm_low_rotation_inner_radial c, hm_low_rotation_contDiffOn P c⟩
  unfold hmTangentSobolevSubspace
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ?_)
  exact ⟨u, hfield.1, hfield.2, hjet⟩

end Schauder
