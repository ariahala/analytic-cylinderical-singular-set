import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Schauder.Geometry.Sphere.Sobolev.HmTangentJetCellSupport

namespace Schauder

open Filter MeasureTheory
open scoped InnerProductSpace Topology

/-- The order-zero components of a completed tangent jet are tangent
almost everywhere in each chart. -/
theorem ae_inner_hmJetComponent_zero_radial_eq_zero
    (P : LinkAtlas 2 hmSphere) {s : ℕ} {v : LinkJetL2 P s}
    (hv : v ∈ hmTangentSobolevSubspace P s) (i : Fin P.count) :
    ∀ᵐ p ∂(volume : Measure (Vec 2)),
      ⟪(hmJetComponent P v 0 (Nat.zero_le s) i Fin.elim0) p,
        ((P.param i) p).val⟫_ℝ = 0 := by
  classical
  let μ : Measure (Vec 2) := volume
  let t : LinkJetIndex P s := ⟨⟨0, Nat.zero_lt_succ s⟩, (i, Fin.elim0)⟩
  let T : Submodule ℝ (LinkJetL2 P s) :=
    { carrier := {w | ∀ᵐ p ∂μ, ⟪(w t) p, ((P.param i) p).val⟫_ℝ = 0}
      zero_mem' := by
        change ∀ᵐ p ∂μ, ⟪(0 : Lp (Vec 3) 2 μ) p, ((P.param i) p).val⟫_ℝ = 0
        filter_upwards [Lp.coeFn_zero (E := Vec 3) (p := 2) (μ := μ)] with p hp
        rw [hp]
        simp
      add_mem' := by
        intro x y hx hy
        change ∀ᵐ p ∂μ, ⟪((x t) + (y t)) p, ((P.param i) p).val⟫_ℝ = 0
        filter_upwards [Lp.coeFn_add (x t) (y t), hx, hy] with p hp hx' hy'
        change ((x t) + (y t)) p = (x t) p + (y t) p at hp
        rw [hp, inner_add_left, hx', hy', add_zero]
      smul_mem' := by
        intro c x hx
        change ∀ᵐ p ∂μ, ⟪(c • (x t)) p, ((P.param i) p).val⟫_ℝ = 0
        filter_upwards [Lp.coeFn_smul c (x t), hx] with p hp hx'
        change (c • (x t)) p = c • (x t) p at hp
        rw [hp, real_inner_smul_left, hx', mul_zero] }
  let S : Submodule ℝ (LinkJetL2 P s) :=
    Submodule.span ℝ {w | ∃ u : hmSphere → Vec 3,
      (∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0) ∧
      (∀ (j : Fin P.count) (a : ℕ),
        ContDiffOn ℝ a (fun p => u ((P.param j) p)) (P.param j).source) ∧
      ∀ k : LinkJetIndex P s, ∀ᵐ p ∂μ, (w k) p = hmWeightedJet P u k p}
  have hST : S ≤ T := by
    apply Submodule.span_le.mpr
    intro w hw
    obtain ⟨u, htan, _, hjet⟩ := hw
    change ∀ᵐ p ∂μ, ⟪(w t) p, ((P.param i) p).val⟫_ℝ = 0
    filter_upwards [hjet t] with p hp
    rw [hp]
    by_cases hcell : p ∈ P.integrationCell i
    · letI : Unique (Fin 0 → Fin 2) :=
        ⟨⟨Fin.elim0⟩, fun J => funext fun a => Fin.elim0 a⟩
      have hvalue : hmWeightedJet P u t p =
          Real.sqrt (Real.sqrt (linkChartMetric (P.param i) p).det) •
            u ((P.param i) p) := by
        simp [hmWeightedJet, t, hcell, hmChartJet, Fintype.sum_unique]
      rw [hvalue, real_inner_smul_left, htan, mul_zero]
    · have hzero : hmWeightedJet P u t p = 0 := by
        simp [hmWeightedJet, t, hcell]
      rw [hzero]
      simp
  change v ∈ closure (S : Set (LinkJetL2 P s)) at hv
  obtain ⟨w, hw, hwlim⟩ := mem_closure_iff_seq_limit.mp hv
  let L : LinkJetL2 P s →L[ℝ] Lp (Vec 3) 2 μ :=
    PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : LinkJetIndex P s => Lp (Vec 3) 2 μ) t
  have hLp : Tendsto (fun n => w n t) atTop (𝓝 (v t)) :=
    (L.continuous.tendsto v).comp hwlim
  have hmeasure : TendstoInMeasure μ (fun n p => (w n t) p) atTop (fun p => (v t) p) := by
    first
    | apply tendstoInMeasure_of_tendsto_Lp <;> first | exact hLp | norm_num
    | apply Lp.tendstoInMeasure_of_tendsto <;> first | exact hLp | norm_num
  obtain ⟨ns, _, hns⟩ := hmeasure.exists_seq_tendsto_ae
  have hall : ∀ᵐ p ∂μ, ∀ n : ℕ, ⟪(w n t) p, ((P.param i) p).val⟫_ℝ = 0 :=
    ae_all_iff.mpr fun n => hST (hw n)
  change ∀ᵐ p ∂μ, ⟪(v t) p, ((P.param i) p).val⟫_ℝ = 0
  filter_upwards [hns, hall] with p hp hzero
  have hpair : Tendsto (fun n => ⟪(w (ns n) t) p, ((P.param i) p).val⟫_ℝ)
      atTop (𝓝 ⟪(v t) p, ((P.param i) p).val⟫_ℝ) :=
    ((continuous_id.inner continuous_const).tendsto ((v t) p)).comp hp
  have hpair_zero : Tendsto (fun n => ⟪(w (ns n) t) p, ((P.param i) p).val⟫_ℝ)
      atTop (𝓝 0) := by
    simpa only [hzero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  exact tendsto_nhds_unique hpair hpair_zero

end Schauder
