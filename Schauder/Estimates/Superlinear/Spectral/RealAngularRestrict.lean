import Schauder.Estimates.Superlinear.Spectral.RealAngularPad

namespace Schauder

/-- Restrict real square-summable angular coefficients along an embedding into
the natural numbers, with operator norm at most one. -/
theorem exists_realAngularRestrict {ι : Type*} (e : ι ↪ ℕ) :
    ∃ R : RealAngularModes →L[ℝ] lp (fun _ : ι => ℝ) 2,
      (∀ (z : RealAngularModes) (i : ι), R z i = z (e i)) ∧ ‖R‖ ≤ 1 := by
  classical
  let q : ℝ := (2 : ENNReal).toReal
  have hq : 0 < q := by
    norm_num [q]
  have hrestricted (z : RealAngularModes) :
      Memℓp (fun i : ι => z (e i)) 2 := by
    apply (memℓp_gen_iff hq).2
    have hf : Summable (fun n : ℕ => ‖z n‖ ^ q) :=
      (lp.memℓp z).summable hq
    have hcomp := hf.comp_injective e.injective
    change Summable (fun i : ι => ‖z (e i)‖ ^ q) at hcomp
    exact hcomp
  let L : RealAngularModes →ₗ[ℝ] lp (fun _ : ι => ℝ) 2 := {
    toFun := fun z => ⟨fun i => z (e i), hrestricted z⟩
    map_add' := fun z w => by
      apply lp.ext
      funext i
      change (z + w) (e i) = z (e i) + w (e i)
      simp only [lp.coeFn_add, Pi.add_apply]
    map_smul' := fun c z => by
      apply lp.ext
      funext i
      change (c • z) (e i) = c • z (e i)
      simp only [lp.coeFn_smul, Pi.smul_apply]
  }
  have hnorm (z : RealAngularModes) : ‖L z‖ ≤ ‖z‖ := by
    have hf : Summable (fun n : ℕ => ‖z n‖ ^ q) :=
      (lp.memℓp z).summable hq
    have htsum := tsum_comp_le_tsum_of_inj hf
      (fun n => Real.rpow_nonneg (norm_nonneg (z n)) _) e.injective
    apply lp.norm_le_of_tsum_le hq (norm_nonneg z)
    rw [lp.norm_rpow_eq_tsum hq z]
    change (∑' i : ι, ‖z (e i)‖ ^ q) ≤ ∑' n : ℕ, ‖z n‖ ^ q
    exact htsum
  let R : RealAngularModes →L[ℝ] lp (fun _ : ι => ℝ) 2 :=
    L.mkContinuous 1 (fun z => by
      simpa only [one_mul] using hnorm z)
  have hR : ‖R‖ ≤ 1 := by
    exact L.mkContinuous_norm_le (by norm_num) fun z => by
      simpa only [one_mul] using hnorm z
  refine ⟨R, ?_, hR⟩
  intro z i
  rfl

end Schauder
