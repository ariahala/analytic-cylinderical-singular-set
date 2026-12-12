import Schauder.Estimates.Superlinear.Spectral.SuperlinearRealSpectral

namespace Schauder

/-- Extend real square-summable coefficients by zero along an embedding into
the natural numbers, preserving the norm and the original coordinates. -/
theorem exists_realAngularPad {ι : Type*} (e : ι ↪ ℕ) :
    ∃ P : (lp (fun _ : ι => ℝ) 2) →ₗᵢ[ℝ] RealAngularModes,
      (∀ (x : lp (fun _ : ι => ℝ) 2) (i : ι), P x (e i) = x i) ∧
      (∀ (x : lp (fun _ : ι => ℝ) 2) (n : ℕ), n ∉ Set.range e → P x n = 0) := by
  classical
  let q : ℝ := (2 : ENNReal).toReal
  have hq : 0 < q := by
    norm_num [q]
  let pad (x : lp (fun _ : ι => ℝ) 2) : ℕ → ℝ :=
    Function.extend (e : ι → ℕ) (fun i : ι => x i) (fun _ => 0)
  have pad_on (x : lp (fun _ : ι => ℝ) 2) (i : ι) : pad x (e i) = x i := by
    exact Function.Injective.extend_apply e.injective (fun i => x i) (fun _ => 0) i
  have pad_off (x : lp (fun _ : ι => ℝ) 2) (n : ℕ) (hn : n ∉ Set.range e) :
      pad x n = 0 := by
    have hpreimage : ¬ ∃ i : ι, e i = n := hn
    exact Function.extend_apply' (f := (e : ι → ℕ)) (fun i => x i) (fun _ => 0) n hpreimage
  have hsum (x : lp (fun _ : ι => ℝ) 2) :
      Summable (fun i : ι => ‖x i‖ ^ q) := by
    exact (memℓp_gen_iff hq).mp (lp.memℓp x)
  have hpadSum (x : lp (fun _ : ι => ℝ) 2) :
      HasSum (fun n : ℕ => ‖pad x n‖ ^ q) (∑' i : ι, ‖x i‖ ^ q) := by
    have hoff (n : ℕ) (hn : n ∉ Set.range e) : ‖pad x n‖ ^ q = 0 := by
      rw [pad_off x n hn]
      simp [Real.zero_rpow hq.ne']
    have hcomp :
        (fun i : ι => ‖pad x (e i)‖ ^ q) = fun i : ι => ‖x i‖ ^ q := by
      funext i
      rw [pad_on]
    apply (e.injective.hasSum_iff hoff).mp
    change HasSum (fun i : ι => ‖pad x (e i)‖ ^ q) _
    rw [hcomp]
    exact (hsum x).hasSum
  have hmem (x : lp (fun _ : ι => ℝ) 2) : Memℓp (pad x) 2 := by
    apply (memℓp_gen_iff hq).2
    exact (hpadSum x).summable
  have hnorm (x : lp (fun _ : ι => ℝ) 2) :
      ‖(⟨pad x, hmem x⟩ : RealAngularModes)‖ = ‖x‖ := by
    rw [lp.norm_eq_tsum_rpow hq, lp.norm_eq_tsum_rpow hq]
    congr 1
    exact (hpadSum x).tsum_eq
  refine ⟨{
    toLinearMap := {
      toFun := fun x => ⟨pad x, hmem x⟩
      map_add' := fun x y => by
        apply lp.ext
        funext n
        change pad (x + y) n = pad x n + pad y n
        by_cases hn : n ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hn
          simp only [pad_on, lp.coeFn_add, Pi.add_apply]
        · simp only [pad_off _ n hn, add_zero]
      map_smul' := fun c x => by
        apply lp.ext
        funext n
        change pad (c • x) n = c • pad x n
        by_cases hn : n ∈ Set.range e
        · obtain ⟨i, rfl⟩ := hn
          simp only [pad_on, lp.coeFn_smul, Pi.smul_apply]
        · simp only [pad_off _ n hn, smul_zero]
    }
    norm_map' := hnorm
  }, ?_, ?_⟩
  · intro x i
    change pad x (e i) = x i
    exact pad_on x i
  · intro x n hn
    change pad x n = 0
    exact pad_off x n hn

end Schauder
