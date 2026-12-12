import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Hessian.HeatHessianUnitTimeSinglePoint

namespace Schauder
open Filter MeasureTheory Set
open scoped BigOperators NNReal

/-- The unit-time Hessian convolution of the flux is linear in its first direction. -/
theorem exists_linearMap_integral_heatHessian_flux {n m : ℕ}
    (α K Ba : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1) (e : Fin n → Vec n)
    (A : Fin n → Vec n → Vec m) (hA : ∀ i, HolderWith K α (A i))
    (hBa : ∀ i z, ‖A i z‖ ≤ (Ba : ℝ)) :
    ∃ L : Vec n → (Vec n →ₗ[ℝ] Vec m), ∀ x d, L x d =
      ∑ i : Fin n, ∫ t in Ioc (0 : ℝ) 1, ∫ z : Vec n,
        (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - z) d) (e i) • A i z := by
  let μ := (volume : Measure ℝ).restrict (Ioc 0 1)
  let H (t : ℝ) (w d b : Vec n) := (fderiv ℝ (fderiv ℝ (heatKernel t)) w d) b
  let F (i : Fin n) (x d : Vec n) (t : ℝ) (z : Vec n) := H t (x - z) d (e i) • A i z
  let Q (i : Fin n) (x d : Vec n) (t : ℝ) := ∫ z : Vec n, F i x d t z
  let J (i : Fin n) (x d : Vec n) := ∫ t, Q i x d t ∂μ
  have hbdd (i : Fin n) : ∃ B : ℝ, ∀ z, ‖A i z‖ ≤ B := ⟨Ba, hBa i⟩
  have hspace (i : Fin n) (x d : Vec n) {t : ℝ} (ht : 0 < t) :
      Integrable (F i x d t) := by
    have hk : Integrable (fun z : Vec n => H t (x - z) d (e i)) :=
      (integrable_heatKernel_directional_hessian ht d (e i)).comp_sub_left x
    refine (hk.norm.const_mul (Ba : ℝ)).mono'
      (hk.aestronglyMeasurable.smul ((hA i).continuous hα).aestronglyMeasurable) ?_
    exact ae_of_all _ fun z => by
      change ‖H t (x - z) d (e i) • A i z‖ ≤ (Ba : ℝ) * ‖H t (x - z) d (e i)‖
      rw [norm_smul, mul_comm (Ba : ℝ)]
      exact mul_le_mul_of_nonneg_left (hBa i z) (norm_nonneg _)
  have htime (i : Fin n) (x d : Vec n) : Integrable (Q i x d) μ :=
    (integrableOn_and_integral_norm_heatHessian_convolution_unitTime
      n m α hα hα₁ x d (e i) K (A i) (hbdd i) (hA i)).1
  have hQadd (i : Fin n) (x d d' : Vec n) {t : ℝ} (ht : 0 < t) :
      Q i x (d + d') t = Q i x d t + Q i x d' t := by
    have hFadd (z : Vec n) : F i x (d + d') t z = F i x d t z + F i x d' t z := by
      dsimp only [F, H]
      rw [map_add, ContinuousLinearMap.add_apply, add_smul]
    dsimp only [Q]
    simp_rw [hFadd]
    exact integral_add (hspace i x d ht) (hspace i x d' ht)
  have hQsmul (i : Fin n) (x d : Vec n) (r t : ℝ) :
      Q i x (r • d) t = r • Q i x d t := by
    have hFsmul (z : Vec n) : F i x (r • d) t z = r • F i x d t z := by
      dsimp only [F, H]
      rw [map_smul, ContinuousLinearMap.smul_apply, smul_eq_mul, smul_smul]
    dsimp only [Q]
    simp_rw [hFsmul]
    rw [integral_smul]
  have hJadd (i : Fin n) (x d d' : Vec n) :
      J i x (d + d') = J i x d + J i x d' := by
    change (∫ t, Q i x (d + d') t ∂μ) = _
    rw [← integral_add (htime i x d) (htime i x d')]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc (0 : ℝ) 1)
      measurableSet_Ioc] with t ht
    exact hQadd i x d d' ht.1
  have hJsmul (i : Fin n) (x d : Vec n) (r : ℝ) :
      J i x (r • d) = r • J i x d := by
    change (∫ t, Q i x (r • d) t ∂μ) = _
    simp only [hQsmul, integral_smul, J]
  let L (x : Vec n) : Vec n →ₗ[ℝ] Vec m :=
    { toFun := fun d => ∑ i, J i x d
      map_add' := fun d d' => by simp only [hJadd, Finset.sum_add_distrib]
      map_smul' := fun r d => by simp only [hJsmul, RingHom.id_apply, Finset.smul_sum] }
  exact ⟨L, fun _ _ => rfl⟩

end Schauder
