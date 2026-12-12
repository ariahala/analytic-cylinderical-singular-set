import Schauder.PDE.Heat.Hessian.HeatHessianSinglePointBound
import Schauder.PDE.Heat.Hessian.HeatHessianTimeStripIntegral
import Schauder.PDE.Heat.Divergence.HeatDivergenceShortTimeIncrement
import Schauder.PDE.Heat.Kernel.HeatScaleIntegral

namespace Schauder

open Filter MeasureTheory
open scoped NNReal

private theorem aeStronglyMeasurable_heatHessian_strip_cover
    {q : ℕ} {H : ℝ → Vec q} {U : Set ℝ} {S : ℕ → Set ℝ}
    (hU : MeasurableSet U) (hS : ∀ j, MeasurableSet (S j))
    (hsub : ∀ j, S j ⊆ U) (hcover : ∀ t ∈ U, ∃ j, t ∈ S j)
    (hlocal : ∀ j, AEStronglyMeasurable H (volume.restrict (S j))) :
    AEStronglyMeasurable H (volume.restrict U) := by
  classical
  let G (j : ℕ) : ℝ → Vec q := (hlocal j).mk H
  let P (j : ℕ) : Set ℝ := S j ∩ ⋂ k : Fin j, (S (k : ℕ))ᶜ
  have hP (j : ℕ) : MeasurableSet (P j) :=
    (hS j).inter (MeasurableSet.iInter fun k : Fin j => (hS (k : ℕ)).compl)
  have hPcover (t : ℝ) (ht : t ∈ U) : ∃ j, t ∈ P j := by
    let j := Nat.find (hcover t ht)
    refine ⟨j, Nat.find_spec (hcover t ht), Set.mem_iInter.2 ?_⟩
    intro k hk
    exact (not_le_of_gt k.isLt) (Nat.find_min' (hcover t ht) hk)
  let g (t : ℝ) : Vec q :=
    if ht : t ∈ U then G (Nat.find (hcover t ht)) t else 0
  have hg_eq (j : ℕ) (t : ℝ) (ht : t ∈ P j) : g t = G j t := by
    have hu : t ∈ U := hsub j ht.1
    have hj : Nat.find (hcover t hu) = j := by
      apply le_antisymm (Nat.find_min' (hcover t hu) ht.1)
      apply le_of_not_gt
      intro hlt
      exact (Set.mem_iInter.1 ht.2 ⟨_, hlt⟩) (Nat.find_spec (hcover t hu))
    simp only [g, dif_pos hu, hj]
  have hg : Measurable g := by
    intro s hs
    have heq : g ⁻¹' s = (Uᶜ ∩ (fun _ : ℝ => (0 : Vec q)) ⁻¹' s) ∪
        ⋃ j, P j ∩ G j ⁻¹' s := by
      ext t
      simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_iUnion,
        Set.mem_preimage, Set.mem_compl_iff]
      constructor
      · intro ht
        by_cases hu : t ∈ U
        · obtain ⟨j, hj⟩ := hPcover t hu
          exact Or.inr ⟨j, hj, (hg_eq j t hj) ▸ ht⟩
        · exact Or.inl ⟨hu, by simpa only [g, dif_neg hu] using ht⟩
      · rintro (⟨hu, ht⟩ | ⟨j, hj, ht⟩)
        · simpa only [g, dif_neg hu] using ht
        · rwa [hg_eq j t hj]
    rw [heq]
    exact (hU.compl.inter (measurable_const hs)).union
      (MeasurableSet.iUnion fun j => (hP j).inter ((hlocal j).stronglyMeasurable_mk.measurable hs))
  have hall : ∀ᵐ t ∂(volume : Measure ℝ), ∀ j, t ∈ S j → H t = G j t := by
    apply ae_all_iff.2
    intro j
    exact (ae_restrict_iff' (hS j)).1 (hlocal j).ae_eq_mk
  refine hg.stronglyMeasurable.aestronglyMeasurable.congr ?_
  have hallU : ∀ᵐ t ∂volume.restrict U, ∀ j, t ∈ S j → H t = G j t :=
    ae_mono MeasureTheory.Measure.restrict_le_self hall
  filter_upwards [ae_restrict_mem hU, hallU] with t ht heq
  obtain ⟨j, hj⟩ := hPcover t ht
  exact (hg_eq j t hj).trans (heq j hj.1).symm

/-- Each directional heat Hessian convolution is integrable up to unit time,
with the single-point Hölder moment as its time-independent coefficient. -/
theorem integrableOn_and_integral_norm_heatHessian_convolution_unitTime
    (d q : ℕ) (α : ℝ≥0) (hα : 0 < α) (hα₁ : α < 1)
    (x a b : Vec d) (L : ℝ≥0) (A : Vec d → Vec q)
    (hA_bdd : ∃ B : ℝ, ∀ y, ‖A y‖ ≤ B) (hA : HolderWith L α A) :
    let V : Type := Vec q
    let H : ℝ → V := fun t =>
      ∫ y : Vec d, (fderiv ℝ (fderiv ℝ (heatKernel t)) (x - y) a) b • A y
    let M : ℝ := (L : ℝ) * (∫ w : Vec d,
      ‖(fderiv ℝ (fderiv ℝ (heatKernel 1)) w a) b‖ * ‖w‖ ^ (α : ℝ))
    IntegrableOn H (Set.Ioc 0 1) ∧
      (∫ t in Set.Ioc 0 1, ‖(H t : V)‖) ≤ M * (2 / (α : ℝ)) := by
  intro V H M
  let U : Set ℝ := Set.Ioc 0 1
  let S (j : ℕ) : Set ℝ := Set.Ioc (1 / ((j : ℝ) + 2)) 1
  let μ : Measure ℝ := volume.restrict U
  let p : ℝ → ℝ := fun t => t ^ ((α : ℝ) / 2 - 1)
  have hsub (j : ℕ) : S j ⊆ U := by
    intro t ht
    have hj : 0 < 1 / ((j : ℝ) + 2) := by positivity
    exact ⟨hj.trans ht.1, ht.2⟩
  have hcover (t : ℝ) (ht : t ∈ U) : ∃ j, t ∈ S j := by
    obtain ⟨j, hj⟩ := exists_nat_gt (1 / t)
    have hjpos : 0 < (j : ℝ) + 2 := by positivity
    have hj' : 1 / t < (j : ℝ) + 2 := hj.trans (by linarith)
    have hmul : 1 < ((j : ℝ) + 2) * t := (div_lt_iff₀ ht.1).mp hj'
    exact ⟨j, (div_lt_iff₀ hjpos).mpr (by simpa only [mul_comm] using hmul), ht.2⟩
  have hHm : AEStronglyMeasurable H μ := by
    apply aeStronglyMeasurable_heatHessian_strip_cover
      (S := S) measurableSet_Ioc (fun _ => measurableSet_Ioc) hsub hcover
    intro j
    have hstrip : IntegrableOn H (Set.Ioc (0 : ℝ) 1) :=
      (integrableOn_heatHessian_convolution_timeStrip d q α hα hα₁
        1 zero_lt_one x a b L A hA_bdd hA).1
    exact (hstrip.mono_set (hsub j)).aestronglyMeasurable

  have hαR : 0 < (α : ℝ) := by exact_mod_cast hα
  have hp_value : (∫ t, p t ∂μ) = 2 / (α : ℝ) := by
    change (∫ t in Set.Ioc (0 : ℝ) 1, t ^ ((α : ℝ) / 2 - 1)) = _
    rw [← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
    simpa only [one_pow, Real.one_rpow, mul_one] using
      heat_short_scale_integral hαR (show 0 < (1 : ℝ) from zero_lt_one)
  have hp : Integrable p μ := by
    by_contra hn
    have hz := hp_value
    rw [integral_undef hn] at hz
    exact (ne_of_gt (div_pos (by norm_num) hαR)) hz.symm
  have hmajor : Integrable (fun t => M * p t) μ := hp.const_mul M
  have hle : ∀ᵐ t ∂μ, ‖(H t : V)‖ ≤ M * p t := by
    filter_upwards [ae_restrict_mem (μ := volume) (s := U) measurableSet_Ioc] with t ht
    exact norm_heatHessian_convolution_le_singlePointMoment
      d q α hα hα₁ t ht.1 x a b L A hA_bdd hA
  have hHi : Integrable H μ := hmajor.mono' hHm hle
  refine ⟨hHi, ?_⟩
  change (∫ t, ‖(H t : V)‖ ∂μ) ≤ M * (2 / (α : ℝ))
  calc
    _ ≤ ∫ t, M * p t ∂μ := integral_mono_ae hHi.norm hmajor hle
    _ = _ := by rw [integral_const_mul, hp_value]

end Schauder
