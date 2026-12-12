import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxAxialTest
import Schauder.Estimates.DegreeOne.Flux.DegreeOneFluxOneAxialHolder

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff NNReal Topology

noncomputable section

variable {n d : ℕ}

private theorem axial_integrable_product {g : Vec n × Vec n → Vec d}
    {S T : Set (Vec n)} (hS : IsCompact S) (hT : IsCompact T) (hc : Continuous g)
    (hs : Function.support g ⊆ S ×ˢ T) :
    Integrable g ((volume : Measure (Vec n)).prod volume) := by
  apply hc.integrable_of_hasCompactSupport
  exact (hS.prod hT).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hs (hS.isClosed.prod hT.isClosed))

private theorem axial_direction_test {F : Vec n → Vec d} (hF : Continuous F)
    (r : ℝ) (hr : 0 < r) (ζ : Vec n) {φ : Vec n → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hcompact : HasCompactSupport φ) :
    (∫ y : Vec n, fderiv ℝ φ y ζ • degreeOneFluxOneAxialAverage F r ζ y) =
      r⁻¹ • ∫ y : Vec n, (φ (y + r • ζ) - φ y) • F y := by
  let I := Ioc (0 : ℝ) 1
  let D (y : Vec n) := fderiv ℝ φ y ζ
  let A (p : ℝ × Vec n) := D p.2 • F (p.2 - (r * p.1) • ζ)
  let B (p : ℝ × Vec n) := D (p.2 + (r * p.1) • ζ) • F p.2
  have hD : Continuous D := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hD0 {y : Vec n} (hy : y ∉ tsupport φ) : D y = 0 := by
    simp [D, fderiv_of_notMem_tsupport ℝ hy]
  have hA : Continuous A := hD.comp continuous_snd |>.smul (hF.comp (by fun_prop))
  have hB : Continuous B := (hD.comp (by fun_prop)).smul (hF.comp continuous_snd)
  let S := Icc (0 : ℝ) 1 ×ˢ tsupport φ
  let J := I ×ˢ (univ : Set (Vec n))
  have hS : IsCompact S := isCompact_Icc.prod hcompact
  have hJ : MeasurableSet J := measurableSet_Ioc.prod MeasurableSet.univ
  let G := fun p : ℝ × Vec n => (p.1, p.2 - (r * p.1) • ζ)
  have hG : Continuous G := by fun_prop
  have hAi : IntegrableOn A J ((volume : Measure ℝ).prod volume) := by
    apply IntegrableOn.of_inter_support hJ
    refine (hA.continuousOn.integrableOn_compact hS).mono_set ?_
    rintro p ⟨hp, hne⟩
    refine ⟨Ioc_subset_Icc_self hp.1, ?_⟩
    by_contra h
    exact (Function.mem_support.mp hne) (by simp [A, hD0 h])
  have hBi : IntegrableOn B J ((volume : Measure ℝ).prod volume) := by
    apply IntegrableOn.of_inter_support hJ
    refine (hB.continuousOn.integrableOn_compact (hS.image hG)).mono_set ?_
    rintro p ⟨hp, hne⟩
    have hshift : p.2 + (r * p.1) • ζ ∈ tsupport φ := by
      by_contra h
      exact (Function.mem_support.mp hne) (by simp [B, hD0 h])
    refine ⟨(p.1, p.2 + (r * p.1) • ζ), ⟨Ioc_subset_Icc_self hp.1, hshift⟩, ?_⟩
    simp [G]
  have hmeasure : ((volume : Measure ℝ).prod (volume : Measure (Vec n))).restrict J =
      ((volume : Measure ℝ).restrict I).prod volume := by
    change (_ : Measure (ℝ × Vec n)).restrict (I ×ˢ univ) = _
    exact (Measure.restrict_prod_eq_prod_univ (μ := volume) (ν := volume) I).symm
  rw [IntegrableOn, hmeasure] at hAi hBi
  exact degree_one_flux_axial_direction_test_identity r hr ζ F φ hφ hAi hBi

private theorem axial_direction_test_translate {F : Vec n → Vec d} (hF : Continuous F)
    {φ : Vec n → ℝ} (hφ : Continuous φ) (hcompact : HasCompactSupport φ) (v : Vec n) :
    (∫ y : Vec n, (φ (y + v) - φ y) • F y) =
      ∫ y : Vec n, φ y • (F (y - v) - F y) := by
  have ht : Integrable (fun y => φ (y + v) • F y) :=
    ((hφ.comp (continuous_id.add continuous_const)).smul hF).integrable_of_hasCompactSupport
      (hcompact.comp_homeomorph (Homeomorph.addRight v)).smul_right
  have h0 : Integrable (fun y => φ y • F y) :=
    (hφ.smul hF).integrable_of_hasCompactSupport hcompact.smul_right
  have hs : Integrable (fun y => φ y • F (y - v)) :=
    (hφ.smul (hF.comp (continuous_id.sub continuous_const))).integrable_of_hasCompactSupport
      hcompact.smul_right
  simp only [sub_smul, smul_sub, integral_sub ht h0, integral_sub hs h0]
  congr 1
  calc
    (∫ y, φ (y + v) • F y) = ∫ y, φ y • F (y - v) := by
      simpa only [add_sub_cancel_right] using
        integral_add_right_eq_self (fun y : Vec n => φ y • F (y - v)) v

private theorem axial_integral_columns {F : Vec n → Vec d} (hF : Continuous F)
    (r : ℝ) {φ : Vec n → ℝ} (y : Vec n) :
    (∑ j : Fin n, fderiv ℝ φ y (EuclideanSpace.single j 1) •
      degreeOneFluxOneAxialColumn F r j y) =
    ∫ ζ : Vec n, (standardTraceBump n).normed volume ζ •
      (fderiv ℝ φ y ζ • degreeOneFluxOneAxialAverage F r ζ y) := by
  let η := standardTraceBump n
  let a := degreeOneFluxOneAxialAverage F r
  let D (ζ : Vec n) := fderiv ℝ φ y ζ
  have hlin (ζ : Vec n) :
      (∑ j : Fin n, D (EuclideanSpace.single j 1) * ζ j) = D ζ := by
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    calc
      (∑ j : Fin n, D (EuclideanSpace.single j 1) * ζ j) =
          (∑ j : Fin n, D (ζ j • e j)) := by
        apply Finset.sum_congr rfl
        intro j _
        simp [D, e, EuclideanSpace.basisFun_apply, mul_comm]
      _ = D (∑ j : Fin n, ζ j • e j) := by simp only [D, map_sum]
      _ = D ζ := by
        simpa only [e, EuclideanSpace.basisFun_repr] using congrArg D (e.sum_repr ζ)
  let G (j : Fin n) (ζ : Vec n) := (η.normed volume ζ * ζ j) • a ζ y
  let G' (j : Fin n) (ζ : Vec n) := D (EuclideanSpace.single j 1) • G j ζ
  have hGi (j : Fin n) : Integrable (G j) :=
    integrable_degreeOneFluxOneAxialColumn_integrand hF r j y
  have hGi' (j : Fin n) : Integrable (G' j) :=
    (hGi j).fun_smul (D (EuclideanSpace.single j 1))
  change (∑ j : Fin n, D (EuclideanSpace.single j 1) • (∫ ζ, G j ζ)) = _
  calc
    _ = ∑ j : Fin n, ∫ ζ : Vec n, G' j ζ := by
      apply Finset.sum_congr rfl
      intro j _
      exact (integral_smul (D (EuclideanSpace.single j 1)) (G j)).symm
    _ = ∫ ζ : Vec n, ∑ j : Fin n, G' j ζ :=
      (integral_finsetSum Finset.univ (fun j _ => hGi' j)).symm
    _ = _ := by
      apply integral_congr_ae
      refine Eventually.of_forall fun ζ => ?_
      calc
        _ = ∑ j : Fin n, η.normed volume ζ •
            ((D (EuclideanSpace.single j 1) * ζ j) • a ζ y) := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [G', G, smul_smul]
          congr 1
          ring
        _ = _ := by rw [← Finset.smul_sum, ← Finset.sum_smul, hlin]

/-- The tangential divergence of the flux columns equals the forcing minus
its mollification, divided by the radius. -/
theorem degree_one_flux_one_axial_slice_weak {F : Vec n → Vec d} (hF : Continuous F)
    (r : ℝ) (hr : 0 < r) {φ : Vec n → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hcompact : HasCompactSupport φ) :
    (∫ y : Vec n, ∑ j : Fin n, fderiv ℝ φ y (EuclideanSpace.single j 1) •
        degreeOneFluxOneAxialColumn F r j y) =
      r⁻¹ • ∫ y : Vec n, φ y • (traceMollify (standardTraceBump n) F (r, y) - F y) := by
  let η := standardTraceBump n
  let a := degreeOneFluxOneAxialAverage F r
  let D (y ζ : Vec n) := fderiv ℝ φ y ζ
  let J (p : Vec n × Vec n) := η.normed volume p.1 • (D p.2 p.1 • a p.1 p.2)
  let H (p : Vec n × Vec n) := η.normed volume p.1 •
    (φ p.2 • (F (p.2 - r • p.1) - F p.2))
  have hη : Continuous (η.normed (volume : Measure (Vec n))) := η.continuous_normed
  have hηcs : HasCompactSupport (η.normed (volume : Measure (Vec n))) := η.hasCompactSupport_normed
  have hD : Continuous (fun p : Vec n × Vec n => D p.2 p.1) :=
    ((hφ.continuous_fderiv (by simp)).comp continuous_snd).clm_apply continuous_fst
  have hA : Continuous (fun p : Vec n × Vec n => a p.1 p.2) :=
    continuous_degreeOneFluxOneAxialAverage hF r
  have hJ : Integrable J ((volume : Measure (Vec n)).prod volume) := by
    refine axial_integrable_product hηcs hcompact ((hη.comp continuous_fst).smul (hD.smul hA))
      fun p hp => ?_
    by_contra h
    rw [mem_prod, not_and_or] at h
    apply (Function.mem_support.mp hp)
    rcases h with hz | hy
    · simp [J, image_eq_zero_of_notMem_tsupport hz]
    · simp [J, D, fderiv_of_notMem_tsupport ℝ hy]
  have hshift : Continuous (fun p : Vec n × Vec n => F (p.2 - r • p.1)) := hF.comp (by fun_prop)
  have hH : Integrable H ((volume : Measure (Vec n)).prod volume) := by
    refine axial_integrable_product hηcs hcompact
      ((hη.comp continuous_fst).smul ((hφ.continuous.comp continuous_snd).smul
        (hshift.sub (hF.comp continuous_snd)))) fun p hp => ?_
    by_contra h
    rw [mem_prod, not_and_or] at h
    apply (Function.mem_support.mp hp)
    rcases h with hz | hy
    · simp [H, image_eq_zero_of_notMem_tsupport hz]
    · simp [H, image_eq_zero_of_notMem_tsupport hy]
  have hJH (ζ : Vec n) : (∫ y : Vec n, J (ζ, y)) = r⁻¹ • ∫ y : Vec n, H (ζ, y) := by
    simp only [J, H]
    rw [integral_smul, integral_smul, axial_direction_test hF r hr ζ hφ hcompact,
      axial_direction_test_translate hF hφ.continuous hcompact]
    simp only [smul_smul]
    rw [mul_comm (η.normed volume ζ) r⁻¹]
  have hmoll (y : Vec n) :
      (∫ ζ : Vec n, H (ζ, y)) = φ y • (traceMollify η F (r, y) - F y) := by
    let g (ζ : Vec n) := η.normed volume ζ • F (y - r • ζ)
    let c (ζ : Vec n) := η.normed volume ζ • F y
    have hg : Integrable g :=
      (hη.smul (hF.comp (continuous_const.sub (continuous_id.const_smul r)))).integrable_of_hasCompactSupport
        hηcs.smul_right
    have hc : Integrable c := η.integrable_normed.smul_const _
    calc
      _ = ∫ ζ : Vec n, φ y • (g ζ - c ζ) := by
        apply integral_congr_ae
        exact Eventually.of_forall fun ζ => by
          simp only [H, g, c, ← smul_sub, smul_smul, mul_comm]
      _ = φ y • ((∫ ζ, g ζ) - ∫ ζ, c ζ) := by rw [integral_smul, integral_sub hg hc]
      _ = _ := by rw [show (∫ ζ, c ζ) = F y from η.integral_normed_smul volume (F y)]; rfl
  calc
    _ = ∫ y : Vec n, ∫ ζ : Vec n, J (ζ, y) :=
      integral_congr_ae (Eventually.of_forall (axial_integral_columns hF r))
    _ = ∫ p, J p ∂((volume : Measure (Vec n)).prod volume) := (integral_prod_symm J hJ).symm
    _ = ∫ ζ : Vec n, ∫ y : Vec n, J (ζ, y) := integral_prod J hJ
    _ = ∫ ζ : Vec n, r⁻¹ • ∫ y : Vec n, H (ζ, y) :=
      integral_congr_ae (Eventually.of_forall hJH)
    _ = r⁻¹ • ∫ p, H p ∂((volume : Measure (Vec n)).prod volume) := by
      rw [integral_smul, integral_prod H hH]
    _ = r⁻¹ • ∫ y : Vec n, φ y • (traceMollify η F (r, y) - F y) := by
      rw [integral_prod_symm H hH]
      exact congrArg (fun v : Vec d => r⁻¹ • v) (integral_congr_ae (Eventually.of_forall hmoll))

end

end Schauder
