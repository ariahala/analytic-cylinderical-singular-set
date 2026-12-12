import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp

namespace Schauder

open MeasureTheory
open scoped BigOperators

/-- For a fixed spherical atlas, a uniform field error bounds the error of the represented value jets. -/
theorem LinkAtlas.exists_hmValueJet_norm_sub_le_uniform (P : LinkAtlas 2 hmSphere) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (u v : hmSphere → Vec 3) (U V : LinkJetL2 P 0) (ε : ℝ),
        0 ≤ ε →
        (∀ θ : hmSphere, ‖u θ - v θ‖ ≤ ε) →
        (∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (U t) p = hmWeightedJet P u t p) →
        (∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
          (V t) p = hmWeightedJet P v t p) →
        ‖U - V‖ ≤ C * ε := by
  classical
  let μ : Measure (Vec 2) := volume
  let w (t : LinkJetIndex P 0) (p : Vec 2) : ℝ :=
    (P.integrationCell t.2.1).indicator
      (fun q => Real.sqrt (Real.sqrt (linkChartMetric (P.param t.2.1) q).det)) p
  have hw (t : LinkJetIndex P 0) (p : Vec 2) : 0 ≤ w t p := by
    by_cases hp : p ∈ P.integrationCell t.2.1
    · simpa only [w, Set.indicator_of_mem hp] using
        (Real.sqrt_nonneg (Real.sqrt (linkChartMetric (P.param t.2.1) p).det))
    · simp only [w, Set.indicator_of_notMem hp, le_refl]
  have hjet (z : hmSphere → Vec 3) (t : LinkJetIndex P 0) (p : Vec 2) :
      hmWeightedJet P z t p = w t p • z (P.param t.2.1 p) := by
    rcases t with ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    by_cases hp : p ∈ P.integrationCell i <;>
      simp [hmWeightedJet, hmChartJet, w, hp]
  let e : Vec 3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he : ‖e‖ = 1 := by
    simp [e]
  have hmem (t : LinkJetIndex P 0) :
      MemLp (hmWeightedJet P (fun _ => e) t) 2 μ :=
    P.memLp_hmWeightedJet_zero_of_continuous (fun _ => e) continuous_const t
  let W (t : LinkJetIndex P 0) : Lp (Vec 3) 2 μ :=
    (hmem t).toLp (hmWeightedJet P (fun _ => e) t)
  have hW (t : LinkJetIndex P 0) :
      ∀ᵐ p ∂μ, (W t) p = hmWeightedJet P (fun _ => e) t p :=
    (hmem t).coeFn_toLp
  let C : ℝ := ∑ t : LinkJetIndex P 0, ‖W t‖
  have hC : 0 ≤ C := Finset.sum_nonneg (fun t _ => norm_nonneg (W t))
  refine ⟨C, hC, ?_⟩
  intro u v U V ε hε huv hU hV
  have hcomponent (t : LinkJetIndex P 0) :
      ‖(U - V) t‖ ≤ ‖W t‖ * ε := by
    change ‖U t - V t‖ ≤ ‖W t‖ * ε
    have hpoint : ∀ᵐ p ∂μ, ‖(U t - V t) p‖ ≤ ‖(ε • W t) p‖ := by
      filter_upwards [hU t, hV t, hW t, Lp.coeFn_sub (U t) (V t),
        Lp.coeFn_smul ε (W t)] with p hu hv href hsub hsmul
      change (U t - V t) p = (U t) p - (V t) p at hsub
      change (ε • W t) p = ε • (W t) p at hsmul
      rw [hsub, hsmul, hu, hv, href]
      simp only [hjet, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (hw t p), abs_of_nonneg hε, he, mul_one]
      rw [mul_comm ε (w t p)]
      exact mul_le_mul_of_nonneg_left (huv (P.param t.2.1 p)) (hw t p)
    have hnorm : ‖U t - V t‖ ≤ ‖ε • W t‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      apply ENNReal.toReal_mono (Lp.memLp (ε • W t)).eLpNorm_ne_top
      apply eLpNorm_mono_ae
      · exact (Lp.memLp (U.ofLp t - V.ofLp t)).aestronglyMeasurable
      · filter_upwards [hpoint] with p hp
        exact_mod_cast hp
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε, mul_comm ε ‖W t‖]
      using hnorm
  have hterm (t : LinkJetIndex P 0) : ‖W t‖ ≤ C :=
    Finset.single_le_sum (fun i _ => norm_nonneg (W i)) (Finset.mem_univ t)
  have hnormSq : ‖U - V‖ ^ 2 = ∑ t : LinkJetIndex P 0, ‖(U - V) t‖ ^ 2 := by
    first
    | exact PiLp.norm_sq_eq_of_L2 (U - V)
    | rw [PiLp.norm_eq_of_L2]
      exact Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hsq : ‖U - V‖ ^ 2 ≤ (C * ε) ^ 2 := by
    calc
      ‖U - V‖ ^ 2 = ∑ t : LinkJetIndex P 0, ‖(U - V) t‖ ^ 2 := hnormSq
      _ ≤ ∑ t : LinkJetIndex P 0, (‖W t‖ * ε) * (C * ε) := by
        apply Finset.sum_le_sum
        intro t _
        rw [pow_two]
        exact mul_le_mul (hcomponent t)
          ((hcomponent t).trans (mul_le_mul_of_nonneg_right (hterm t) hε))
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) hε)
      _ = (C * ε) ^ 2 := by simp only [← Finset.sum_mul, C, pow_two]
  by_contra! hlt
  have hCε := mul_nonneg hC hε
  have hprod := mul_pos (sub_pos.mpr hlt)
    (add_pos_of_pos_of_nonneg (hCε.trans_lt hlt) hCε)
  nlinarith only [hsq, hprod]

end Schauder
