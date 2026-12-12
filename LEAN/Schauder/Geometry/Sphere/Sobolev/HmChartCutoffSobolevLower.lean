import Schauder.Geometry.Sphere.Jets.HmCompactAllOrderJetComparison
import Schauder.Geometry.Sphere.Sobolev.HmIntrinsicSobolevNorm
import Schauder.Geometry.Link.Charts.LinkCompactChartDensity
import Schauder.Analysis.Sobolev.SchwartzSobolevJetNorm
import Schauder.Analysis.Calculus.EuclideanEndomorphismComplexification

/-! Lower control of covariant jet energy by an ambient chart Sobolev norm. -/

namespace Schauder

open MeasureTheory Set Filter
open scoped SchwartzMap ContDiff ENNReal Topology

noncomputable section

/-- A Schwartz representative which agrees locally with a smooth tangent
section on a chart subset controls the weighted covariant jet energy there. -/
theorem LinkAtlas.exists_hm_weighted_frame_energy_le_schwartz_chart_norm
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) {K : Set (Vec 2)} (hK : IsCompact K)
    (hKsource : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothHmTangentSection A) (z : 𝓢(Vec 2, ComplexVec 3))
      {S : Set (Vec 2)} (_hS : MeasurableSet S) (_hSK : S ⊆ K),
      (∀ p ∈ S, (⇑z : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p]
        fun q => euclideanOfReal (u.val ((A.param i) q))) →
      (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3,
        ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det *
          ‖hmTangentFrameJet (A.param i) u.val j.val a p‖ ^ 2) ∂(volume : Measure (Vec 2))) ≤
        ENNReal.ofReal (C * ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 z‖ ^ 2) := by
  obtain ⟨c, hc, hcomp⟩ := A.exists_hmChartJet_squareNorm_comparison_on_compact i m hK hKsource
  obtain ⟨_, M, _, hM, hbound⟩ := A.exists_chartDensity_bounds_on_compact i hK hKsource
  obtain ⟨_, B, _, hB, hnorm⟩ := exists_schwartz_sobolev_coordinateJetNormSq_comparison
    (n := 2) (F := ComplexVec 3) m
  refine ⟨M * c * B, mul_nonneg (mul_nonneg hM.le hc) hB, ?_⟩
  intro u z S hS hSK hz
  let ρ (p : Vec 2) := Real.sqrt (linkChartMetric (A.param i) p).det
  let D (j : Fin (m + 1)) (a : Fin j.val → Fin 3) (p : Vec 2) :=
    hmTangentFrameJet (A.param i) u.val j.val a p
  let g (j : Fin (m + 1)) (a : Fin j.val → Fin 3) (p : Vec 2) :=
    ENNReal.ofReal (ρ p * ‖D j a p‖ ^ 2)
  let U (p : Vec 2) := u.val ((A.param i) p)
  let O (p : Vec 2) := ∑ j : Fin (m + 1), ∑ I : Fin j.val → Fin 2,
    ‖iteratedFDeriv ℝ j.val (⇑z) p (fun a => EuclideanSpace.single (I a) (1 : ℝ))‖ ^ 2
  let ν := (volume : Measure (Vec 2)).restrict S
  have hSsource : S ⊆ (A.param i).source := hSK.trans hKsource
  have hg (j : Fin (m + 1)) (a : Fin j.val → Fin 3) : AEMeasurable (g j a) ν := by
    obtain ⟨F, hF, hFa⟩ :=
      A.exists_continuous_hmTangentFrameJet u.val u.property.1 u.property.2 j.val a
    have hD : ContinuousOn (D j a) (A.param i).source := by
      apply (hF.comp_continuousOn (A.param i).continuousOn).congr
      intro p hp
      exact (hFa i p hp).symm
    have hρ : ContinuousOn ρ (A.param i).source := A.continuousOn_chartDensity i
    exact ((ENNReal.continuous_ofReal.comp_continuousOn (hρ.mul (hD.norm.pow 2))).mono hSsource).aemeasurable hS
  have hsum : (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3, ∫⁻ p, g j a p ∂ν) =
      ∫⁻ p, ∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3, g j a p ∂ν := by
    have hG (j : Fin (m + 1)) : AEMeasurable (fun p => ∑ a, g j a p) ν := by
      have he : (fun p => ∑ a, g j a p) = ∑ a, g j a := by
        funext p
        rw [Finset.sum_apply]
      rw [he]
      exact Finset.aemeasurable_sum Finset.univ (fun a _ => hg j a)
    rw [lintegral_finsetSum' (f := fun j p => ∑ a, g j a p) Finset.univ (fun j _ => hG j)]
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := g j) Finset.univ (fun a _ => hg j a)).symm
  have hOrd (p : Vec 2) (hp : p ∈ S) :
      hmChartOrdinaryDerivativeSquareSum A i m u p = O p := by
    unfold hmChartOrdinaryDerivativeSquareSum O
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun I _ => ?_
    let e : Fin j.val → Vec 2 := fun a => EuclideanSpace.single (I a) 1
    have hsmooth : ContDiffAt ℝ (j.val : ℕ) U p :=
      (u.property.2 i j.val).contDiffAt ((A.param i).open_source.mem_nhds (hSsource hp))
    let L := euclideanOfRealCLM 3
    have heq : (⇑z : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p] L ∘ U := hz p hp
    have hD := (heq.iteratedFDeriv ℝ j.val).eq_of_nhds
    change ‖iteratedFDeriv ℝ j.val U p e‖ ^ 2 = ‖iteratedFDeriv ℝ j.val (⇑z) p e‖ ^ 2
    rw [hD, L.iteratedFDeriv_comp_left hsmooth le_rfl]
    change ‖iteratedFDeriv ℝ j.val U p e‖ ^ 2 =
      ‖euclideanOfReal (iteratedFDeriv ℝ j.val U p e)‖ ^ 2
    rw [norm_euclideanOfReal]
  have hpoint (p : Vec 2) (hp : p ∈ S) :
      (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3, g j a p) ≤
        ENNReal.ofReal (M * c) * ENNReal.ofReal (O p) := by
    have hframe : hmChartFrameDerivativeSquareSum A i m u p ≤ c * O p := by
      rw [← hOrd p hp]
      exact (hcomp u p (hSK hp)).2
    have hframe0 : 0 ≤ hmChartFrameDerivativeSquareSum A i m u p :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsumEq :
        (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3, g j a p) =
          ENNReal.ofReal (ρ p * hmChartFrameDerivativeSquareSum A i m u p) := by
      unfold g hmChartFrameDerivativeSquareSum
      rw [ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _)),
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _), Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => ENNReal.ofReal_mul (Real.sqrt_nonneg _)
    rw [hsumEq, ← ENNReal.ofReal_mul (mul_nonneg hM.le hc)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ M * (c * O p) := mul_le_mul ((hbound p (hSK hp)).2) hframe hframe0 hM.le
      _ = _ := (mul_assoc _ _ _).symm
  change (∑ j : Fin (m + 1), ∑ a : Fin j.val → Fin 3, ∫⁻ p, g j a p ∂ν) ≤ _
  rw [hsum]
  calc
    _ ≤ ∫⁻ p, ENNReal.ofReal (M * c) * ENNReal.ofReal (O p) ∂ν :=
      lintegral_mono_ae ((ae_restrict_mem hS).mono hpoint)
    _ = ENNReal.ofReal (M * c) * ∫⁻ p, ENNReal.ofReal (O p) ∂ν :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (M * c) * ∫⁻ p, ENNReal.ofReal (O p) :=
      mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    _ = ENNReal.ofReal (M * c) * ENNReal.ofReal (schwartzCoordinateJetNormSq m z) := by
      rw [ofReal_schwartzCoordinateJetNormSq_eq_lintegral]
    _ ≤ ENNReal.ofReal (M * c * B * ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 z‖ ^ 2) := by
      rw [mul_assoc (M * c), ENNReal.ofReal_mul (mul_nonneg hM.le hc)]
      exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hnorm z).2) _

end

end Schauder
