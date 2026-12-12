import Schauder.Geometry.Sphere.Jacobi.HmAngularChartEllipticEstimate
import Schauder.Geometry.Sphere.Sobolev.HmChartCutoffSobolevUpper

/-! The localized tangent angular operator loses at most two Sobolev orders. -/

namespace Schauder

open TauCeti Set Filter TopologicalSpace
open scoped ContDiff SchwartzMap Topology LineDeriv BesselPotentialSpace

open private JacobiChartTerm jacobiChartOrder jacobiChartDirections jacobiChartCoefficient
  contDiffOn_jacobiChartCoefficient jacobiChartOrder_le_two
  from Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol
open private hmShiftedAngular_schwartz_sum_eq
  from Schauder.Geometry.Sphere.Jacobi.HmAngularChartEllipticEstimate

/-- A compactly supported cutoff of the shifted image is bounded in
Euclidean `H^m` by the localized input in `H^(m+2)`. -/
theorem LinkAtlas.exists_norm_hmShiftedAngular_chart_cutoff_le (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (shift : ℝ) (m : ℕ)
    (φ : 𝓢(Vec 2, ℂ)) (hφ : HasCompactSupport φ) (hφsource : tsupport φ ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothHmTangentSection A) (z : 𝓢(Vec 2, ComplexVec 3)),
      (∀ y ∈ tsupport φ, (⇑z : Vec 2 → ComplexVec 3) =ᶠ[𝓝 y]
        fun q => euclideanOfReal (u.val (A.param i q))) →
      ∃ w : 𝓢(Vec 2, ComplexVec 3),
        (∀ y ∈ (A.param i).source, w y = φ y • euclideanOfReal
          (shift • u.val (A.param i y) - (∑ I : Fin 2 → Fin 2,
            (linkChartMetric (A.param i) y)⁻¹ (I 0) (I 1) • hmChartJet (A.param i) u.val 2 y I))) ∧
        ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 w‖ ≤
          C * ‖SchwartzMap.toBesselPotentialSpaceCLM ((m + 2 : ℕ) : ℝ) 2 z‖ := by
  let b (j : Option (Fin 2)) (y : Vec 2) := euclideanEndomorphismComplexification 3
    (hmShiftedAngularChartLowerCoefficient A i shift j y)
  have hb (j : Option (Fin 2)) : ContDiffOn ℝ ∞ (b j) (A.param i).source :=
    (A.contDiffOn_hmShiftedAngularChartLowerCoefficient i shift j).euclideanEndomorphismComplexification
  let B (j : JacobiChartTerm 2) (y : Vec 2) := φ y • jacobiChartCoefficient A i b j y
  have hB (j : JacobiChartTerm 2) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (B j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (A.param i).source
    · exact (φ.smooth ⊤).contDiffAt.smul ((contDiffOn_jacobiChartCoefficient A i b hb j).contDiffAt
        ((A.param i).open_source.mem_nhds hy))
    · have hys : y ∉ tsupport φ := fun h => hy (hφsource h)
      have hz : (⇑φ : Vec 2 → ℂ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
      have hzero : ContDiffAt ℝ ∞ (fun _ : Vec 2 => (0 : ComplexVec 3 →L[ℂ] ComplexVec 3)) y :=
        contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hz] with q hq
      change φ q • jacobiChartCoefficient A i b j q = 0
      rw [show φ q = 0 from hq, zero_smul]
  have hcompact (j : JacobiChartTerm 2) (_ : j ∈ Finset.univ) : HasCompactSupport (B j) :=
    hφ.of_isClosed_subset isClosed_closure (tsupport_smul_subset_left _ _)
  have horder (j : JacobiChartTerm 2) (_ : j ∈ Finset.univ) : jacobiChartOrder j ≤ 2 :=
    jacobiChartOrder_le_two j
  let a := (ClassicalSymbol.ofDifferentialSymbol 2 Finset.univ jacobiChartDirections B hB horder).toSymbol
  have ha : a.HasCompactSpatialSupport :=
    ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol
      2 Finset.univ jacobiChartDirections B hB horder hcompact
  let s : ℝ := ((m + 2 : ℕ) : ℝ)
  let op := a.quantizeSobolev ha s
  refine ⟨‖op‖, norm_nonneg _, fun u z hEq => ?_⟩
  let w := (ha.hasCompactSupport_quantizeSchwartzValue z).toSchwartzMap (a.contDiff_quantizeSchwartzValue z)
  refine ⟨w, ?_, ?_⟩
  · intro y hy
    change quantizeSchwartzValue a.coefficient z y = _
    have hw : quantizeSchwartzValue a.coefficient z y = φ y • ∑ j : JacobiChartTerm 2,
        jacobiChartCoefficient A i b j y (∂^{jacobiChartDirections j} z y) := by
      rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol, Finset.smul_sum]
      simp only [B, smul_apply]
    rw [hw]
    by_cases hmem : y ∈ tsupport φ
    · rw [hmShiftedAngular_schwartz_sum_eq A i shift u.val u.property.1 u.property.2 z ⟨y, hy⟩ (hEq y hmem)]
    · rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul, zero_smul]
  · have hbound := op.le_opNorm (SchwartzMap.toBesselPotentialSpaceCLM s 2 z)
    change ‖a.quantizeSobolev ha s (SchwartzMap.toBesselPotentialSpaceCLM s 2 z)‖ ≤ _ at hbound
    rw [ha.quantizeSobolev_toBesselPotentialSpaceCLM] at hbound
    change ‖SchwartzMap.toBesselPotentialSpaceCLM (s - 2) 2 w‖ ≤ _ at hbound
    have hs : s - 2 = (m : ℝ) := by simp [s, Nat.cast_add]
    rw [hs] at hbound
    exact hbound

end Schauder
