import Schauder.Analysis.Sobolev.SchwartzSobolevJetNorm
import Schauder.Geometry.Sphere.Jets.HmCompactAllOrderJetComparison
import Schauder.Analysis.Calculus.EuclideanEndomorphismComplexification
import Schauder.Geometry.Sphere.Sobolev.HmCompactTangentJetL2
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-! Smooth chart cutoffs and their upper Sobolev estimates on the sphere. -/

namespace Schauder

open Set MeasureTheory Filter
open scoped ContDiff NNReal ENNReal SchwartzMap LineDeriv Topology

noncomputable section

/-- A compactly supported smooth cutoff within a link chart turns the
complexified ambient section into a Schwartz function. -/
theorem LinkAtlas.exists_schwartz_tangentSection_chart_cutoff (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (u : SmoothHmTangentSection A) (χ : 𝓢(Vec 2, ℂ))
    (hχ : HasCompactSupport χ) (hχsource : tsupport χ ⊆ (A.param i).source) :
    ∃ v : 𝓢(Vec 2, ComplexVec 3), ∀ y,
      v y = χ y • euclideanOfReal (u.val (A.param i y)) := by
  let f (y : Vec 2) := euclideanOfReal (u.val (A.param i y))
  let g (y : Vec 2) := χ y • f y
  have hf : ContDiffOn ℝ ∞ f (A.param i).source := by
    have h : ContDiffOn ℝ ∞ (fun y : Vec 2 => u.val (A.param i y)) (A.param i).source :=
      contDiffOn_infty.mpr (u.property.2 i)
    exact (euclideanOfRealCLM 3).contDiff.comp_contDiffOn h
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (A.param i).source
    · exact (χ.smooth ⊤).contDiffAt.smul (hf.contDiffAt ((A.param i).open_source.mem_nhds hy))
    · have hys : y ∉ tsupport χ := fun h => hy (hχsource h)
      have hz : (⇑χ : Vec 2 → ℂ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
      have hzero : ContDiffAt ℝ ∞ (fun _ : Vec 2 => (0 : ComplexVec 3)) y := contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      change χ z • f z = 0
      rw [show χ z = 0 from hz, zero_smul]
  have hcompact : HasCompactSupport g :=
    hχ.of_isClosed_subset isClosed_closure (tsupport_smul_subset_left _ _)
  exact ⟨hcompact.toSchwartzMap hg, fun _ => rfl⟩

private theorem exists_norm_iteratedFDeriv_chart_cutoff_le (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ) (χ : 𝓢(Vec 2, ℂ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : SmoothHmTangentSection A) (p : Vec 2),
      p ∈ (A.param i).source → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun q => χ q • euclideanOfReal (u.val (A.param i q))) p‖ ≤
        D * ∑ k ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ k (fun q => u.val (A.param i q)) p‖ := by
  let B (j a : ℕ) : ℝ := (j.choose a : ℝ) * SchwartzMap.seminorm ℝ 0 a χ
  have hB (j a : ℕ) : 0 ≤ B j a :=
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  let D : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (j + 1), B j a
  refine ⟨D, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB _ _, ?_⟩
  intro u p hp j hj
  let f (q : Vec 2) : Vec 3 := u.val (A.param i q)
  let ι := euclideanOfRealLinearIsometry 3
  have hf : ContDiffOn ℝ ∞ f (A.param i).source := contDiffOn_infty.mpr (u.property.2 i)
  have hfc : ContDiffOn ℝ ∞ (ι ∘ f) (A.param i).source :=
    ι.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  have hnorm (a : ℕ) :
      ‖iteratedFDeriv ℝ a (ι ∘ f) p‖ = ‖iteratedFDeriv ℝ a f p‖ :=
    ι.norm_iteratedFDeriv_comp_left
      ((u.property.2 i a).contDiffAt ((A.param i).open_source.mem_nhds hp)) le_rfl
  have hLeibniz := TauCeti.norm_iteratedFDeriv_smul_le_of_isOpen (𝕜 := ℝ)
    (A.param i).open_source (χ.smooth ⊤).contDiffOn hfc hp
    (k := j) (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))
  simp_rw [hnorm] at hLeibniz
  let N : ℝ := ∑ k ∈ Finset.range (m + 1), ‖iteratedFDeriv ℝ k f p‖
  have hN : 0 ≤ N := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hNle (k : ℕ) (hk : k ≤ m) : ‖iteratedFDeriv ℝ k f p‖ ≤ N :=
    Finset.single_le_sum (fun a _ => norm_nonneg (iteratedFDeriv ℝ a f p))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  change ‖iteratedFDeriv ℝ j (fun q => χ q • (ι ∘ f) q) p‖ ≤ D * N
  calc
    _ ≤ ∑ a ∈ Finset.range (j + 1), B j a * N := by
      refine hLeibniz.trans (Finset.sum_le_sum fun a _ => ?_)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (χ.norm_iteratedFDeriv_le_seminorm ℝ a p) (Nat.cast_nonneg _))
        (hNle (j - a) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) (hB _ _)
    _ = (∑ a ∈ Finset.range (j + 1), B j a) * N := by rw [Finset.sum_mul]
    _ ≤ D * N := by
      refine mul_le_mul_of_nonneg_right ?_ hN
      exact Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun a _ => hB j a)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))

private theorem exists_eLpNorm_chart_covariant_sum_le (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec 2)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ≥0, ∀ (u : SmoothHmTangentSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u.val t p) →
      eLpNorm (fun p => ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin 2,
        ‖hmChartJet (A.param i) u.val k p I‖) 2
        ((volume : Measure (Vec 2)).restrict K) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  let μ := (volume : Measure (Vec 2)).restrict K
  choose C hC using fun (k : Fin (m + 1)) (I : Fin k.val → Fin 2) =>
    A.exists_eLpNorm_hmChartJet_le_on_compact (Nat.le_of_lt_succ k.isLt) i K hK hKi I
  refine ⟨∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin 2, C k I, ?_⟩
  intro u v hv
  let Q (k : ℕ) (I : Fin k → Fin 2) (p : Vec 2) := hmChartJet (A.param i) u.val k p I
  let F (k : Fin (m + 1)) (I : Fin k.val → Fin 2) (p : Vec 2) := ‖Q k I p‖
  have hnorm (k : Fin (m + 1)) (I : Fin k.val → Fin 2) :
      eLpNorm (F k I) 2 μ = eLpNorm (Q k I) 2 μ := by
    apply eLpNorm_norm
    exact ((A.contDiffOn_hmChartJet u.val u.property.2 i k 0 I).continuousOn.mono hKi).aestronglyMeasurable
      hK.measurableSet
  have hsum (p : Vec 2) :
      (∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin 2, ‖Q k I p‖) =
        (∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin 2, F k I) p := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ I : Fin k → Fin 2, ‖Q k I p‖)]
    simp only [Finset.sum_apply, F]
  change eLpNorm (fun p => ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin 2, ‖Q k I p‖) 2 μ ≤ _
  rw [funext hsum]
  calc
    _ ≤ ∑ k : Fin (m + 1), eLpNorm (∑ I : Fin k.val → Fin 2, F k I) 2 μ :=
      eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin 2, eLpNorm (F k I) 2 μ :=
      Finset.sum_le_sum fun _ _ => eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin 2,
        (C k I : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun I _ => ?_
      rw [hnorm]
      exact hC k I u.val u.property.1 u.property.2 v hv
    _ = _ := by
      push_cast
      simp only [Finset.sum_mul]

/-- All ordinary derivatives of a localized section have an `L²` bound
in terms of its global weighted covariant jet. The constant is uniform
over the sections and their Schwartz realizations. -/
theorem LinkAtlas.exists_eLpNorm_iteratedFDeriv_tangentSection_chart_cutoff_le
    (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec 2)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec 2, ℂ)) (hχ : tsupport χ ⊆ K) :
    ∃ C : ℝ≥0, ∀ (u : SmoothHmTangentSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u.val t p) →
      ∀ z : 𝓢(Vec 2, ComplexVec 3),
        (∀ p, z p = χ p • euclideanOfReal (u.val (A.param i p))) →
        ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j (⇑z : Vec 2 → ComplexVec 3)) 2
          (volume : Measure (Vec 2)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_iteratedFDeriv_chart_cutoff_le A i m χ
  obtain ⟨C, hC0, hC⟩ :=
    A.exists_hmChartOrdinaryDerivativeSum_le_on_compact i m hK hKi
  obtain ⟨B, hB⟩ := exists_eLpNorm_chart_covariant_sum_le A i m hK hKi
  have hDC : 0 ≤ D * C := mul_nonneg hD0 hC0
  let E : ℝ≥0 := ⟨D * C, hDC⟩
  refine ⟨E * B, fun u v hv z hz j hj => ?_⟩
  let μ : Measure (Vec 2) := volume
  let F := iteratedFDeriv ℝ j (⇑z : Vec 2 → ComplexVec 3)
  let G (p : Vec 2) : ℝ :=
    ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin 2,
      ‖hmChartJet (A.param i) u.val k p I‖
  have hzeq : (⇑z : Vec 2 → ComplexVec 3) =
      fun p => χ p • euclideanOfReal (u.val (A.param i p)) := funext hz
  have hsupport : tsupport (⇑z : Vec 2 → ComplexVec 3) ⊆ K := by
    rw [hzeq]
    exact (tsupport_smul_subset_left (⇑χ : Vec 2 → ℂ) _).trans hχ
  have hFind : K.indicator F = F :=
    Set.indicator_eq_self.mpr ((support_iteratedFDeriv_subset (𝕜 := ℝ) j).trans hsupport)
  have hlim : eLpNorm F 2 μ = eLpNorm F 2 (μ.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet, hFind]
  let _ : SecondCountableTopologyEither (Vec 2)
      (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec 2) (ComplexVec 3)) :=
    secondCountableTopologyEither_of_left _ _
  have hmeas : AEStronglyMeasurable F (μ.restrict K) :=
    ((z.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).aestronglyMeasurable
  have hpt : ∀ᵐ p ∂(μ.restrict K), ‖F p‖ ≤ ((D * C) • G) p := by
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
    change ‖iteratedFDeriv ℝ j (⇑z : Vec 2 → ComplexVec 3) p‖ ≤ (D * C) * G p
    rw [hzeq]
    calc
      _ ≤ D * hmChartOrdinaryDerivativeSum A i m u p := hD u p (hKi hp) j hj
      _ ≤ D * (C * G p) := mul_le_mul_of_nonneg_left (hC u p hp) hD0
      _ = _ := (mul_assoc _ _ _).symm
  change eLpNorm F 2 μ ≤ _
  rw [hlim]
  calc
    _ ≤ eLpNorm ((D * C) • G) 2 (μ.restrict K) := eLpNorm_mono_ae_real hmeas hpt
    _ = (E : ℝ≥0∞) * eLpNorm G 2 (μ.restrict K) := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hDC]
      change ENNReal.ofReal (E : ℝ) * eLpNorm G 2 (μ.restrict K) = _
      rw [ENNReal.ofReal_coe_nnreal]
    _ ≤ (E : ℝ≥0∞) * ((B : ℝ≥0∞) * ENNReal.ofReal ‖v‖) := by
      gcongr
      exact hB u v hv
    _ = _ := by push_cast; rw [mul_assoc]

set_option maxHeartbeats 600000 in
/-- The coordinate Sobolev norm of a localized tangent section is bounded
by its global weighted covariant jet norm. -/
theorem LinkAtlas.exists_norm_sobolev_tangentSection_chart_cutoff_le
    (A : LinkAtlas 2 hmSphere)
     (i : Fin A.count) (m : ℕ)
    {K : Set (Vec 2)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec 2, ℂ)) (hχ : tsupport χ ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothHmTangentSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec 2)),
        (v t) p = hmWeightedJet A u.val t p) →
      ∀ z : 𝓢(Vec 2, ComplexVec 3),
        (∀ p, z p = χ p • euclideanOfReal (u.val (A.param i p))) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 z‖ ≤ C * ‖v‖ := by
  obtain ⟨D, hD⟩ :=
    A.exists_eLpNorm_iteratedFDeriv_tangentSection_chart_cutoff_le i m hK hKi χ hχ
  obtain ⟨B, _, hB0, _, hB⟩ :=
    exists_schwartz_sobolev_coordinateJetNormSq_comparison (n := 2) (F := ComplexVec 3) m
  let S : ℝ := ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin 2, (D : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C := Real.sqrt (B * S)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun u v hv z hz => ?_⟩
  let derivatives (j : ℕ) (I : Fin j → Fin 2) : 𝓢(Vec 2, ComplexVec 3) :=
    ∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} z
  have hn (j : ℕ) (hj : j ≤ m) (I : Fin j → Fin 2) :
      ‖(derivatives j I).toLp 2‖ ≤ (D : ℝ) * ‖v‖ := by
    have hnorm : eLpNorm (derivatives j I) 2 (volume : Measure (Vec 2)) ≤
        eLpNorm (iteratedFDeriv ℝ j (⇑z : Vec 2 → ComplexVec 3)) 2 volume := by
      apply eLpNorm_mono (derivatives j I).continuous.aestronglyMeasurable
      intro p
      change ‖(∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} z) p‖ ≤ _
      rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ j (⇑z : Vec 2 → ComplexVec 3) p).le_opNorm
          (fun a => (EuclideanSpace.single (I a) (1 : ℝ) : Vec 2))
    rw [SchwartzMap.norm_toLp]
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg D.coe_nonneg (norm_nonneg _))
    rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hnorm.trans (hD u v hv z hz j hj)
  have henergy : schwartzCoordinateJetNormSq m z ≤ S * ‖v‖ ^ 2 := by
    rw [schwartzCoordinateJetNormSq_eq]
    calc
      _ ≤ ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin 2, ((D : ℝ) * ‖v‖) ^ 2 :=
        Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun I _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hn j.val (Nat.le_of_lt_succ j.isLt) I) 2
      _ = _ := by simp only [mul_pow, S, Finset.sum_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  calc
    _ ≤ B * schwartzCoordinateJetNormSq m z := (hB z).1
    _ ≤ B * (S * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left henergy hB0
    _ = _ := by rw [mul_pow, Real.sq_sqrt (mul_nonneg hB0 hS)]; ring

end

end Schauder
