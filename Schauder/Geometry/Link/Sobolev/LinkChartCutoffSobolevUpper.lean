import Schauder.Analysis.Sobolev.SchwartzSobolevJetNorm
import Schauder.Geometry.Link.Jets.LinkCompactAllOrderJetComparison
import Schauder.Analysis.Calculus.EuclideanEndomorphismComplexification
import Schauder.Geometry.Link.Sobolev.LinkFullCompactChartCoordinateJetL2
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Sobolev.BesselPotential.Schwartz

/-! Upper estimates for smooth chart cutoffs in terms of the global covariant jets. -/

namespace Schauder

open Set MeasureTheory
open scoped ContDiff NNReal ENNReal SchwartzMap LineDeriv

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem exists_norm_iteratedFDeriv_chart_cutoff_le (A : LinkAtlas l Γ)
    (i : Fin A.count) (m : ℕ) (χ : 𝓢(Vec l, ℂ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (u : SmoothNormalSection A) (p : Vec l),
      p ∈ (A.param i).source → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (fun q => χ q • euclideanOfReal (u.val (A.param i q)).val) p‖ ≤
        D * ∑ k ∈ Finset.range (m + 1),
          ‖iteratedFDeriv ℝ k (fun q => (u.val (A.param i q)).val) p‖ := by
  let B (j a : ℕ) : ℝ := (j.choose a : ℝ) * SchwartzMap.seminorm ℝ 0 a χ
  have hB (j a : ℕ) : 0 ≤ B j a :=
    mul_nonneg (Nat.cast_nonneg _) (apply_nonneg _ _)
  let D : ℝ := ∑ j ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (j + 1), B j a
  refine ⟨D, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hB _ _, ?_⟩
  intro u p hp j hj
  let f (q : Vec l) : Vec d := (u.val (A.param i q)).val
  let ι := euclideanOfRealLinearIsometry d
  have hf : ContDiffOn ℝ ∞ f (A.param i).source := contDiffOn_infty.mpr (u.property i)
  have hfc : ContDiffOn ℝ ∞ (ι ∘ f) (A.param i).source :=
    ι.toContinuousLinearMap.contDiff.comp_contDiffOn hf
  have hnorm (a : ℕ) :
      ‖iteratedFDeriv ℝ a (ι ∘ f) p‖ = ‖iteratedFDeriv ℝ a f p‖ :=
    ι.norm_iteratedFDeriv_comp_left
      ((u.property i a).contDiffAt ((A.param i).open_source.mem_nhds hp)) le_rfl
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

private theorem exists_eLpNorm_chart_covariant_sum_le (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (m : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v t) p = weightedJetComponent A u t p) →
      eLpNorm (fun p => ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin l,
        ‖linkChartJet (A.param i) u.val k p I‖) 2
        ((volume : Measure (Vec l)).restrict K) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  let μ := (volume : Measure (Vec l)).restrict K
  choose C hC using fun (k : Fin (m + 1)) (I : Fin k.val → Fin l) =>
    A.exists_eLpNorm_linkChartJet_le_on_compact hsphere (Nat.le_of_lt_succ k.isLt) i K hK hKi I
  refine ⟨∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin l, C k I, ?_⟩
  intro u v hv
  let Q (k : ℕ) (I : Fin k → Fin l) (p : Vec l) := linkChartJet (A.param i) u.val k p I
  let F (k : Fin (m + 1)) (I : Fin k.val → Fin l) (p : Vec l) := ‖Q k I p‖
  have hnorm (k : Fin (m + 1)) (I : Fin k.val → Fin l) :
      eLpNorm (F k I) 2 μ = eLpNorm (Q k I) 2 μ := by
    apply eLpNorm_norm
    exact ((A.contDiffOn_linkChartJet hsphere u i k I 0).continuousOn.mono hKi).aestronglyMeasurable
      hK.measurableSet
  have hsum (p : Vec l) :
      (∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin l, ‖Q k I p‖) =
        (∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin l, F k I) p := by
    rw [← Fin.sum_univ_eq_sum_range (fun k : ℕ => ∑ I : Fin k → Fin l, ‖Q k I p‖)]
    simp only [Finset.sum_apply, F]
  change eLpNorm (fun p => ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin l, ‖Q k I p‖) 2 μ ≤ _
  rw [funext hsum]
  calc
    _ ≤ ∑ k : Fin (m + 1), eLpNorm (∑ I : Fin k.val → Fin l, F k I) 2 μ :=
      eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin l, eLpNorm (F k I) 2 μ :=
      Finset.sum_le_sum fun _ _ => eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ k : Fin (m + 1), ∑ I : Fin k.val → Fin l,
        (C k I : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
      refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun I _ => ?_
      rw [hnorm]
      exact hC k I u v hv
    _ = _ := by
      push_cast
      simp only [Finset.sum_mul]

/-- All ordinary derivatives of a localized section have an `L²` bound
in terms of its global weighted covariant jet. The constant is uniform
over the sections and their Schwartz realizations. -/
theorem LinkAtlas.exists_eLpNorm_iteratedFDeriv_normalSection_chart_cutoff_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v t) p = weightedJetComponent A u t p) →
      ∀ z : 𝓢(Vec l, ComplexVec d),
        (∀ p, z p = χ p • euclideanOfReal (u.val (A.param i p)).val) →
        ∀ j ≤ m, eLpNorm (iteratedFDeriv ℝ j (⇑z : Vec l → ComplexVec d)) 2
          (volume : Measure (Vec l)) ≤ (C : ℝ≥0∞) * ENNReal.ofReal ‖v‖ := by
  obtain ⟨D, hD0, hD⟩ := exists_norm_iteratedFDeriv_chart_cutoff_le A i m χ
  obtain ⟨C, hC0, hC⟩ :=
    A.exists_linkChartOrdinaryDerivativeSum_le_on_compact hsphere i m hK hKi
  obtain ⟨B, hB⟩ := exists_eLpNorm_chart_covariant_sum_le A hsphere i m hK hKi
  have hDC : 0 ≤ D * C := mul_nonneg hD0 hC0
  let E : ℝ≥0 := ⟨D * C, hDC⟩
  refine ⟨E * B, fun u v hv z hz j hj => ?_⟩
  let μ : Measure (Vec l) := volume
  let F := iteratedFDeriv ℝ j (⇑z : Vec l → ComplexVec d)
  let G (p : Vec l) : ℝ :=
    ∑ k ∈ Finset.range (m + 1), ∑ I : Fin k → Fin l,
      ‖linkChartJet (A.param i) u.val k p I‖
  have hzeq : (⇑z : Vec l → ComplexVec d) =
      fun p => χ p • euclideanOfReal (u.val (A.param i p)).val := funext hz
  have hsupport : tsupport (⇑z : Vec l → ComplexVec d) ⊆ K := by
    rw [hzeq]
    exact (tsupport_smul_subset_left (⇑χ : Vec l → ℂ) _).trans hχ
  have hFind : K.indicator F = F :=
    Set.indicator_eq_self.mpr ((support_iteratedFDeriv_subset (𝕜 := ℝ) j).trans hsupport)
  have hlim : eLpNorm F 2 μ = eLpNorm F 2 (μ.restrict K) := by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hK.measurableSet.nullMeasurableSet, hFind]
  let _ : SecondCountableTopologyEither (Vec l)
      (ContinuousMultilinearMap ℝ (fun _ : Fin j => Vec l) (ComplexVec d)) :=
    secondCountableTopologyEither_of_left _ _
  have hmeas : AEStronglyMeasurable F (μ.restrict K) :=
    ((z.smooth ⊤).continuous_iteratedFDeriv (by exact_mod_cast (le_top : (j : ℕ∞) ≤ ⊤))).aestronglyMeasurable
  have hpt : ∀ᵐ p ∂(μ.restrict K), ‖F p‖ ≤ ((D * C) • G) p := by
    filter_upwards [ae_restrict_mem (μ := μ) hK.measurableSet] with p hp
    change ‖iteratedFDeriv ℝ j (⇑z : Vec l → ComplexVec d) p‖ ≤ (D * C) * G p
    rw [hzeq]
    calc
      _ ≤ D * linkChartOrdinaryDerivativeSum A i m u p := hD u p (hKi hp) j hj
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
/-- The coordinate Sobolev norm of a localized normal section is bounded
by its global weighted covariant jet norm. -/
theorem LinkAtlas.exists_norm_sobolev_normalSection_chart_cutoff_le
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (m : ℕ)
    {K : Set (Vec l)} (hK : IsCompact K) (hKi : K ⊆ (A.param i).source)
    (χ : 𝓢(Vec l, ℂ)) (hχ : tsupport χ ⊆ K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (v : LinkJetL2 A m),
      (∀ t : LinkJetIndex A m, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v t) p = weightedJetComponent A u t p) →
      ∀ z : 𝓢(Vec l, ComplexVec d),
        (∀ p, z p = χ p • euclideanOfReal (u.val (A.param i p)).val) →
        ‖SchwartzMap.toBesselPotentialSpaceCLM (m : ℝ) 2 z‖ ≤ C * ‖v‖ := by
  obtain ⟨D, hD⟩ :=
    A.exists_eLpNorm_iteratedFDeriv_normalSection_chart_cutoff_le hsphere i m hK hKi χ hχ
  obtain ⟨B, _, hB0, _, hB⟩ :=
    exists_schwartz_sobolev_coordinateJetNormSq_comparison (n := l) (F := ComplexVec d) m
  let S : ℝ := ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin l, (D : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let C := Real.sqrt (B * S)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun u v hv z hz => ?_⟩
  let derivatives (j : ℕ) (I : Fin j → Fin l) : 𝓢(Vec l, ComplexVec d) :=
    ∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} z
  have hn (j : ℕ) (hj : j ≤ m) (I : Fin j → Fin l) :
      ‖(derivatives j I).toLp 2‖ ≤ (D : ℝ) * ‖v‖ := by
    have hnorm : eLpNorm (derivatives j I) 2 (volume : Measure (Vec l)) ≤
        eLpNorm (iteratedFDeriv ℝ j (⇑z : Vec l → ComplexVec d)) 2 volume := by
      apply eLpNorm_mono (derivatives j I).continuous.aestronglyMeasurable
      intro p
      change ‖(∂^{fun a => EuclideanSpace.single (I a) (1 : ℝ)} z) p‖ ≤ _
      rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
      simpa only [EuclideanSpace.single, PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] using
        (iteratedFDeriv ℝ j (⇑z : Vec l → ComplexVec d) p).le_opNorm
          (fun a => (EuclideanSpace.single (I a) (1 : ℝ) : Vec l))
    rw [SchwartzMap.norm_toLp]
    apply ENNReal.toReal_le_of_le_ofReal (mul_nonneg D.coe_nonneg (norm_nonneg _))
    rw [ENNReal.ofReal_mul D.coe_nonneg, ENNReal.ofReal_coe_nnreal]
    exact hnorm.trans (hD u v hv z hz j hj)
  have henergy : schwartzCoordinateJetNormSq m z ≤ S * ‖v‖ ^ 2 := by
    rw [schwartzCoordinateJetNormSq_eq]
    calc
      _ ≤ ∑ j : Fin (m + 1), ∑ _I : Fin j.val → Fin l, ((D : ℝ) * ‖v‖) ^ 2 :=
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
