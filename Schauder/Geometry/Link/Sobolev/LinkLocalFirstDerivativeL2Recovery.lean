import Schauder.Geometry.Link.Jets.LinkSphericalLocalFirstDerivativeRecovery
import Schauder.Geometry.Link.Jets.LinkFirstFrameJetDescent

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem aestronglyMeasurable_restrict_of_continuousOn
    {l : ℕ} {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {μ : Measure (Vec l)} {K : Set (Vec l)}
    (hK : MeasurableSet K) {f : Vec l → E} (hf : ContinuousOn f K) :
    AEStronglyMeasurable f (μ.restrict K) := by
  classical
  have hfK : Measurable (fun p : K => f p) :=
    (continuousOn_iff_continuous_restrict.mp hf).measurable
  have hind : Measurable (K.indicator f) := by
    intro S hS
    have hpre : MeasurableSet (K ∩ f ⁻¹' S) := by
      have heq : (Subtype.val : K → Vec l) '' ((fun p : K => f p) ⁻¹' S) =
          K ∩ f ⁻¹' S := by
        ext p
        constructor
        · rintro ⟨q, hq, rfl⟩
          exact ⟨q.property, hq⟩
        · rintro ⟨hp, hpS⟩
          exact ⟨⟨p, hp⟩, hpS, rfl⟩
      rw [← heq]
      exact (MeasurableEmbedding.subtype_coe hK).measurableSet_image' (hfK hS)
    by_cases hzero : (0 : E) ∈ S
    · have heq : (K.indicator f) ⁻¹' S = (K ∩ f ⁻¹' S) ∪ Kᶜ := by
        ext p
        by_cases hp : p ∈ K <;> simp [hp, hzero]
      rw [heq]
      exact hpre.union hK.compl
    · have heq : (K.indicator f) ⁻¹' S = K ∩ f ⁻¹' S := by
        ext p
        by_cases hp : p ∈ K <;> simp [hp, hzero]
      rw [heq]
      exact hpre
  refine hind.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := μ) hK] with p hp
  change K.indicator f p = f p
  rw [Set.indicator_of_mem hp]

theorem LinkAtlas.exists_eLpNorm_fderiv_le_value_add_first_frameJet_on_compact
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (K : Set (Vec l)) (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SmoothNormalSection A,
      let v : Vec l → Vec d := fun p => u.val ((A.param i) p)
      let ν : Measure (Vec l) := (volume : Measure (Vec l)).restrict K
      eLpNorm (fun p => fderiv ℝ v p) 2 ν ≤ ENNReal.ofReal C *
        (eLpNorm v 2 ν + ∑ a : Fin d,
          eLpNorm (fun p => linkFrameJet (A.param i) u.val 1 (fun _ => a) p) 2 ν) := by
  classical
  obtain ⟨C, hC, hlocal⟩ :=
    A.exists_norm_fderiv_le_value_add_first_frameJet_on_compact hsphere i K hK hKs
  refine ⟨C, hC, ?_⟩
  intro u
  let v : Vec l → Vec d := fun p => u.val ((A.param i) p)
  let ν : Measure (Vec l) := (volume : Measure (Vec l)).restrict K
  let D := fderiv ℝ v
  let J (a : Fin d) (p : Vec l) := linkFrameJet (A.param i) u.val 1 (fun _ => a) p
  let g (p : Vec l) := ‖v p‖
  let f (a : Fin d) (p : Vec l) := ‖J a p‖
  let F (p : Vec l) := ∑ a, f a p
  change eLpNorm D 2 ν ≤ ENNReal.ofReal C * (eLpNorm v 2 ν + ∑ a, eLpNorm (J a) 2 ν)
  have hKmeas : MeasurableSet K := hK.isClosed.measurableSet
  have hv (p : Vec l) (hp : p ∈ K) : ContDiffAt ℝ 1 v p :=
    (u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds (hKs hp))
  have hv_ae : AEStronglyMeasurable v ν :=
    aestronglyMeasurable_restrict_of_continuousOn hKmeas fun p hp =>
      (hv p hp).continuousAt.continuousWithinAt
  have hDcont : ContinuousOn D K := fun p hp =>
    ((hv p hp).continuousAt_fderiv (by norm_num)).continuousWithinAt
  have hD_ae : AEStronglyMeasurable D ν := by
    letI : MeasurableSpace (Vec l →L[ℝ] Vec d) := borel _
    letI : BorelSpace (Vec l →L[ℝ] Vec d) := ⟨rfl⟩
    exact aestronglyMeasurable_restrict_of_continuousOn hKmeas hDcont
  have hJ_ae (a : Fin d) : AEStronglyMeasurable (J a) ν := by
    obtain ⟨G, hG, hGchart⟩ := A.exists_continuous_linkFrameJet_one hsphere u a
    have hcomp : ContinuousOn (fun p => G ((A.param i) p)) K := by
      intro p hp
      exact (hG.continuousAt.comp ((A.param i).continuousAt (hKs hp))).continuousWithinAt
    have hJcont : ContinuousOn (J a) K :=
      hcomp.congr (fun p hp => (hGchart i p (hKs hp)).symm)
    exact aestronglyMeasurable_restrict_of_continuousOn hKmeas hJcont
  have hg_ae : AEStronglyMeasurable g ν := hv_ae.norm
  have hf_ae (a : Fin d) : AEStronglyMeasurable (f a) ν := (hJ_ae a).norm
  have hsquares (p : Vec l) (s : Finset (Fin d)) :
      (∑ a ∈ s, f a p ^ 2) ≤ (∑ a ∈ s, f a p) ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcross : 0 ≤ f a p * (∑ b ∈ s, f b p) :=
          mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun b _ => norm_nonneg (J b p))
        nlinarith only [ih, hcross]
  have hpoint : ∀ᵐ p ∂ν, ‖D p‖ ≤ ‖(C • (g + F)) p‖ := by
    have hmem : ∀ᵐ p ∂ν, p ∈ K := ae_restrict_mem hKmeas
    filter_upwards [hmem] with p hp
    have hF_nonneg : 0 ≤ F p := Finset.sum_nonneg fun a _ => norm_nonneg (J a p)
    have hsqrt : Real.sqrt (∑ a, f a p ^ 2) ≤ F p :=
      (Real.sqrt_le_sqrt (hsquares p Finset.univ)).trans_eq (Real.sqrt_sq hF_nonneg)
    change ‖D p‖ ≤ ‖C * (g p + F p)‖
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (add_nonneg (norm_nonneg _) hF_nonneg))]
    have hsum_le : g p + Real.sqrt (∑ a, f a p ^ 2) ≤ g p + F p :=
      add_le_add (le_refl (g p)) hsqrt
    exact (hlocal u p hp).trans (mul_le_mul_of_nonneg_left hsum_le hC)
  have hsum (s : Finset (Fin d)) :
      AEStronglyMeasurable (fun p => ∑ a ∈ s, f a p) ν ∧
        eLpNorm (fun p => ∑ a ∈ s, f a p) 2 ν ≤ ∑ a ∈ s, eLpNorm (f a) 2 ν := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        refine ⟨aestronglyMeasurable_const, ?_⟩
        change eLpNorm (0 : Vec l → ℝ) 2 ν ≤ 0
        simp only [eLpNorm_zero, le_refl]
    | @insert a s ha ih =>
        have hsplit : (fun p => ∑ b ∈ insert a s, f b p) =
            f a + (fun p => ∑ b ∈ s, f b p) := by
          funext p
          exact Finset.sum_insert ha
        rw [hsplit, Finset.sum_insert ha]
        refine ⟨(hf_ae a).add ih.1, ?_⟩
        have hadd : eLpNorm (f a + (fun p => ∑ b ∈ s, f b p)) 2 ν ≤
            eLpNorm (f a) 2 ν + eLpNorm (fun p => ∑ b ∈ s, f b p) 2 ν := by
          exact eLpNorm_add_le (by norm_num)
        exact hadd.trans (add_le_add (le_refl (eLpNorm (f a) 2 ν)) ih.2)
  have hadd : eLpNorm (g + F) 2 ν ≤ eLpNorm g 2 ν + eLpNorm F 2 ν := by
    exact eLpNorm_add_le (by norm_num)
  have hFbound : eLpNorm F 2 ν ≤ ∑ a, eLpNorm (J a) 2 ν := by
    have hnorm (a : Fin d) : eLpNorm (f a) 2 ν = eLpNorm (J a) 2 ν :=
      eLpNorm_norm (J a) (hJ_ae a)
    simpa only [hnorm] using (hsum Finset.univ).2
  have hgbound : eLpNorm g 2 ν = eLpNorm v 2 ν := eLpNorm_norm v hv_ae
  calc
    eLpNorm D 2 ν ≤ eLpNorm (C • (g + F)) 2 ν := eLpNorm_mono_ae hD_ae hpoint
    _ ≤ ENNReal.ofReal C * eLpNorm (g + F) 2 ν := by
      rw [← Real.eNorm_of_nonneg hC]
      exact eLpNorm_const_smul_le
    _ ≤ ENNReal.ofReal C * (eLpNorm v 2 ν + ∑ a, eLpNorm (J a) 2 ν) := by
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ ENNReal.ofReal C from zero_le)
      exact hadd.trans (add_le_add hgbound.le hFbound)

end

end Schauder
