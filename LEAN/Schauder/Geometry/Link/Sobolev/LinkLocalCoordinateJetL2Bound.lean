import Schauder.Geometry.Link.Sobolev.LinkCompactUnweightedCoordinateJet
import Schauder.Geometry.Link.Sobolev.LinkLocalWeightedCoordinateJetL2
import Mathlib.Analysis.Calculus.FDeriv.Measurable

namespace Schauder

open MeasureTheory
open scoped ENNReal NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

theorem LinkAtlas.exists_eLpNorm_linkChartJet_le_on_compact_cell
    (A : LinkAtlas l Γ) (i : Fin A.count) (K : Set (Vec l))
    (hK : IsCompact K) (hKs : K ⊆ (A.param i).source) (j : ℕ) :
    ∃ C : ℝ≥0, ∀ (u : SmoothNormalSection A) (v : LinkSobolev A j),
      (∀ t : LinkJetIndex A j, ∀ᵐ p ∂(volume : Measure (Vec l)),
        (v.val t) p = weightedJetComponent A u t p) →
      ∀ I : Fin j → Fin l,
        eLpNorm ((K ∩ A.integrationCell i).indicator
          (fun p => linkChartJet (A.param i) u.val j p I)) 2
          (volume : Measure (Vec l)) ≤ ENNReal.ofReal ((C : ℝ) * ‖v‖) := by
  classical
  obtain ⟨B, hB, hjet⟩ := A.exists_norm_linkChartJet_le_weightedJet_on_compact
    i hK hKs j
  let N : ℕ := Fintype.card (Fin j → Fin d)
  refine ⟨⟨B * (N : ℝ), mul_nonneg hB (Nat.cast_nonneg N)⟩, ?_⟩
  intro u v hrep I
  let μ : Measure (Vec l) := volume
  let t (a : Fin j → Fin d) : LinkJetIndex A j :=
    ⟨⟨j, Nat.lt_succ_self j⟩, (i, a)⟩
  let L (a : Fin j → Fin d) : Lp (Vec d) 2 μ := v.val (t a)
  let f (a : Fin j → Fin d) (p : Vec l) : ℝ := ‖L a p‖
  let F (p : Vec l) : ℝ := ∑ a, f a p
  have hrep_all : ∀ᵐ p ∂μ, ∀ a, L a p = weightedJetComponent A u (t a) p :=
    ae_all_iff.mpr fun a => hrep (t a)
  have hf_nonneg (a : Fin j → Fin d) (p : Vec l) : 0 ≤ f a p :=
    norm_nonneg _
  have hsquares (p : Vec l) (s : Finset (Fin j → Fin d)) :
      (∑ a ∈ s, f a p ^ 2) ≤ (∑ a ∈ s, f a p) ^ 2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        have hcross : 0 ≤ f a p * (∑ b ∈ s, f b p) :=
          mul_nonneg (hf_nonneg a p) (Finset.sum_nonneg fun b _ => hf_nonneg b p)
        nlinarith only [ih, hcross]
  have hF_nonneg (p : Vec l) : 0 ≤ F p :=
    Finset.sum_nonneg fun a _ => hf_nonneg a p
  have hpoint : ∀ᵐ p ∂μ,
      ‖(K ∩ A.integrationCell i).indicator
          (fun q => linkChartJet (A.param i) u.val j q I) p‖ ≤
        ‖(B • F) p‖ := by
    filter_upwards [hrep_all] with p hp
    by_cases hmem : p ∈ K ∩ A.integrationCell i
    · rw [Set.indicator_of_mem hmem]
      change ‖linkChartJet (A.param i) u.val j p I‖ ≤ ‖B * F p‖
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB (hF_nonneg p))]
      have hsqrt : Real.sqrt (∑ a, f a p ^ 2) ≤ F p := by
        calc
          _ ≤ Real.sqrt (F p ^ 2) := Real.sqrt_le_sqrt (hsquares p Finset.univ)
          _ = F p := Real.sqrt_sq (hF_nonneg p)
      calc
        _ ≤ B * Real.sqrt (∑ a, f a p ^ 2) := by
          have h := hjet u p hmem.1 hmem.2 I
          change ‖linkChartJet (A.param i) u.val j p I‖ ≤
            B * Real.sqrt (∑ a : Fin j → Fin d,
              ‖weightedJetComponent A u (t a) p‖ ^ 2) at h
          simp_rw [← hp] at h
          exact h
        _ ≤ B * F p := mul_le_mul_of_nonneg_left hsqrt hB
    · rw [Set.indicator_of_notMem hmem, norm_zero]
      exact norm_nonneg _
  have hf_meas (a : Fin j → Fin d) : AEStronglyMeasurable (f a) μ :=
    (Lp.aestronglyMeasurable (L a)).norm
  have hsum (s : Finset (Fin j → Fin d)) :
      AEStronglyMeasurable (fun p => ∑ a ∈ s, f a p) μ ∧
        eLpNorm (fun p => ∑ a ∈ s, f a p) 2 μ ≤
          ∑ a ∈ s, eLpNorm (f a) 2 μ := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        refine ⟨aestronglyMeasurable_const, ?_⟩
        change eLpNorm (0 : Vec l → ℝ) 2 μ ≤ 0
        simp only [eLpNorm_zero, le_refl]
    | @insert a s ha ih =>
        have hsplit : (fun p => ∑ b ∈ insert a s, f b p) =
            f a + (fun p => ∑ b ∈ s, f b p) := by
          funext p
          exact Finset.sum_insert ha
        rw [hsplit, Finset.sum_insert ha]
        refine ⟨(hf_meas a).add ih.1, ?_⟩
        have hadd : eLpNorm (f a + (fun p => ∑ b ∈ s, f b p)) 2 μ ≤
            eLpNorm (f a) 2 μ + eLpNorm (fun p => ∑ b ∈ s, f b p) 2 μ := by
          exact eLpNorm_add_le (by norm_num)
        exact hadd.trans (add_le_add_right ih.2 _)
  have hcomponent (a : Fin j → Fin d) :
      eLpNorm (f a) 2 μ ≤ ENNReal.ofReal ‖v‖ := by
    have hcoord : ‖L a‖ ≤ ‖v‖ := by
      change ‖v.val (t a)‖ ≤ ‖v.val‖
      exact PiLp.norm_apply_le v.val (t a)
    have hLp : eLpNorm (L a) 2 μ = ENNReal.ofReal ‖L a‖ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top (L a))]
    change eLpNorm (fun p => ‖L a p‖) 2 μ ≤ _
    rw [eLpNorm_norm (L a) (Lp.aestronglyMeasurable (L a)), hLp]
    exact ENNReal.ofReal_le_ofReal hcoord
  have hF : eLpNorm F 2 μ ≤ ENNReal.ofReal ((N : ℝ) * ‖v‖) := by
    calc
      eLpNorm F 2 μ ≤ ∑ a, eLpNorm (f a) 2 μ := (hsum Finset.univ).2
      _ ≤ ∑ _a : Fin j → Fin d, ENNReal.ofReal ‖v‖ :=
        Finset.sum_le_sum fun a _ => hcomponent a
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast]
  have hscale : eLpNorm (B • F) 2 μ ≤ ENNReal.ofReal B * eLpNorm F 2 μ := by
    have hscalar : ‖B‖ₑ = ENNReal.ofReal B := by
      exact Real.eNorm_of_nonneg hB
    rw [← hscalar]
    exact eLpNorm_const_smul_le
  have hlocal :
      eLpNorm ((K ∩ A.integrationCell i).indicator
        (fun p => linkChartJet (A.param i) u.val j p I)) 2 μ ≤
        eLpNorm (B • F) 2 μ := by
    let D : Set (Vec l) := K ∩ A.integrationCell i
    let jet (p : Vec l) := linkChartJet (A.param i) u.val j p I
    let J := D.indicator jet
    let w (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
    let W := D.indicator (fun p => w p • jet p)
    have hW : MemLp W 2 μ :=
      A.memLp_local_weighted_linkChartJet i hK hKs u v.val hrep j le_rfl I
    have hvec (a : Fin l) : Measurable (linkChartVector (A.param i) a) := by
      exact measurable_fderiv_apply_const ℝ (fun q : Vec l => ((A.param i) q).val)
        (EuclideanSpace.single a 1)
    have hmetric : Measurable (linkChartMetric (A.param i)) := by
      refine measurable_pi_iff.mpr fun a => measurable_pi_iff.mpr fun b => ?_
      exact (hvec a).inner (hvec b)
    have hdet : Continuous (Matrix.det : Matrix (Fin l) (Fin l) ℝ → ℝ) :=
      continuous_id.matrix_det
    have hw : Measurable w :=
      Real.continuous_sqrt.measurable.comp
        (Real.continuous_sqrt.measurable.comp (hdet.measurable.comp hmetric))
    have hJ_eq : J = fun p => (w p)⁻¹ • W p := by
      funext p
      change D.indicator jet p = (w p)⁻¹ • D.indicator (fun q => w q • jet q) p
      by_cases hp : p ∈ D
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, smul_smul,
          inv_mul_cancel₀ (ne_of_gt (A.chartJetWeight_pos (hKs hp.1))), one_smul]
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, smul_zero]
    have hJ : AEStronglyMeasurable J μ := by
      rw [hJ_eq]
      exact hw.inv.aestronglyMeasurable.smul hW.aestronglyMeasurable
    exact eLpNorm_mono_ae hJ hpoint
  calc
    _ ≤ eLpNorm (B • F) 2 μ := hlocal
    _ ≤ ENNReal.ofReal B * eLpNorm F 2 μ := hscale
    _ ≤ ENNReal.ofReal B * ENNReal.ofReal ((N : ℝ) * ‖v‖) :=
      mul_le_mul_of_nonneg_left hF (show 0 ≤ ENNReal.ofReal B from zero_le)
    _ = ENNReal.ofReal ((B * (N : ℝ)) * ‖v‖) := by
      rw [mul_assoc, ENNReal.ofReal_mul hB]

end

end Schauder
