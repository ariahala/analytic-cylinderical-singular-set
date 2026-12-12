import Schauder.Geometry.Link.Jets.LinkFrameJetReconstruction
import Schauder.Geometry.Link.Jets.LinkCompactChartJetFrameBound
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace

theorem LinkAtlas.memLp_local_weighted_linkChartJet
    {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (i : Fin A.count) {K : Set (Vec l)} (hK : IsCompact K)
    (hsub : K ⊆ (A.param i).source)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (j : ℕ) (hj : j ≤ s) (I : Fin j → Fin l) :
    MemLp ((K ∩ A.integrationCell i).indicator (fun p =>
      Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det) •
        linkChartJet (A.param i) u.val j p I))
      2 (volume : Measure (Vec l)) := by
  classical
  let μ : Measure (Vec l) := volume
  let D : Set (Vec l) := K ∩ A.integrationCell i
  let w (p : Vec l) := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
  let t (a : Fin j → Fin d) : LinkJetIndex A s := ⟨⟨j, Nat.lt_succ_of_le hj⟩, i, a⟩
  let V (a : Fin j → Fin d) (p : Vec l) := (v (t a)) p
  let F (a : Fin j → Fin d) (p : Vec l) := linkFrameJet (A.param i) u.val j a p
  let c (a : Fin j → Fin d) (p : Vec l) :=
    ∏ b : Fin j, ⟪linkChartVector (A.param i) (I b) p,
      (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ
  let target := D.indicator (fun p => w p • linkChartJet (A.param i) u.val j p I)
  change MemLp target 2 μ
  have hD : MeasurableSet D := hK.isClosed.measurableSet.inter
    (A.measurableSet_integrationCell i)
  have hV (a : Fin j → Fin d) : MemLp (V a) 2 μ := Lp.memLp (v (t a))
  have hv_all : ∀ᵐ p ∂μ, ∀ a : Fin j → Fin d,
      V a p = (A.integrationCell i).indicator (fun q => w q • F a q) p := by
    apply ae_all_iff.mpr
    intro a
    exact hv (t a)

  let x (p : Vec l) := ((A.param i) p).val
  have hvec (k : Fin l) :
      ContinuousOn (fun p => linkChartVector (A.param i) k p) D := by
    intro p hp
    have hx : ContDiffAt ℝ 1 x p :=
      (A.smooth_param i 1).contDiffAt
        ((A.param i).open_source.mem_nhds (hsub hp.1))
    have hdx : ContinuousAt (fderiv ℝ x) p := by
      first
      | exact hx.continuousAt_fderiv (by norm_num)
      | exact hx.continuousAt_fderiv
      | exact (hx.fderiv_right (m := 0) (by norm_num)).continuousAt
    change ContinuousWithinAt
      (fun q => fderiv ℝ x q (EuclideanSpace.single k 1)) D p
    exact (hdx.clm_apply continuousAt_const).continuousWithinAt
  have hc (a : Fin j → Fin d) : ContinuousOn (c a) D := by
    let f (b : Fin j) (p : Vec l) := ⟪linkChartVector (A.param i) (I b) p,
      (EuclideanSpace.single (a b) 1 : Vec d)⟫_ℝ
    have hf (b : Fin j) : ContinuousOn (f b) D := by
      first
      | exact (hvec (I b)).inner continuousOn_const
      | exact continuous_inner.comp_continuousOn ((hvec (I b)).prodMk continuousOn_const)
    have hprod (B : Finset (Fin j)) : ContinuousOn (fun p => ∏ b ∈ B, f b p) D := by
      induction B using Finset.induction_on with
      | empty =>
          simp only [Finset.prod_empty]
          exact continuousOn_const
      | @insert b B hb ih =>
          have hmul : ContinuousOn (fun p => f b p * ∏ k ∈ B, f k p) D :=
            (hf b).mul ih
          simpa only [Finset.prod_insert hb] using hmul
    exact hprod Finset.univ

  -- Relative openness on D makes the zero-extended coefficient measurable.
  have hc_meas (a : Fin j → Fin d) : Measurable (D.indicator (c a)) := by
    apply measurable_of_isOpen
    intro U hU
    have hrel : IsOpen ((fun p : D => c a (p : Vec l)) ⁻¹' U) :=
      hU.preimage (continuousOn_iff_continuous_restrict.mp (hc a))
    obtain ⟨O, hO, hpre⟩ := isOpen_induced_iff.mp hrel
    have hmem (p : Vec l) (hp : p ∈ D) : c a p ∈ U ↔ p ∈ O := by
      change (⟨p, hp⟩ : D) ∈ ((fun q : D => c a (q : Vec l)) ⁻¹' U) ↔
        (⟨p, hp⟩ : D) ∈ (Subtype.val ⁻¹' O)
      first | rw [hpre] | rw [← hpre]
    have heq : (D.indicator (c a)) ⁻¹' U =
        (D ∩ O) ∪ (if (0 : ℝ) ∈ U then Dᶜ else ∅) := by
      ext p
      by_cases hp : p ∈ D
      · by_cases h0 : (0 : ℝ) ∈ U <;>
          simp [Set.indicator_of_mem hp, hp, h0, hmem p hp]
      · by_cases h0 : (0 : ℝ) ∈ U <;>
          simp [Set.indicator_of_notMem hp, hp, h0]
    rw [heq]
    refine (hD.inter hO.measurableSet).union ?_
    split_ifs
    · exact hD.compl
    · exact MeasurableSet.empty

  let R (p : Vec l) := ∑ a : Fin j → Fin d, (D.indicator (c a) p) • V a p
  have hR : AEStronglyMeasurable R μ := by
    have hsum (B : Finset (Fin j → Fin d)) :
        AEStronglyMeasurable (fun p => ∑ a ∈ B, (D.indicator (c a) p) • V a p) μ := by
      induction B using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact aestronglyMeasurable_const
      | @insert a B ha ih =>
          have hterm := (hc_meas a).aestronglyMeasurable.smul (hV a).aestronglyMeasurable
          have hadd : AEStronglyMeasurable
              (fun p => D.indicator (c a) p • V a p +
                ∑ b ∈ B, D.indicator (c b) p • V b p) μ :=
            hterm.add ih
          simpa only [Finset.sum_insert ha] using hadd
    exact hsum Finset.univ
  have hrepr : target =ᵐ[μ] R := by
    filter_upwards [hv_all] with p hpV
    by_cases hp : p ∈ D
    · have hrec : linkChartJet (A.param i) u.val j p I =
          ∑ a : Fin j → Fin d, c a p • F a p :=
        A.linkChartJet_eq_sum_linkFrameJet i p (hsub hp.1) u.val j I
      dsimp only [target, R]
      rw [Set.indicator_of_mem hp, hrec, Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Set.indicator_of_mem hp, hpV a, Set.indicator_of_mem hp.2]
      simp only [smul_smul, mul_comm]
    · dsimp only [target, R]
      simp only [Set.indicator_of_notMem hp, zero_smul, Finset.sum_const_zero]

  obtain ⟨C, hC, hbound⟩ :=
    A.exists_norm_linkChartJet_le_frameNorm_on_compact i j K hK hsub
  let N (p : Vec l) := ∑ a : Fin j → Fin d, ‖V a p‖
  have hN : MemLp N 2 μ := by
    have hsum (B : Finset (Fin j → Fin d)) :
        MemLp (fun p => ∑ a ∈ B, ‖V a p‖) 2 μ := by
      induction B using Finset.induction_on with
      | empty =>
          simp only [Finset.sum_empty]
          exact MemLp.zero
      | @insert a B ha ih =>
          have hadd : MemLp (fun p => ‖V a p‖ + ∑ b ∈ B, ‖V b p‖) 2 μ :=
            (hV a).norm.add ih
          simpa only [Finset.sum_insert ha] using hadd
    exact hsum Finset.univ
  have hmajor : MemLp (fun p => C * N p) 2 μ := by
    first
    | exact hN.const_smul C
    | exact hN.const_mul C
  have hdom : ∀ᵐ p ∂μ, ‖target p‖ ≤ C * N p := by
    filter_upwards [hv_all] with p hpV
    by_cases hp : p ∈ D
    · have hw : 0 ≤ w p := Real.sqrt_nonneg _
      let S : ℝ := ∑ a : Fin j → Fin d, ‖F a p‖
      have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => norm_nonneg _
      have hsq : (∑ a : Fin j → Fin d, ‖F a p‖ ^ 2) ≤ S ^ 2 := by
        calc
          _ = ∑ a : Fin j → Fin d, ‖F a p‖ * ‖F a p‖ := by simp only [pow_two]
          _ ≤ ∑ a : Fin j → Fin d, S * ‖F a p‖ := by
            refine Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            exact Finset.single_le_sum (fun b _ => norm_nonneg (F b p)) ha
          _ = S ^ 2 := by rw [← Finset.mul_sum, pow_two]
      have hsqrt : Real.sqrt (∑ a : Fin j → Fin d, ‖F a p‖ ^ 2) ≤ S :=
        (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq hS)
      have hnormV (a : Fin j → Fin d) : ‖V a p‖ = w p * ‖F a p‖ := by
        rw [hpV a, Set.indicator_of_mem hp.2, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
      have hNS : N p = w p * S := by
        simp only [N, S, hnormV, Finset.mul_sum]
      calc
        ‖target p‖ = w p * ‖linkChartJet (A.param i) u.val j p I‖ := by
          dsimp only [target]
          rw [Set.indicator_of_mem hp, norm_smul, Real.norm_eq_abs, abs_of_nonneg hw]
        _ ≤ w p * (C * Real.sqrt (∑ a : Fin j → Fin d, ‖F a p‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (hbound u p hp.1 I) hw
        _ ≤ w p * (C * S) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hC) hw
        _ = C * N p := by rw [hNS, mul_left_comm]
    · dsimp only [target]
      rw [Set.indicator_of_notMem hp, norm_zero]
      exact mul_nonneg hC (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact hmajor.mono' (hR.congr hrepr.symm) hdom

end Schauder
