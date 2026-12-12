import Schauder.PDE.Radial.Cutoff.RadialLogCutoffPoissonTest
import Schauder.PDE.Radial.Cutoff.RadialLogCutoffWeakPoissonLimit
import Schauder.PDE.Radial.Cutoff.FlatRadialLogCutoffGradientL1
import Schauder.PDE.Radial.Cutoff.FlatRadialLogCutoffLaplacianL1

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff Topology

private theorem unitBall_bound_of_continuous {m : ℕ} {g : Vec m → ℝ}
    (hg : Continuous g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X ∈ Metric.ball (0 : Vec m) 1, g X ≤ C := by
  have hne : (Metric.closedBall (0 : Vec m) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨Y, _, hY⟩ :=
    (isCompact_closedBall (0 : Vec m) 1).exists_isMaxOn hne hg.continuousOn
  exact ⟨max (g Y) 0, le_max_right _ _, fun X hX =>
    (show g X ≤ g Y from hY (Metric.ball_subset_closedBall hX)).trans (le_max_left _ _)⟩

private theorem unitBall_subset_cutoff_cylinder (k n : ℕ) :
    let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    Metric.ball (0 : Vec (k + n)) 1 ⊆
      A ⁻¹' (Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1) := by
  intro A X hX
  have hX' : ‖X‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hX
  have hsq : ‖X‖ ^ 2 < 1 := by
    have hp := mul_pos (sub_pos.mpr hX') (show 0 < 1 + ‖X‖ by positivity)
    nlinarith only [hp]
  have hsplit : ‖X‖ ^ 2 = ‖(A X).1‖ ^ 2 + ‖(A X).2‖ ^ 2 :=
    (finAddEquivProd_volume_and_norm k n).2 X
  have hlt (r : ℝ) (hr : r ^ 2 ≤ ‖X‖ ^ 2) : r < 1 := by
    by_contra! h
    have hp := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r + 1 by linarith only [h])
    nlinarith only [hp, hr, hsq]
  change (A X).1 ∈ Metric.ball (0 : Vec k) 1 ∧
    (A X).2 ∈ Metric.ball (0 : Vec n) 1
  simp only [Metric.mem_ball, dist_zero_right]
  exact ⟨hlt _ (by rw [hsplit]; exact le_add_of_nonneg_right (sq_nonneg _)),
    hlt _ (by rw [hsplit]; exact le_add_of_nonneg_left (sq_nonneg _))⟩

/-- The integral of a function of the normal variable over the cutoff cylinder. -/
private theorem integral_cutoff_cylinder_fst (k n : ℕ) (g : Vec k → ℝ) :
    (∫ p in Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1, g p.1) =
      (∫ x in Metric.ball (0 : Vec k) 1, g x) *
        (volume (Metric.ball (0 : Vec n) 1)).toReal := by
  let U := Metric.ball (0 : Vec k) 1
  let V := Metric.ball (0 : Vec n) 1
  have hU : MeasurableSet U := Metric.isOpen_ball.measurableSet
  have hV : MeasurableSet V := Metric.isOpen_ball.measurableSet
  have hind :
      (U ×ˢ V).indicator (fun p : Vec k × Vec n => g p.1) =
        fun p => U.indicator g p.1 * V.indicator (fun _ => (1 : ℝ)) p.2 := by
    funext p
    by_cases hx : p.1 ∈ U <;> by_cases hy : p.2 ∈ V <;>
      simp [Set.indicator, Set.mem_prod, hx, hy]
  change (∫ p in U ×ˢ V, g p.1) = (∫ x in U, g x) * (volume V).toReal
  rw [← integral_indicator (hU.prod hV), hind]
  change
    (∫ p : Vec k × Vec n, U.indicator g p.1 * V.indicator (fun _ => (1 : ℝ)) p.2
      ∂((volume : Measure (Vec k)).prod (volume : Measure (Vec n)))) =
      (∫ x in U, g x) * (volume V).toReal
  rw [integral_prod_mul, integral_indicator hU, integral_indicator hV]
  simp [Measure.real, Measure.restrict_apply_univ]

private theorem flat_cutoff_gradient_unitBall (k n : ℕ) (hk : 2 ≤ k) :
    let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B := Metric.ball (0 : Vec (k + n)) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let χ : Vec (k + n) → ℝ := fun X => radialLogCutoff L ‖(A X).1‖
      IntegrableOn (fun X => ‖fderiv ℝ χ X‖) B ∧
        (∫ X in B, ‖fderiv ℝ χ X‖) ≤ C / L := by
  intro A B
  let P := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
  have hBP : B ⊆ A ⁻¹' P := unitBall_subset_cutoff_cylinder k n
  have hrestrict {g : Vec (k + n) → ℝ} (hg : IntegrableOn g (A ⁻¹' P))
      (hnonneg : ∀ X, 0 ≤ g X) :
      (∫ X in B, g X) ≤ ∫ X in A ⁻¹' P, g X :=
    setIntegral_mono_set hg (Eventually.of_forall hnonneg)
      (Eventually.of_forall fun _ hX => hBP hX)
  by_cases hn : 1 ≤ n
  · obtain ⟨C, hC, hgrad⟩ :=
      integrableOn_and_integral_norm_le_flatRadialLogCutoff_gradient k n hk hn
    refine ⟨C, hC, ?_⟩
    intro L hL χ
    obtain ⟨hi, hb⟩ := hgrad L hL
    exact ⟨hi.mono_set hBP, (hrestrict hi (fun _ => norm_nonneg _)).trans hb⟩
  · -- Extract the normal integral from the one-dimensional cylinder estimate.
    let v (m : ℕ) := (volume (Metric.ball (0 : Vec m) 1)).toReal
    have hv₁ : 0 < v 1 := by
      have hp : 0 < volume (Metric.ball (0 : Vec 1) 1) :=
        Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self zero_lt_one⟩
      have hf : volume (Metric.ball (0 : Vec 1) 1) < ⊤ :=
        (measure_mono Metric.ball_subset_closedBall).trans_lt
          (isCompact_closedBall (0 : Vec 1) 1).measure_lt_top
      exact ENNReal.toReal_pos hp.ne' hf.ne
    have hvn : 0 ≤ v n := ENNReal.toReal_nonneg
    obtain ⟨C, hC, hgrad⟩ :=
      integrableOn_and_integral_norm_le_radialLogCutoff_gradient k 1 hk le_rfl
    refine ⟨C / v 1 * v n, mul_nonneg (div_nonneg hC hv₁.le) hvn, ?_⟩
    intro L hL χ
    have hLpos : 0 < L := zero_lt_one.trans_le hL
    let η : Vec k → ℝ := fun x => radialLogCutoff L ‖x‖
    let g : Vec k → ℝ := fun x => ‖fderiv ℝ η x‖
    let G : Vec k × Vec n → ℝ := fun p => g p.1
    have hη : ContDiff ℝ 1 η :=
      (contDiff_radialLogCutoff_norm k L hLpos).of_le (by simp)
    have hg : Continuous g := (hη.continuous_fderiv (by norm_num)).norm
    have hG : Continuous G := hg.comp continuous_fst
    have hGi : IntegrableOn G P := by
      let Q := Metric.closedBall (0 : Vec k) 1 ×ˢ Metric.closedBall (0 : Vec n) 1
      have hQ : IsCompact Q := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
      have hPQ : P ⊆ Q := fun _ hp =>
        ⟨Metric.ball_subset_closedBall hp.1, Metric.ball_subset_closedBall hp.2⟩
      exact (hG.continuousOn.integrableOn_compact hQ).mono_set hPQ
    have hP : MeasurableSet P :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hmap := (finAddEquivProd_volume_and_norm k n).1.restrict_preimage hP
    have hEmb : MeasurableEmbedding A :=
      A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    have hpull : IntegrableOn (G ∘ A) (A ⁻¹' P) :=
      (hmap.integrable_comp_emb hEmb).2 hGi
    let proj : Vec (k + n) →L[ℝ] Vec k :=
      (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp A.toContinuousLinearMap
    have hχ : ContDiff ℝ 1 χ := hη.comp proj.contDiff
    have hdom (X : Vec (k + n)) : ‖fderiv ℝ χ X‖ ≤ (G ∘ A) X :=
      norm_fderiv_flatRadialLogCutoff_le k n L hLpos X
    have hi : IntegrableOn (fun X => ‖fderiv ℝ χ X‖) (A ⁻¹' P) :=
      hpull.mono' (hχ.continuous_fderiv (by norm_num)).norm.aestronglyMeasurable
        (Eventually.of_forall fun X => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact hdom X)
    have hb₁ :
        (∫ p in Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec 1) 1,
          g p.1) ≤ C / L := (hgrad L hL).2
    rw [integral_cutoff_cylinder_fst] at hb₁
    have hb : (∫ x in Metric.ball (0 : Vec k) 1, g x) ≤ C / L / v 1 :=
      (le_div_iff₀ hv₁).2 hb₁
    refine ⟨hi.mono_set hBP, (hrestrict hi (fun _ => norm_nonneg _)).trans ?_⟩
    calc
      (∫ X in A ⁻¹' P, ‖fderiv ℝ χ X‖) ≤ ∫ X in A ⁻¹' P, (G ∘ A) X :=
        integral_mono_ae hi hpull (Eventually.of_forall hdom)
      _ = ∫ p in P, G p := hmap.integral_comp hEmb G
      _ = (∫ x in Metric.ball (0 : Vec k) 1, g x) * v n :=
        integral_cutoff_cylinder_fst k n g
      _ ≤ (C / L / v 1) * v n := mul_le_mul_of_nonneg_right hb hvn
      _ = (C / v 1 * v n) / L := by ring

/-- The flat Laplacian estimate on the ball, including an empty tangential block. -/
private theorem flat_cutoff_laplacian_unitBall (k n : ℕ) (hk : 2 ≤ k) :
    let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
    let B := Metric.ball (0 : Vec (k + n)) 1
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      let χ : Vec (k + n) → ℝ := fun X => radialLogCutoff L ‖(A X).1‖
      let H : Vec (k + n) → ℝ := fun X =>
        ∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ χ) X
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)
      IntegrableOn H B ∧ (∫ X in B, ‖H X‖) ≤ C / L := by
  intro A B
  by_cases hn : 1 ≤ n
  · exact integrableOn_and_integral_norm_le_flatRadialLogCutoff_laplacian k n hk hn
  · -- The compiled product estimate already includes the codimension-two cancellation.
    let D := Metric.ball (0 : Vec k) 1 ×ˢ Metric.ball (0 : Vec n) 1
    have hBD : B ⊆ A ⁻¹' D := unitBall_subset_cutoff_cylinder k n
    have hD : MeasurableSet D :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hmap : MeasurePreserving A (volume.restrict (A ⁻¹' D)) (volume.restrict D) :=
      (finAddEquivProd_volume_and_norm k n).1.restrict_preimage hD
    have hEmb : MeasurableEmbedding A :=
      A.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    obtain ⟨C, hC, hbound⟩ := integrableOn_radialLogCutoff_laplacian_prod_and_bound k n hk
    refine ⟨C, hC, ?_⟩
    intro L hL χ H
    let E : Vec k × Vec n → ℝ := fun p =>
      if p.1 = 0 then 0 else
        deriv (deriv (radialLogCutoff L)) ‖p.1‖ +
          ((k : ℝ) - 1) / ‖p.1‖ * deriv (radialLogCutoff L) ‖p.1‖
    obtain ⟨hEi, hEb⟩ : IntegrableOn E D ∧ (∫ p in D, |E p|) ≤ C / L := hbound L hL
    have hH : H = E ∘ A := by
      funext X
      simpa only [H, Function.comp_apply, EuclideanSpace.basisFun_apply] using
        sum_secondFDeriv_flatRadialLogCutoff k n L (zero_lt_one.trans_le hL) X
    have hpull : IntegrableOn (E ∘ A) (A ⁻¹' D) :=
      (hmap.integrable_comp_emb hEmb).2 hEi
    change IntegrableOn H B ∧ (∫ X in B, ‖H X‖) ≤ C / L
    rw [hH]
    refine ⟨hpull.mono_set hBD, ?_⟩
    calc
      (∫ X in B, ‖(E ∘ A) X‖) ≤ ∫ X in A ⁻¹' D, ‖(E ∘ A) X‖ :=
        setIntegral_mono_set hpull.norm (Eventually.of_forall fun _ => norm_nonneg _)
          (Eventually.of_forall fun _ hX => hBD hX)
      _ = ∫ p in D, ‖E p‖ := hmap.integral_comp hEmb (fun p => ‖E p‖)
      _ ≤ C / L := by simpa only [Real.norm_eq_abs] using hEb

/-- A bounded classical Poisson solution off the flat radial spine satisfies
the weak Poisson identity on the entire unit ball. -/
theorem weakPoisson_of_bounded_offAxis_classical
    {k n q : ℕ} (hk : 2 ≤ k)
    {u F : Vec (k + n) → Vec q} {φ : Vec (k + n) → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφB : tsupport φ ⊆ Metric.ball (0 : Vec (k + n)) 1) :
    let B : Set (Vec (k + n)) := Metric.ball 0 1
    let x : Vec (k + n) →L[ℝ] Vec k :=
      (ContinuousLinearMap.fst ℝ (Vec k) (Vec n)).comp
        (EuclideanSpace.finAddEquivProd :
          Vec (k + n) ≃L[ℝ] Vec k × Vec n).toContinuousLinearMap
    let S : Set (Vec (k + n)) := {X | x X = 0}
    let e (i : Fin (k + n)) : Vec (k + n) := EuclideanSpace.single i 1
    let Δ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
        (w : Vec (k + n) → V) (X : Vec (k + n)) :=
      ∑ i : Fin (k + n), fderiv ℝ (fderiv ℝ w) X (e i) (e i)
    AEStronglyMeasurable u (volume.restrict B) →
      (∃ C : ℝ, ∀ X ∈ B \ S, ‖u X‖ ≤ C) →
      ContDiffOn ℝ 2 u (B \ S) →
      IntegrableOn F B →
      (∀ X ∈ B \ S, Δ u X = F X) →
      (∫ X in B, Δ φ X • u X) = ∫ X in B, φ X • F X := by
  intro B x S e Δ hum hub hu hF hEq
  let A : Vec (k + n) ≃L[ℝ] Vec k × Vec n := EuclideanSpace.finAddEquivProd
  let μ : Measure (Vec (k + n)) := volume.restrict B
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  letI : IsFiniteMeasure μ := ⟨by
    change volume.restrict B Set.univ < ⊤
    rw [Measure.restrict_apply_univ]
    exact (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : Vec (k + n)) 1).measure_lt_top⟩
  let i : Fin k := ⟨0, by omega⟩
  letI : Nontrivial (Vec k) :=
    ⟨⟨EuclideanSpace.single i 1, 0, by
      intro h
      have hi := congrArg (fun z : Vec k => z i) h
      simpa using hi⟩⟩
  let Z : Set (Vec k × Vec n) := ({0} : Set (Vec k)) ×ˢ Set.univ
  have hZ : MeasurableSet Z := (measurableSet_singleton 0).prod MeasurableSet.univ
  have hZnull : volume Z = 0 := by
    change (volume.prod volume) (({0} : Set (Vec k)) ×ˢ (Set.univ : Set (Vec n))) = 0
    simp only [Measure.prod_prod, measure_singleton, zero_mul]
  have hpre : A ⁻¹' Z = S := by
    ext X
    change ((A X).1 ∈ ({0} : Set (Vec k)) ∧ (A X).2 ∈ Set.univ) ↔ x X = 0
    simp only [Set.mem_singleton_iff, Set.mem_univ, and_true, x, A]
    rfl
  have hvol : MeasurePreserving A := (finAddEquivProd_volume_and_norm k n).1
  have hSnull : volume S = 0 := by
    rw [← hpre, ← Measure.map_apply hvol.measurable hZ, hvol.map_eq]
    exact hZnull
  have hoffVol : ∀ᵐ X ∂(volume : Measure (Vec (k + n))), X ∉ S := by
    apply ae_iff.2
    simpa only [not_not, Set.setOf_mem_eq] using hSnull
  have hoff : ∀ᵐ X ∂μ, X ∉ S := ae_restrict_of_ae hoffVol
  obtain ⟨C, hC⟩ := hub
  let U : ℝ := max C 0
  have hU : 0 ≤ U := le_max_right _ _
  have huBound : ∀ᵐ X ∂μ, ‖u X‖ ≤ U := by
    filter_upwards [ae_restrict_mem hB, hoff] with X hXB hXS
    exact (hC X ⟨hXB, hXS⟩).trans (le_max_left _ _)
  have hui : Integrable u μ := (integrable_const U).mono' hum huBound

  let length : ℕ → ℝ := fun j => (j : ℝ) + 1
  let χ : ℕ → Vec (k + n) → ℝ := fun j X => radialLogCutoff (length j) ‖x X‖
  have hlength₁ (j : ℕ) : 1 ≤ length j :=
    le_add_of_nonneg_left (Nat.cast_nonneg j)
  have hlengthPos (j : ℕ) : 0 < length j := zero_lt_one.trans_le (hlength₁ j)
  have hlength : Tendsto length atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    obtain ⟨J, hJ⟩ := exists_nat_ge b
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj' : (J : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact hJ.trans (hj'.trans (le_add_of_nonneg_right zero_le_one))
  have hχ (j : ℕ) : ContDiff ℝ ∞ (χ j) :=
    (contDiff_radialLogCutoff_norm k (length j) (hlengthPos j)).comp x.contDiff
  have hχb (j : ℕ) (X : Vec (k + n)) : ‖χ j X‖ ≤ 1 := by
    have h := (radialLogCutoff_properties (length j) (hlengthPos j)).2.2.2 ‖x X‖
    exact (Real.norm_of_nonneg h.1).trans_le h.2
  have hχlim : ∀ᵐ X ∂μ, Tendsto (fun j => χ j X) atTop (𝓝 1) := by
    filter_upwards [hoff] with X hX
    have hx : x X ≠ 0 := hX
    have heq : (fun j => χ j X) =ᶠ[atTop] (fun _ => (1 : ℝ)) :=
      hlength.eventually (radialLogCutoff_eventuallyEq_one (norm_pos_iff.mpr hx))
    exact (tendsto_congr' heq).2 tendsto_const_nhds

  let mixed (j : ℕ) (X : Vec (k + n)) : ℝ :=
    2 * ∑ i : Fin (k + n), fderiv ℝ (χ j) X (e i) * fderiv ℝ φ X (e i)
  let M (j : ℕ) (X : Vec (k + n)) : Vec q := mixed j X • u X
  let T (j : ℕ) (X : Vec (k + n)) : Vec q := (φ X * Δ (χ j) X) • u X
  have hexpand (j : ℕ) :
      (∫ X in B, (χ j X * Δ φ X + mixed j X + φ X * Δ (χ j) X) • u X) =
        ∫ X in B, (χ j X * φ X) • F X :=
    integral_expanded_radialLogCutoff_test_eq hk (length j) (hlengthPos j)
      hφ hφc hφB hu hEq

  have hdiff₁ {w : Vec (k + n) → ℝ} (hw : ContDiff ℝ ∞ w) :
      Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  have hdiff₂ {w : Vec (k + n) → ℝ} (hw : ContDiff ℝ ∞ w) :
      Continuous (fderiv ℝ (fderiv ℝ w)) := by
    have hw' : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by
      have h : (↑(1 + 1 : ℕ∞) : WithTop ℕ∞) ≤ ↑(⊤ : ℕ∞) :=
        WithTop.coe_le_coe.mpr le_top
      simpa only [WithTop.coe_add, WithTop.coe_one] using h)
    exact hw'.continuous_fderiv (by norm_num)
  have hΔ {w : Vec (k + n) → ℝ} (hw : ContDiff ℝ ∞ w) :
      Continuous (Δ w) := by
    exact continuous_finsetSum _ fun i _ =>
      ((hdiff₂ hw).clm_apply continuous_const).clm_apply continuous_const
  have hmixed (j : ℕ) : Continuous (mixed j) := by
    have hdir {w : Vec (k + n) → ℝ} (hw : ContDiff ℝ ∞ w) (i : Fin (k + n)) :
        Continuous (fun X => fderiv ℝ w X (e i)) :=
      (hdiff₁ hw).clm_apply continuous_const
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun i _ =>
      (hdir (hχ j) i).mul (hdir hφ i))
  obtain ⟨Cφ, hCφ, hφBound⟩ := unitBall_bound_of_continuous hφ.continuous.norm
  obtain ⟨C₁, hC₁, hdφBound⟩ := unitBall_bound_of_continuous (hdiff₁ hφ).norm
  obtain ⟨C₂, _, hΔφBound⟩ := unitBall_bound_of_continuous (hΔ hφ).norm

  let K : ℝ := ∑ i : Fin (k + n), ‖e i‖ * ‖e i‖
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hmixBound (j : ℕ) (X : Vec (k + n)) (hX : X ∈ B) :
      ‖mixed j X‖ ≤ (2 * (C₁ * K)) * ‖fderiv ℝ (χ j) X‖ := by
    have hi (i : Fin (k + n)) :
        ‖fderiv ℝ (χ j) X (e i) * fderiv ℝ φ X (e i)‖ ≤
          (‖fderiv ℝ (χ j) X‖ * C₁) * (‖e i‖ * ‖e i‖) := by
      rw [norm_mul]
      calc
        _ ≤ (‖fderiv ℝ (χ j) X‖ * ‖e i‖) * (C₁ * ‖e i‖) :=
          mul_le_mul ((fderiv ℝ (χ j) X).le_opNorm _)
            (((fderiv ℝ φ X).le_opNorm _).trans
              (mul_le_mul_of_nonneg_right (hdφBound X hX) (norm_nonneg _)))
            (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = _ := by ring
    calc
      ‖mixed j X‖ =
          2 * ‖∑ i : Fin (k + n), fderiv ℝ (χ j) X (e i) * fderiv ℝ φ X (e i)‖ := by
        dsimp only [mixed]
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      _ ≤ 2 * ∑ i : Fin (k + n), (‖fderiv ℝ (χ j) X‖ * C₁) * (‖e i‖ * ‖e i‖) :=
        mul_le_mul_of_nonneg_left
          ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hi i)) (by norm_num)
      _ = _ := by rw [← Finset.mul_sum]; change 2 * (_ * K) = _; ring

  obtain ⟨Cg, hCg, hg⟩ := flat_cutoff_gradient_unitBall k n hk
  obtain ⟨Cd, _, hd⟩ := flat_cutoff_laplacian_unitBall k n hk
  have hg' (j : ℕ) :
      Integrable (fun X => ‖fderiv ℝ (χ j) X‖) μ ∧
        (∫ X, ‖fderiv ℝ (χ j) X‖ ∂μ) ≤ Cg / length j :=
    hg (length j) (hlength₁ j)
  have hd' (j : ℕ) :
      Integrable (fun X => ‖Δ (χ j) X‖) μ ∧
        (∫ X, ‖Δ (χ j) X‖ ∂μ) ≤ Cd / length j := by
    obtain ⟨hi, hb⟩ := hd (length j) (hlength₁ j)
    exact ⟨hi.norm, hb⟩

  have hcontrol (W : Vec (k + n) → Vec q) (g : Vec (k + n) → ℝ)
      (hW : AEStronglyMeasurable W μ) (hgi : Integrable g μ)
      (c : ℝ) (hc : 0 ≤ c)
      (hdom : ∀ᵐ X ∂μ, ‖W X‖ ≤ c * g X) (D L : ℝ)
      (hb : (∫ X, g X ∂μ) ≤ D / L) :
      Integrable W μ ∧ (∫ X, ‖W X‖ ∂μ) ≤ (c * D) / L := by
    have hci : Integrable (fun X => c * g X) μ := hgi.const_mul c
    have hWi : Integrable W μ := hci.mono' hW hdom
    refine ⟨hWi, ?_⟩
    calc
      (∫ X, ‖W X‖ ∂μ) ≤ ∫ X, c * g X ∂μ := integral_mono_ae hWi.norm hci hdom
      _ = c * ∫ X, g X ∂μ := integral_const_mul _ _
      _ ≤ c * (D / L) := mul_le_mul_of_nonneg_left hb hc
      _ = (c * D) / L := by ring

  let a : ℝ := (2 * (C₁ * K)) * U
  let b : ℝ := Cφ * U
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hb : 0 ≤ b := mul_nonneg hCφ hU
  have hM (j : ℕ) : Integrable (M j) μ ∧
      (∫ X, ‖M j X‖ ∂μ) ≤ (a * Cg) / length j := by
    apply hcontrol (M j) (fun X => ‖fderiv ℝ (χ j) X‖)
      ((hmixed j).aestronglyMeasurable.smul hum) (hg' j).1 a ha
      _ Cg (length j) (hg' j).2
    filter_upwards [ae_restrict_mem hB, huBound] with X hX hUX
    change ‖mixed j X • u X‖ ≤ _
    rw [norm_smul]
    calc
      _ ≤ ((2 * (C₁ * K)) * ‖fderiv ℝ (χ j) X‖) * U :=
        mul_le_mul (hmixBound j X hX) hUX (norm_nonneg _) (by positivity)
      _ = _ := by dsimp [a]; ring
  have hT (j : ℕ) : Integrable (T j) μ ∧
      (∫ X, ‖T j X‖ ∂μ) ≤ (b * Cd) / length j := by
    apply hcontrol (T j) (fun X => ‖Δ (χ j) X‖)
      ((hφ.continuous.mul (hΔ (hχ j))).aestronglyMeasurable.smul hum)
      (hd' j).1 b hb _ Cd (length j) (hd' j).2
    filter_upwards [ae_restrict_mem hB, huBound] with X hX hUX
    change ‖(φ X * Δ (χ j) X) • u X‖ ≤ _
    rw [norm_smul, norm_mul]
    calc
      _ ≤ (Cφ * ‖Δ (χ j) X‖) * U :=
        mul_le_mul (mul_le_mul_of_nonneg_right (hφBound X hX) (norm_nonneg _))
          hUX (norm_nonneg _) (mul_nonneg hCφ (norm_nonneg _))
      _ = _ := by dsimp [b]; ring
  have hvanish (W : ℕ → Vec (k + n) → Vec q) (D : ℝ)
      (hW : ∀ j, (∫ X, ‖W j X‖ ∂μ) ≤ D / length j) :
      Tendsto (fun j => ∫ X, ‖W j X‖ ∂μ) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 ?_
    intro ε hε
    filter_upwards [(tendsto_atTop.1 hlength) (D / ε + 1)] with j hj
    have hj' : D / ε < length j :=
      (lt_add_of_pos_right _ zero_lt_one).trans_le hj
    have hsmall : D / length j < ε :=
      (div_lt_iff₀ (hlengthPos j)).2 (by
        rw [mul_comm ε (length j)]
        exact (div_lt_iff₀ hε).1 hj')
    rw [dist_zero_right, Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (hW j).trans_lt hsmall

  have hsmul {w : Vec (k + n) → Vec q} (hw : Integrable w μ)
      {g : Vec (k + n) → ℝ} (hgm : AEStronglyMeasurable g μ)
      {c : ℝ} (hgb : ∀ᵐ X ∂μ, ‖g X‖ ≤ c) :
      Integrable (fun X => g X • w X) μ := by
    apply (hw.norm.const_mul c).mono' (hgm.smul hw.aestronglyMeasurable)
    filter_upwards [hgb] with X hX
    change ‖g X • w X‖ ≤ c * ‖w X‖
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right hX (norm_nonneg _)
  let P : Vec (k + n) → Vec q := fun X => Δ φ X • u X
  let Q : Vec (k + n) → Vec q := fun X => φ X • F X
  have hPi : Integrable P μ := hsmul hui (hΔ hφ).aestronglyMeasurable
    ((ae_restrict_mem hB).mono hΔφBound)
  have hQi : Integrable Q μ := hsmul hF hφ.continuous.aestronglyMeasurable
    ((ae_restrict_mem hB).mono hφBound)
  have hχm (j : ℕ) : AEStronglyMeasurable (χ j) μ :=
    (hχ j).continuous.aestronglyMeasurable
  have hχb' (j : ℕ) : ∀ᵐ X ∂μ, ‖χ j X‖ ≤ 1 := Eventually.of_forall (hχb j)
  change (∫ X, P X ∂μ) = ∫ X, Q X ∂μ
  refine integral_eq_of_radialLogCutoff_test_limit P Q χ M T hPi hQi hχm hχb' hχlim
    (fun j => (hM j).1) (fun j => (hT j).1)
    (hvanish M (a * Cg) fun j => (hM j).2)
    (hvanish T (b * Cd) fun j => (hT j).2) ?_
  apply Eventually.of_forall
  intro j
  have hχPi := hsmul hPi (hχm j) (hχb' j)
  have hχQi := hsmul hQi (hχm j) (hχb' j)
  have heq :
      (∫ X, χ j X • P X ∂μ) + (∫ X, M j X ∂μ) + (∫ X, T j X ∂μ) =
        ∫ X, χ j X • Q X ∂μ := by
    calc
      _ = (∫ X, (χ j X • P X + M j X) ∂μ) + (∫ X, T j X ∂μ) :=
        congrArg (fun z : Vec q => z + (∫ X, T j X ∂μ))
          (integral_add hχPi (hM j).1).symm
      _ = ∫ X, (χ j X • P X + M j X + T j X) ∂μ :=
        (integral_add (hχPi.add (hM j).1) (hT j).1).symm
      _ = _ := by
        simpa only [add_smul, mul_smul, P, Q, M, T] using hexpand j
  have hsub :
      (∫ X, χ j X • (P X - Q X) ∂μ) =
        (∫ X, χ j X • P X ∂μ) - (∫ X, χ j X • Q X ∂μ) := by
    simp only [smul_sub]
    exact integral_sub hχPi hχQi
  rw [hsub, ← heq]
  abel

end Schauder
