import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetDescent
import Schauder.Geometry.Link.Sobolev.LinkAllOrderWeightedJetMemLp

namespace Schauder

open MeasureTheory
open scoped BigOperators ENNReal

noncomputable section

private theorem continuousOn_frameComponentDensity {l d : ℕ} {Γ : Set (Vec d)}
    (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContinuousOn (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  classical
  apply Real.continuous_sqrt.comp_continuousOn
  intro p hp
  apply ContinuousAt.continuousWithinAt
  let x := A.param i
  let g (q : Vec l) := linkChartMetric x q
  have hdf : ContinuousAt (fderiv ℝ (fun q : Vec l => (x q).val)) p :=
    ((A.smooth_param i 1).contDiffAt (x.open_source.mem_nhds hp)).continuousAt_fderiv
      (by norm_num)
  have hv (b : Fin l) : ContinuousAt (linkChartVector x b) p := by
    change ContinuousAt (fun q =>
      fderiv ℝ (fun t : Vec l => (x t).val) q (EuclideanSpace.single b 1)) p
    exact hdf.clm_apply continuousAt_const
  have hg (b c : Fin l) : ContinuousAt (fun q => g q b c) p :=
    (hv b).inner (hv c)
  have hprod (σ : Equiv.Perm (Fin l)) (I : Finset (Fin l)) :
      ContinuousAt (fun q => ∏ b ∈ I, g q (σ b) b) p := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      exact continuousAt_const
    | insert b I hb ih =>
      simp only [Finset.prod_insert hb]
      exact (hg (σ b) b).mul ih
  let term (σ : Equiv.Perm (Fin l)) (q : Vec l) : ℝ :=
    Equiv.Perm.sign σ • ∏ b : Fin l, g q (σ b) b
  have hterm (σ : Equiv.Perm (Fin l)) : ContinuousAt (term σ) p := by
    have hsign : ContinuousAt (fun _ : Vec l => ((Equiv.Perm.sign σ : ℤ) : ℝ)) p :=
      continuousAt_const
    apply (hsign.mul (hprod σ Finset.univ)).congr_of_eventuallyEq
    exact Filter.Eventually.of_forall fun q => by
      simp only [term, Units.smul_def, zsmul_eq_mul, Pi.mul_apply]
  have hsum (I : Finset (Equiv.Perm (Fin l))) :
      ContinuousAt (fun q => ∑ σ ∈ I, term σ q) p := by
    induction I using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact continuousAt_const
    | insert σ I hσ ih =>
      simp only [Finset.sum_insert hσ]
      exact (hterm σ).add ih
  change ContinuousAt (fun q => (g q).det) p
  simp only [Matrix.det_apply]
  exact hsum Finset.univ

theorem LinkAtlas.sum_sq_frameJet_component_eq_lintegral_pushforward
    {l d s : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (u : SmoothNormalSection A) (v : LinkJetL2 A s)
    (hv : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (v t) p = weightedJetComponent A u t p)
    (j : Fin (s + 1)) (a : Fin j.val → Fin d) (F : Γ → Vec d)
    (hF : Continuous F)
    (hchart : ∀ (i : Fin A.count) (p : Vec l), p ∈ (A.param i).source →
      F ((A.param i) p) = linkFrameJet (A.param i) u.val j.val a p) :
    (∑ i : Fin A.count, ENNReal.ofReal (‖v ⟨j, (i, a)⟩‖ ^ 2)) =
      ∫⁻ θ : Γ, ENNReal.ofReal (‖F θ‖ ^ 2) ∂(∑ i : Fin A.count,
        Measure.map (fun p : Vec l => (A.param i) p)
          (((volume : Measure (Vec l)).restrict (A.integrationCell i)).withDensity
            (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det)))) := by
  classical
  let μ : Measure (Vec l) := volume
  let G (θ : Γ) : ℝ≥0∞ := ENNReal.ofReal (‖F θ‖ ^ 2)
  let ν (i : Fin A.count) : Measure Γ :=
    Measure.map (fun p : Vec l => (A.param i) p)
      ((μ.restrict (A.integrationCell i)).withDensity
        (fun p => ENNReal.ofReal (Real.sqrt (linkChartMetric (A.param i) p).det)))
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (hF.norm.pow 2).measurable
  have hnorm (i : Fin A.count) :
      ENNReal.ofReal (‖v ⟨j, (i, a)⟩‖ ^ 2) = ∫⁻ θ, G θ ∂ν i := by
    let t : LinkJetIndex A s := ⟨j, (i, a)⟩
    let x := A.param i
    let S := A.integrationCell i
    let ρ := μ.restrict S
    let D (p : Vec l) := Real.sqrt (linkChartMetric x p).det
    let f (p : Vec l) := ENNReal.ofReal (D p)
    have hS : MeasurableSet S := A.measurableSet_integrationCell i
    have hsub : S ⊆ x.source := fun _ hp => hp.1
    have hD : AEMeasurable D ρ :=
      ((continuousOn_frameComponentDensity A i).mono hsub).aestronglyMeasurable hS
        |>.aemeasurable
    have hf : AEMeasurable f ρ := ENNReal.measurable_ofReal.comp_aemeasurable hD
    have hxOn : ContinuousOn (fun p : Vec l => x p) x.source :=
      fun p hp => (x.continuousAt hp).continuousWithinAt
    have hx : AEMeasurable (fun p : Vec l => x p) ρ :=
      ((hxOn.mono hsub).aestronglyMeasurable hS).aemeasurable
    have hac : ρ.withDensity f ≪ ρ := withDensity_absolutelyContinuous _ _
    have hx' : AEMeasurable (fun p : Vec l => x p) (ρ.withDensity f) := hx.mono_ac hac
    have hGx : AEMeasurable (fun p : Vec l => G (x p)) ρ := hG.comp_aemeasurable hx
    have hGx' : AEMeasurable (fun p : Vec l => G (x p)) (ρ.withDensity f) :=
      hG.comp_aemeasurable hx'
    have hInt : Integrable (fun p => ‖(v t) p‖ ^ 2) μ := by
      simpa only [real_inner_self_eq_norm_sq] using L2.integrable_inner (𝕜 := ℝ) (v t) (v t)
    have hReal : ‖v t‖ ^ 2 = ∫ p, ‖(v t) p‖ ^ 2 ∂μ := by
      calc
        ‖v t‖ ^ 2 = @inner ℝ _ _ (v t) (v t) :=
          (real_inner_self_eq_norm_sq (v t)).symm
        _ = ∫ p, ‖(v t) p‖ ^ 2 ∂μ := by
          rw [L2.inner_def]
          exact integral_congr_ae
            (Filter.Eventually.of_forall fun p => real_inner_self_eq_norm_sq ((v t) p))
    have hcell {p : Vec l} (hp : p ∈ S) :
        weightedJetComponent A u t p =
          Real.sqrt (D p) • linkFrameJet x u.val j.val a p := by
      change S.indicator (fun q =>
        Real.sqrt (D q) • linkFrameJet x u.val j.val a q) p = _
      exact Set.indicator_of_mem hp _
    have hWeight (p : Vec l) :
        ENNReal.ofReal (‖weightedJetComponent A u t p‖ ^ 2) =
          S.indicator (fun q => f q * G (x q)) p := by
      by_cases hp : p ∈ S
      · rw [hcell hp, Set.indicator_of_mem hp, ← hchart i p (hsub hp)]
        have hDp : 0 ≤ D p := Real.sqrt_nonneg _
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg (D p)),
          mul_pow, Real.sq_sqrt hDp, ENNReal.ofReal_mul hDp]
      · change ENNReal.ofReal
          (‖S.indicator (fun q =>
            Real.sqrt (D q) • linkFrameJet x u.val j.val a q) p‖ ^ 2) = _
        simp only [Set.indicator_of_notMem hp, norm_zero, zero_pow (by decide : 2 ≠ 0),
          ENNReal.ofReal_zero]
    have hDensity :
        (∫⁻ p, G (x p) ∂(ρ.withDensity f)) = ∫⁻ p, f p * G (x p) ∂ρ := by
      first
      | apply lintegral_withDensity_eq_lintegral_mul₀ <;> assumption
      | apply lintegral_withDensity_eq_lintegral_mul₀' <;> assumption
      | have heq : ρ.withDensity (hf.mk f) = ρ.withDensity f :=
          withDensity_congr_ae hf.ae_eq_mk.symm
        rw [← heq]
        have hGx'' : AEMeasurable (fun p : Vec l => G (x p)) (ρ.withDensity (hf.mk f)) :=
          heq.symm ▸ hGx'
        calc
          (∫⁻ p, G (x p) ∂(ρ.withDensity (hf.mk f))) =
              ∫⁻ p, hf.mk f p * G (x p) ∂ρ := by
            have hfm := hf.measurable_mk
            apply lintegral_withDensity_eq_lintegral_mul <;> assumption
          _ = _ := lintegral_congr_ae (hf.ae_eq_mk.symm.mono fun p hp =>
            congrArg (fun w => w * G (x p)) hp)
    change ENNReal.ofReal (‖v t‖ ^ 2) =
      ∫⁻ θ, G θ ∂Measure.map (fun p : Vec l => x p) (ρ.withDensity f)
    calc
      ENNReal.ofReal (‖v t‖ ^ 2) = ∫⁻ p, ENNReal.ofReal (‖(v t) p‖ ^ 2) ∂μ := by
        rw [hReal]
        exact ofReal_integral_eq_lintegral_ofReal hInt
          (Filter.Eventually.of_forall fun p => sq_nonneg ‖(v t) p‖)
      _ = ∫⁻ p, ENNReal.ofReal (‖weightedJetComponent A u t p‖ ^ 2) ∂μ :=
        lintegral_congr_ae ((hv t).mono fun p hp =>
          congrArg (fun z : Vec d => ENNReal.ofReal (‖z‖ ^ 2)) hp)
      _ = ∫⁻ p, S.indicator (fun q => f q * G (x q)) p ∂μ := lintegral_congr hWeight
      _ = ∫⁻ p, f p * G (x p) ∂ρ := lintegral_indicator hS (fun p => f p * G (x p))
      _ = ∫⁻ p, G (x p) ∂(ρ.withDensity f) := hDensity.symm
      _ = _ := (lintegral_map' hG.aemeasurable hx').symm
  have hsum (I : Finset (Fin A.count)) :
      (∫⁻ θ, G θ ∂(∑ i ∈ I, ν i)) = ∑ i ∈ I, ∫⁻ θ, G θ ∂ν i := by
    induction I using Finset.induction_on with
    | empty => simp only [Finset.sum_empty, lintegral_zero_measure]
    | insert i I hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, lintegral_add_measure, ih]
  change (∑ i : Fin A.count, ENNReal.ofReal (‖v ⟨j, (i, a)⟩‖ ^ 2)) =
    ∫⁻ θ, G θ ∂(∑ i : Fin A.count, ν i)
  rw [hsum Finset.univ]
  exact Finset.sum_congr rfl fun i _ => hnorm i

end

end Schauder
