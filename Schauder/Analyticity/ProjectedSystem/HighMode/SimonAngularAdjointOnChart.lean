import Schauder.Analyticity.ProjectedSystem.HighMode.SimonChartAngularAdjoint
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Schauder.Geometry.Link.Spectral.LinkExceptionalTranslations
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTest
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Identification of the continuous angular adjoint on each open chart core -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter MeasureTheory Metric Module Set
open scoped BesselPotentialSpace ContDiff InnerProductSpace Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The continuous adjoint of a chart flux is the normal projection of the
negative coordinate divergence divided by the chart volume density. -/
theorem normalAdjoint_eq_chartDivergence (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {s : ℝ}
    (hs : finrank ℝ (Vec l) < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ (Vec l) < 2 * (s + 1)) (h₁ : 0 ≤ s + 1)
    (W : SmoothNormalSection A → Γ → ℝ)
    (F : Fin D.count → Fin d → Fin l → H^{s + 1}(Vec l))
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        ∑ b, ∑ a, fderiv ℝ (fun y => (u.val (A.param (D.index j) y)).val b) x
          (EuclideanSpace.single a 1) * (chartBesselPointEvalL hs' h₁ x (F j b a)).re)
    (adj : C(Γ, Vec d)) (hN : ∀ θ, adj θ ∈ sphericalNormalFiber Γ θ)
    (hAdj : ∀ u : SmoothNormalSection A,
      (∫ θ, ⟪adj θ, (u.val θ).val⟫_ℝ ∂A.riemannianVolume) = ∫ θ, W u θ ∂A.riemannianVolume)
    (i : Fin D.count) {x : Vec l} (hx : x ∈ ball (D.center i) (D.radius i)) :
    let μ := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
    let divF : Vec d := ∑ b, (chartBesselPointEvalL hs h₀ x
      (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (F i b))).re •
        EuclideanSpace.single b 1
    adj (A.param (D.index i) x) =
      -(μ⁻¹ • (sphericalNormalFiber Γ (A.param (D.index i) x)).starProjection divF) := by
  classical
  let U := ball (D.center i) (D.radius i)
  let e := A.param (D.index i)
  let μ (y : Vec l) := Real.sqrt (linkChartMetric e y).det
  let N (y : Vec l) := (sphericalNormalFiber Γ (e y)).starProjection
  let p (b : Fin d) (y : Vec l) := (chartBesselPointEvalL hs h₀ y
    (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (F i b))).re
  let q (y : Vec l) : Vec d := ∑ b, p b y • EuclideanSpace.single b 1
  have hUs (j : Fin D.count) : ball (D.center j) (D.radius j) ⊆ (A.param (D.index j)).source :=
    ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D j)
  have hμc : ContinuousOn μ U := (A.continuousOn_chartDensity _).mono (hUs i)
  have hμpos (y : Vec l) (hy : y ∈ U) : 0 < μ y :=
    Real.sqrt_pos.mpr (A.posDef_chartMetric (hUs i hy)).det_pos
  have hp (b : Fin d) : Continuous (p b) :=
    Complex.continuous_re.comp (chartBesselContinuousRep hs h₀ _).continuous
  have hqc : Continuous q :=
    continuous_finsetSum _ fun b _ => (hp b).smul continuous_const
  let Z (y : Vec l) := μ y • adj (e y) + N y (q y)
  have hz (a : Vec d) : ⟪Z x, a⟫_ℝ = 0 := by
    let r (y : Vec l) := ⟪Z y, a⟫_ℝ
    let T := linkTranslationSection A hsphere a
    let t (y : Vec l) := (T.val (e y)).val
    have ht (m : ℕ) : ContDiffOn ℝ m t e.source := T.property (D.index i) m
    have htc : ContinuousOn t U := ((ht 0).continuousOn).mono (hUs i)
    have hrw (y : Vec l) : r y = μ y * ⟪adj (e y), a⟫_ℝ + ⟪q y, t y⟫_ℝ := by
      change ⟪μ y • adj (e y) + N y (q y), a⟫_ℝ = _
      rw [inner_add_left, real_inner_smul_left, Submodule.inner_starProjection_left_eq_right]
      rfl
    have hrc : ContinuousOn r U := by
      apply ((hμc.mul ((adj.continuous.comp_continuousOn
        (e.continuousOn.mono (hUs i))).inner (continuousOn_const (c := a)))).add
          (hqc.continuousOn.inner htc)).congr
      exact fun y _ => hrw y
    have hre : ∀ᵐ y ∂(volume : Measure (Vec l)), y ∈ U → r y = 0 := by
      apply isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero
        (hrc.locallyIntegrableOn measurableSet_ball)
      intro g hg hgc hgs
      let gvec (y : Vec l) := g y • a
      have hgvec : tsupport gvec ⊆ tsupport g := tsupport_smul_subset_left g (fun _ => a)
      have hgcvec : HasCompactSupport gvec :=
        hgc.of_isClosed_subset (isClosed_tsupport _) hgvec
      obtain ⟨u, hUeq, hUz⟩ := A.exists_smoothNormalSection_chart_test hsphere (D.index i)
        gvec (hg.smul contDiff_const) hgcvec (hgvec.trans (hgs.trans (hUs i)))
      have hu (y : Vec l) (hy : y ∈ U) : (u.val (e y)).val = g y • t y := by
        rw [hUeq y (hUs i hy)]
        exact (N y).map_smul (g y) a
      have hK : IsClosed (e '' tsupport gvec) := (hgcvec.image_of_continuousOn
        (e.continuousOn.mono (hgvec.trans (hgs.trans (hUs i))))).isClosed
      let φ (b : Fin d) := U.indicator (fun y => g y * t y b)
      have hφs (b : Fin d) : tsupport (φ b) ⊆ tsupport g := by
        apply closure_minimal _ (isClosed_tsupport g)
        intro y hy
        apply subset_tsupport g
        intro hg0
        by_cases hyU : y ∈ U
        · exact hy (by simp only [φ, indicator_of_mem hyU, hg0, zero_mul])
        · exact hy (indicator_of_notMem hyU _)
      have hφc (b : Fin d) : HasCompactSupport (φ b) :=
        hgc.of_isClosed_subset (isClosed_tsupport _) (hφs b)
      have hφeq (b : Fin d) (y : Vec l) (hy : y ∈ U) :
          φ b y = (u.val (e y)).val b := by
        rw [hu y hy, show φ b y = g y * t y b from indicator_of_mem hy _]
        rfl
      have hφsm (b : Fin d) : ContDiff ℝ ∞ (φ b) := by
        apply contDiff_iff_contDiffAt.mpr
        intro y
        by_cases hy : y ∈ U
        · have htb : ContDiffAt ℝ ∞ (fun y => t y b) y :=
            ((EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).contDiff.comp_contDiffOn
              (contDiffOn_infty.mpr ht)).contDiffAt (e.open_source.mem_nhds (hUs i hy))
          have hn : ∀ᶠ z in 𝓝 y, z ∈ U := isOpen_ball.mem_nhds hy
          exact ((hg.contDiffAt).mul htb).congr_of_eventuallyEq
            (hn.mono fun z hz => indicator_of_mem hz _)
        · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
            (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hgs (hφs b h))))
      have hoff (θ : Γ) (hθ : θ ∉ e '' U) : W u θ = 0 := by
        obtain ⟨j, y, hy, rfl⟩ := D.covers θ
        let e' := A.param (D.index j)
        have hcompl : e' y ∈ (e '' tsupport gvec)ᶜ := fun h =>
          hθ (image_mono (hgvec.trans hgs) h)
        have hn := e'.continuousAt (hUs j hy) (hK.isOpen_compl.mem_nhds hcompl)
        have hd (b : Fin d) : fderiv ℝ (fun z => (u.val (e' z)).val b) y = 0 := by
          have hz : (fun z => (u.val (e' z)).val b) =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            filter_upwards [hn] with z hz
            rw [hUz (e' z) hz]
            rfl
          exact hz.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        have H := hW u j y hy
        change _ = ∑ b, ∑ a', fderiv ℝ (fun z => (u.val (e' z)).val b) y
          (EuclideanSpace.single a' 1) * (chartBesselPointEvalL hs' h₁ y (F j b a')).re at H
        simp only [hd, zero_apply, zero_mul, Finset.sum_const_zero] at H
        exact (mul_eq_zero.mp H).resolve_left
          (Real.sqrt_pos.mpr (A.posDef_chartMetric (hUs j hy)).det_pos).ne'
      have hOffAdj (θ : Γ) (hθ : θ ∉ e '' U) : ⟪adj θ, (u.val θ).val⟫_ℝ = 0 := by
        rw [hUz θ (fun h => hθ (image_mono (hgvec.trans hgs) h)), inner_zero_right]
      have hchart := hAdj u
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hOffAdj,
        ← setIntegral_eq_integral_of_forall_compl_eq_zero hoff,
        A.setIntegral_riemannianVolume_param_image measurableSet_ball (hUs i),
        A.setIntegral_riemannianVolume_param_image measurableSet_ball (hUs i)] at hchart
      let f (b : Fin d) (y : Vec l) := ∑ a',
        fderiv ℝ (φ b) y (EuclideanSpace.single a' 1) *
          (chartBesselPointEvalL hs' h₁ y (F i b a')).re
      have hf (b : Fin d) : IntegrableOn (f b) U := by
        have hc : Continuous (f b) := continuous_finsetSum _ fun j _ =>
          (((hφsm b).continuous_fderiv (by simp)).clm_apply continuous_const).mul
            (Complex.continuous_re.comp (chartBesselContinuousRep hs' h₁ _).continuous)
        exact (hc.continuousOn.integrableOn_compact
          (isCompact_closedBall (D.center i) (D.radius i))).mono_set ball_subset_closedBall
      have hflux : (∫ y in U, μ y * W u (e y)) = ∑ b, ∫ y in U, f b y := by
        rw [← integral_finsetSum _ (fun b _ => hf b)]
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        have hn : ∀ᶠ z in 𝓝 y, z ∈ U := isOpen_ball.mem_nhds hy
        calc
          μ y * W u (e y) =
              ∑ b, ∑ a', fderiv ℝ (fun z => (u.val (e z)).val b) y
                (EuclideanSpace.single a' 1) * (chartBesselPointEvalL hs' h₁ y (F i b a')).re :=
            hW u i y hy
          _ = ∑ b, f b y := Finset.sum_congr rfl fun b _ => by
            have he : φ b =ᶠ[𝓝 y] (fun z => (u.val (e z)).val b) :=
              hn.mono fun z hz => hφeq b z hz
            simp only [f, he.fderiv_eq]
      have hip (b : Fin d) : (∫ y in U, f b y) = -(∫ y in U, φ b y * p b y) := by
        have h := integral_mul_chartBesselPointEvalL_divergence_eq_neg_sum_of_tsupport_subset
          hs h₀ hs' h₁ (fun j => EuclideanSpace.single j 1) (F i b)
          (fun _ _ _ => rfl) (hφsm b) (hφc b) ((hφs b).trans hgs)
        exact neg_eq_iff_eq_neg.mp h.symm
      have hφp (b : Fin d) : IntegrableOn (fun y => φ b y * p b y) U :=
        (((hφsm b).continuous.mul (hp b)).integrable_of_hasCompactSupport
          ((hφc b).mul_right (f' := p b))).integrableOn
      have hdiv : (∫ y in U, g y * ⟪q y, t y⟫_ℝ) = ∑ b, ∫ y in U, φ b y * p b y := by
        rw [← integral_finsetSum _ (fun b _ => hφp b)]
        apply setIntegral_congr_fun measurableSet_ball
        intro y hy
        change g y * ⟪q y, t y⟫_ℝ = ∑ b, φ b y * p b y
        simp only [q, sum_inner, real_inner_smul_left, EuclideanSpace.inner_single_left,
          map_one, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [show φ b y = g y * t y b from indicator_of_mem hy _]
        ring
      have hJ : (∫ y in U, g y * (μ y * ⟪adj (e y), a⟫_ℝ)) =
          -(∫ y in U, g y * ⟪q y, t y⟫_ℝ) := by
        change (∫ y in U, μ y * ⟪adj (e y), (u.val (e y)).val⟫_ℝ) =
          (∫ y in U, μ y * W u (e y)) at hchart
        rw [hflux] at hchart
        simp only [hip, Finset.sum_neg_distrib] at hchart
        rw [hdiv]
        have hag (y : Vec l) (hy : y ∈ U) : g y * (μ y * ⟪adj (e y), a⟫_ℝ) =
            μ y * ⟪adj (e y), (u.val (e y)).val⟫_ℝ := by
          rw [hu y hy, real_inner_smul_right, ← mul_assoc, mul_comm (g y) (μ y), mul_assoc]
          change _ = μ y * (g y *
            ⟪adj (e y), (sphericalNormalFiber Γ (e y)).starProjection a⟫_ℝ)
          rw [← Submodule.inner_starProjection_left_eq_right,
            Submodule.starProjection_eq_self_iff.mpr (hN (e y))]
        exact (setIntegral_congr_fun measurableSet_ball hag).trans hchart
      have hI {v : Vec l → ℝ} (hv : ContinuousOn v U) : IntegrableOn (fun y => g y * v y) U := by
        have hsc : tsupport (fun y => g y * v y) ⊆ tsupport g := tsupport_mul_subset_left
        have hc := (hg.continuous.continuousOn.mul hv).mono hgs
        exact ((integrableOn_iff_integrable_of_support_subset ((subset_tsupport _).trans hsc)).mp
          (hc.integrableOn_compact hgc)).integrableOn
      have hA : IntegrableOn (fun y => g y * (μ y * ⟪adj (e y), a⟫_ℝ)) U :=
        hI (hμc.mul ((adj.continuous.comp_continuousOn
          (e.continuousOn.mono (hUs i))).inner (continuousOn_const (c := a))))
      have hB := hI (hqc.continuousOn.inner htc)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := U) (fun y hy => by
        rw [image_eq_zero_of_notMem_tsupport (fun h => hy (hgs h)), zero_smul])]
      simp_rw [hrw, smul_eq_mul, mul_add]
      calc
        (∫ y in U, g y * (μ y * ⟪adj (e y), a⟫_ℝ) + g y * ⟪q y, t y⟫_ℝ) =
            (∫ y in U, g y * (μ y * ⟪adj (e y), a⟫_ℝ)) +
              (∫ y in U, g y * ⟪q y, t y⟫_ℝ) := integral_add hA hB
        _ = 0 := by rw [hJ, neg_add_cancel]
    have hae : r =ᵐ[volume.restrict U] (0 : Vec l → ℝ) :=
      (ae_restrict_iff' measurableSet_ball).mpr hre
    exact Measure.eqOn_open_of_ae_eq hae isOpen_ball hrc continuousOn_const hx
  have hzero : Z x = 0 := by
    have h := hz (Z x)
    rw [real_inner_self_eq_norm_sq] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
  have hμne := (hμpos x hx).ne'
  have ha : μ x • adj (e x) = -(N x (q x)) := eq_neg_of_add_eq_zero_left hzero
  change adj (e x) = -((μ x)⁻¹ • N x (q x))
  rw [← smul_neg, ← ha, inv_smul_smul₀ hμne]

end
end Schauder.Analyticity
