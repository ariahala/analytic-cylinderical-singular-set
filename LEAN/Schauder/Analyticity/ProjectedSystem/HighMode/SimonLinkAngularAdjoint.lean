import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderApproximationCover
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonPrecompactAngularVolume
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonChartAngularAdjoint
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularAdjointPairing
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularAdjointJetRegularity

/-! # Localization of the normal angular adjoint on the compact link -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Module Set
open scoped BigOperators BesselPotentialSpace ContDiff Manifold Topology

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

namespace AnnularChartCover

variable (D : AnnularChartCover A)

/-- Smooth weights used to express the angular adjoint in the open chart cores. -/
def angularAdjointPartition :
    letI := A.chartedSpace
    SmoothPartitionOfUnity (Fin D.count) (𝓘(ℝ, Vec l)) Γ (univ : Set Γ) :=
  D.exists_holderApproximationCover.choose

theorem angularAdjointPartition_subordinate :
    letI := A.chartedSpace
    D.angularAdjointPartition.IsSubordinate
      (fun j => A.param (D.index j) '' ball (D.center j) (D.radius j)) :=
  D.exists_holderApproximationCover.choose_spec.choose_spec.1

theorem sum_angularAdjointPartition (θ : Γ) : ∑ j, D.angularAdjointPartition j θ = 1 :=
  D.exists_holderApproximationCover.choose_spec.choose_spec.2.1 θ

/-- A normal test multiplied by one partition weight. -/
def localizedAngularTest (j : Fin D.count) (u : SmoothNormalSection A) : SmoothNormalSection A := by
  letI := A.chartedSpace
  letI := A.isManifold
  refine ⟨fun θ => D.angularAdjointPartition j θ • u.val θ, ?_⟩
  intro i m
  have hWeight : ContDiffOn ℝ m (fun x => D.angularAdjointPartition j (A.param i x)) (A.param i).source := by
    intro x hx
    have h := (D.angularAdjointPartition j).contMDiff.contMDiffAt.comp x (A.contMDiffAt_param hx)
    exact ((contDiffAt_infty.mp h.contDiffAt) m).contDiffWithinAt
  exact hWeight.smul (u.property i m)

theorem sum_localizedAngularTest (u : SmoothNormalSection A) (θ : Γ) :
    ∑ j, ((D.localizedAngularTest j u).val θ).val = (u.val θ).val := by
  change ∑ j, D.angularAdjointPartition j θ • (u.val θ).val = _
  rw [← Finset.sum_smul, D.sum_angularAdjointPartition, one_smul]

private theorem core_subset_source (j : Fin D.count) :
    ball (D.center j) (D.radius j) ⊆ (A.param (D.index j)).source :=
  ball_subset_closedBall.trans (closedBall_subset_simonAngularSource D j)

private theorem testCoord_smooth (u : SmoothNormalSection A) (i : Fin A.count) (b : Fin d) :
    ContDiffOn ℝ ∞ (fun x => (u.val (A.param i x)).val b) (A.param i).source := by
  exact (EuclideanSpace.proj b : Vec d →L[ℝ] ℝ).contDiff.comp_contDiffOn
    (contDiffOn_infty.mpr (u.property i))

/-- Each localized normal test has a compactly supported smooth representative
in the open coordinate ball, with the same germ throughout that ball. -/
theorem exists_localizedAngularTest_coord (j : Fin D.count) (u : SmoothNormalSection A) (b : Fin d) :
    ∃ φ : Vec l → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      tsupport φ ⊆ ball (D.center j) (D.radius j) ∧
      ∀ x ∈ ball (D.center j) (D.radius j), φ =ᶠ[𝓝 x]
        fun y => ((D.localizedAngularTest j u).val (A.param (D.index j) y)).val b := by
  classical
  let _ := A.chartedSpace
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let e := A.param (D.index j)
  let U := ball (D.center j) (D.radius j)
  let ρ : Γ → ℝ := D.angularAdjointPartition j
  let t := fun x => ((D.localizedAngularTest j u).val (e x)).val b
  let φ := U.indicator t
  let K := e.symm '' tsupport ρ
  have hs : tsupport ρ ⊆ e '' U := D.angularAdjointPartition_subordinate j
  have hU : U ⊆ e.source := D.core_subset_source j
  have hT : tsupport ρ ⊆ e.target := hs.trans (image_subset_iff.mpr fun x hx => e.map_source (hU hx))
  have hK : IsCompact K := (isClosed_tsupport ρ).isCompact.image_of_continuousOn (e.symm.continuousOn.mono hT)
  have hKU : K ⊆ U := by
    rintro _ ⟨θ,hθ,rfl⟩
    obtain ⟨y,hy,rfl⟩ := hs hθ
    rwa [e.left_inv (hU hy)]
  have hsup : tsupport φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_cases hxU : x ∈ U
    · have hρ : ρ (e x) ≠ 0 := by
        intro h
        apply hx
        simp only [φ, indicator_of_mem hxU, t]
        change (ρ (e x) • (u.val (e x)).val) b = 0
        rw [h, zero_smul]; rfl
      exact ⟨e x, subset_tsupport ρ hρ, e.left_inv (hU hxU)⟩
    · exact (hx (indicator_of_notMem hxU t)).elim
  have hg (x : Vec l) (hx : x ∈ U) : φ =ᶠ[𝓝 x] t :=
    by filter_upwards [isOpen_ball.mem_nhds hx] with y hy using indicator_of_mem hy t
  refine ⟨φ, contDiff_iff_contDiffAt.mpr ?_, hK.of_isClosed_subset (isClosed_tsupport _) hsup,
    hsup.trans hKU, hg⟩
  intro x
  by_cases hx : x ∈ U
  · exact ((testCoord_smooth (D.localizedAngularTest j u) (D.index j) b).contDiffAt
      (e.open_source.mem_nhds (hU hx))).congr_of_eventuallyEq (hg x hx)
  · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hKU (hsup h))))

/-- Euclidean density of the angular flux paired with a normal test. The
flux includes the coordinate volume density and the normal projection. -/
def chartAngularTestPairing (i : Fin A.count) (F : Fin d → Fin l → Vec l → ℝ)
    (u : SmoothNormalSection A) (x : Vec l) : ℝ :=
  ∑ b, ∑ a, fderiv ℝ (fun y => (u.val (A.param i y)).val b) x
    (EuclideanSpace.single a 1) * F b a x

private theorem continuousOn_chartAngularTestPairing (j : Fin D.count)
    (F : Fin d → Fin l → Vec l → ℝ)
    (hF : ∀ b a, ContinuousOn (F b a) (ball (D.center j) (D.radius j)))
    (u : SmoothNormalSection A) :
    ContinuousOn (chartAngularTestPairing (D.index j) F u) (ball (D.center j) (D.radius j)) := by
  apply continuousOn_finsetSum
  intro b _
  apply continuousOn_finsetSum
  intro a _
  exact ((((testCoord_smooth u (D.index j) b).continuousOn_fderiv_of_isOpen
    (A.param (D.index j)).open_source (by simp)).clm_apply continuousOn_const).mono
      (D.core_subset_source j)).mul (hF b a)

/-- In one fixed coordinate frame the derivatives of all localized tests
sum to the original derivative, including all terms differentiating cutoffs. -/
theorem sum_localized_chartAngularTestPairing (i : Fin A.count) (F : Fin d → Fin l → Vec l → ℝ)
    (u : SmoothNormalSection A) {x : Vec l} (hx : x ∈ (A.param i).source) :
    ∑ j, chartAngularTestPairing i F (D.localizedAngularTest j u) x =
      chartAngularTestPairing i F u x := by
  classical
  have hsum (b : Fin d) : (fun y => (u.val (A.param i y)).val b) =
      fun y => ∑ j, ((D.localizedAngularTest j u).val (A.param i y)).val b := by
    funext y
    exact (congrArg (EuclideanSpace.proj b) (D.sum_localizedAngularTest u (A.param i y))).symm.trans
      (map_sum (EuclideanSpace.proj b) _ _)
  have hd (b : Fin d) (j : Fin D.count) : DifferentiableAt ℝ
      (fun y => ((D.localizedAngularTest j u).val (A.param i y)).val b) x :=
    ((testCoord_smooth _ i b).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by simp)
  unfold chartAngularTestPairing
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm, hsum b, fderiv_fun_sum (fun j _ => hd b j)]
  apply Finset.sum_congr rfl
  intro a _
  rw [sum_apply, Finset.sum_mul]

private theorem continuous_of_core_pullback (f : Γ → ℝ)
    (hf : ∀ j, ContinuousOn (fun x => f (A.param (D.index j) x))
      (ball (D.center j) (D.radius j))) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro θ
  obtain ⟨j,x,hx,rfl⟩ := D.covers θ
  let e := A.param (D.index j)
  have ht := e.map_source (D.core_subset_source j hx)
  have hc : ContinuousAt (fun z => f (e z)) (e.symm (e x)) := by
    rw [e.left_inv (D.core_subset_source j hx)]
    exact (hf j).continuousAt (isOpen_ball.mem_nhds hx)
  apply (hc.comp (e.symm.continuousOn.continuousAt (e.open_target.mem_nhds ht))).congr
  filter_upwards [e.open_target.mem_nhds ht] with y hy using congrArg f (e.right_inv hy)

open private LinkAtlas.isFiniteMeasure_riemannianVolume from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- Localize a global angular functional with its actual coordinate densities.
The open cores can overlap. Derivatives of the partition cancel before the
chart integrals are taken. -/
theorem integral_angularPairing_eq_sum_localized (W : SmoothNormalSection A → Γ → ℝ)
    (F : Fin D.count → Fin d → Fin l → Vec l → ℝ)
    (hF : ∀ j b a, ContinuousOn (F j b a) (ball (D.center j) (D.radius j)))
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        chartAngularTestPairing (D.index j) (F j) u x)
    (u : SmoothNormalSection A) :
    (∫ θ, W u θ ∂A.riemannianVolume) = ∑ j, ∫ x in ball (D.center j) (D.radius j),
      chartAngularTestPairing (D.index j) (F j) (D.localizedAngularTest j u) x := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : IsFiniteMeasure A.riemannianVolume := LinkAtlas.isFiniteMeasure_riemannianVolume A
  have hcont (w : SmoothNormalSection A) : Continuous (W w) := by
    apply D.continuous_of_core_pullback
    intro j
    let m := fun x => Real.sqrt (linkChartMetric (A.param (D.index j)) x).det
    have hm (x) (hx : x ∈ ball (D.center j) (D.radius j)) : m x ≠ 0 :=
      (Real.sqrt_pos.mpr (A.posDef_chartMetric (D.core_subset_source j hx)).det_pos).ne'
    apply ((D.continuousOn_chartAngularTestPairing j _ (hF j) w).div
      ((A.continuousOn_chartDensity _).mono (D.core_subset_source j)) hm).congr
    intro x hx
    exact (eq_div_iff (hm x hx)).mpr ((mul_comm _ _).trans (hW w j x hx))
  have hsum (θ : Γ) : W u θ = ∑ j, W (D.localizedAngularTest j u) θ := by
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    apply mul_left_cancel₀ (Real.sqrt_pos.mpr (A.posDef_chartMetric (D.core_subset_source i hx)).det_pos).ne'
    rw [Finset.mul_sum, hW u i x hx]
    simp_rw [hW _ i x hx]
    exact (D.sum_localized_chartAngularTestPairing _ _ u (D.core_subset_source i hx)).symm
  have hz (j : Fin D.count) (θ : Γ)
      (hθ : θ ∉ A.param (D.index j) '' ball (D.center j) (D.radius j)) :
      W (D.localizedAngularTest j u) θ = 0 := by
    obtain ⟨i,x,hx,rfl⟩ := D.covers θ
    let e := A.param (D.index i)
    have hx' := D.core_subset_source i hx
    have hρ : (fun θ => D.angularAdjointPartition j θ) =ᶠ[𝓝 (e x)] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (fun h => hθ (D.angularAdjointPartition_subordinate j h))
    have hcomp := hρ.comp_tendsto (e.continuousOn.continuousAt (e.open_source.mem_nhds hx'))
    have hd (b : Fin d) : fderiv ℝ (fun y => ((D.localizedAngularTest j u).val (e y)).val b) x = 0 := by
      have hg : (fun y => ((D.localizedAngularTest j u).val (e y)).val b) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [hcomp] with y hy
        change D.angularAdjointPartition j (e y) = 0 at hy
        change (D.angularAdjointPartition j (e y) • (u.val (e y)).val) b = 0
        rw [hy, zero_smul]; rfl
      exact hg.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
    have H := hW (D.localizedAngularTest j u) i x hx
    unfold chartAngularTestPairing at H
    change _ = ∑ b, ∑ a, fderiv ℝ (fun y => ((D.localizedAngularTest j u).val (e y)).val b) x _ * _ at H
    simp only [hd, zero_apply, zero_mul, Finset.sum_const_zero] at H
    exact (mul_eq_zero.mp H).resolve_left (Real.sqrt_pos.mpr (A.posDef_chartMetric hx').det_pos).ne'
  rw [integral_congr_ae (Eventually.of_forall hsum), integral_finsetSum _ (fun j _ =>
    (hcont (D.localizedAngularTest j u)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  apply Finset.sum_congr rfl
  intro j _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (hz j),
    A.setIntegral_riemannianVolume_param_image measurableSet_ball (D.core_subset_source j)]
  exact setIntegral_congr_fun measurableSet_ball (hW _ j)

/-- The Riemannian normal-test pairing equals the negative divergence paired
with test values in the open chart cores. The cutoffs on the right occur
without derivatives. -/
theorem integral_angularPairing_eq_neg_sum_divergenceLp {s : ℝ}
    (h₀ : 0 ≤ s)
    (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (W : SmoothNormalSection A → Γ → ℝ)
    (f : Fin D.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        chartAngularTestPairing (D.index j)
          (fun b a y => (chartBesselPointEvalL hs' h₁ y (f j b a)).re) u x)
    (u : SmoothNormalSection A) :
    (∫ θ, W u θ ∂A.riemannianVolume) = -(∑ j, ∑ b, ∫ x in ball (D.center j) (D.radius j),
      D.angularAdjointPartition j (A.param (D.index j) x) *
        (u.val (A.param (D.index j) x)).val b *
        (BesselPotentialSpace.inclusionLp h₀
          (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b)) x).re) := by
  classical
  let F j b a (x : Vec l) := (chartBesselPointEvalL hs' h₁ x (f j b a)).re
  have hF (j b a) : Continuous (F j b a) :=
    Complex.continuous_re.comp (chartBesselContinuousRep hs' h₁ (f j b a)).continuous
  rw [D.integral_angularPairing_eq_sum_localized W F (fun j b a => (hF j b a).continuousOn) hW u,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let U := ball (D.center j) (D.radius j)
  let e := A.param (D.index j)
  let w := D.localizedAngularTest j u
  choose φ hφ hc hsupp hg using fun b => D.exists_localizedAngularTest_coord j u b
  let g b (x : Vec l) := ∑ a, fderiv ℝ (φ b) x (EuclideanSpace.single a 1) * F j b a x
  have hgc (b : Fin d) : Continuous (g b) := by
    apply continuous_finsetSum
    intro a _
    exact (((hφ b).continuous_fderiv (by simp)).clm_apply continuous_const).mul (hF j b a)
  have hi (b : Fin d) : IntegrableOn (g b) U := ((hgc b).continuousOn.integrableOn_compact
    (isCompact_closedBall (D.center j) (D.radius j))).mono_set ball_subset_closedBall
  have hr : (∫ x in U, chartAngularTestPairing (D.index j) (F j) w x) =
      ∑ b, ∫ x in U, g b x := by
    rw [← integral_finsetSum _ (fun b _ => hi b)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    apply Finset.sum_congr rfl
    intro b _
    change (∑ a, fderiv ℝ (fun y => (w.val (e y)).val b) x _ * _) = _
    rw [← (hg b x hx).fderiv_eq]
  rw [hr, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro b _
  have h := integral_mul_chartBesselDivergence_eq_neg_sum_of_tsupport_subset
    h₀ hs' h₁ (fun a => EuclideanSpace.single a 1) (f j b) (Ω := U) (flux := F j b)
    (fun _ _ _ => rfl) (hφ b) (hc b) (hsupp b)
  have hneg := congrArg Neg.neg h
  rw [neg_neg] at hneg
  refine hneg.symm.trans (congrArg Neg.neg ?_)
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  exact congrArg (· * (BesselPotentialSpace.inclusionLp h₀
    (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b)) x).re)
      (hg b x hx).self_of_nhds

/-- The pointwise representative version at orders admitting continuous evaluation. -/
theorem integral_angularPairing_eq_neg_sum_divergence {s : ℝ}
    (hs : finrank ℝ (Vec l) < 2 * s) (h₀ : 0 ≤ s)
    (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (W : SmoothNormalSection A → Γ → ℝ)
    (f : Fin D.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hW : ∀ u j x, x ∈ ball (D.center j) (D.radius j) →
      Real.sqrt (linkChartMetric (A.param (D.index j)) x).det * W u (A.param (D.index j) x) =
        chartAngularTestPairing (D.index j)
          (fun b a y => (chartBesselPointEvalL hs' h₁ y (f j b a)).re) u x)
    (u : SmoothNormalSection A) :
    (∫ θ, W u θ ∂A.riemannianVolume) = -(∑ j, ∑ b, ∫ x in ball (D.center j) (D.radius j),
      D.angularAdjointPartition j (A.param (D.index j) x) *
        (u.val (A.param (D.index j) x)).val b *
        (chartBesselPointEvalL hs h₀ x
          (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b))).re) := by
  rw [D.integral_angularPairing_eq_neg_sum_divergenceLp h₀ hs' h₁ W f hW u]
  apply congrArg Neg.neg
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (ae_chartBesselContinuousRep hs h₀
    (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b)))] with x hx
  exact congrArg (fun z : ℂ => _ * z.re) hx

end AnnularChartCover

variable {n k : ℕ} [CompactSpace Γ] {chart : NormalizedLinkChart A k}
  {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {M : VarifoldMeasure (d+n)}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ} {U : Set ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

/-- The intrinsic angular pairing has the density supplied by the realized
physical jet on every open chart core, including overlaps. -/
theorem intrinsicHeightAngularPairing_chartDensity
    (E : P.EmbeddedRegularSlice D smallness distortion) (Dflux Dweak : AnnularChartCover A) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    (u : SmoothNormalSection A) (i : Fin Dflux.count) {x : Vec l} (hx : x ∈ ball (Dflux.center i) (Dflux.radius i)) :
    let j := Dflux.index i
    let Q (z : Vec l) := fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk j z)
      (P.realizedCovariantAreaFirstJet j p.val z)
    Real.sqrt (linkChartMetric (A.param j) x).det *
        P.intrinsicHeightAngularPairing Dweak hk u p.val (A.param j x) =
      AnnularChartCover.chartAngularTestPairing j (fun b a z => simonAngularFluxComponent A j z (Q z) a b) u x := by
  intro j Q
  have hx' := Dflux.core_subset_source i hx
  have hd := (E.contDiffAt_covariantAreaDensity_realized hk hU hm p (hb p) j hx').differentiableAt (by simp)
  rw [E.intrinsicHeightAngularPairing_param Dweak hk p hU hm hb u hx',
    E.normalHeightAngularPairing_eq_covector hk p hU hm (hb p) u j hx' hd,
    simonAngularFluxComponent_pairing]
  unfold AnnularChartCover.chartAngularTestPairing
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  let η := fun y => (u.val (A.param j y)).val
  have hη : DifferentiableAt ℝ η x :=
    ((u.property j 1).contDiffAt ((A.param j).open_source.mem_nhds hx')).differentiableAt (by decide)
  have hcoord : fderiv ℝ (fun y => (u.val (A.param j y)).val b) x =
      (EuclideanSpace.proj b).comp (fderiv ℝ η x) := by
    let L : Vec d →L[ℝ] ℝ := EuclideanSpace.proj b
    change fderiv ℝ (L ∘ η) x = L.comp (fderiv ℝ η x)
    exact (L.hasFDerivAt.comp x hη.hasFDerivAt).fderiv
  rw [hcoord]
  rfl

/-- The realized physical flux represented by the chart Sobolev fields
recovers the intrinsic angular test density on each core. -/
theorem intrinsicHeightAngularPairing_chartDensity_bessel
    (E : P.EmbeddedRegularSlice D smallness distortion) (Dflux Dweak : AnnularChartCover A) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    {s : ℝ} (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (f : Fin Dflux.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hrep : ∀ i b a x, x ∈ ball (Dflux.center i) (Dflux.radius i) →
      (chartBesselPointEvalL hs' h₁ x (f i b a)).re =
        simonAngularFluxComponent A (Dflux.index i) x
          (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (Dflux.index i) x)
            (P.realizedCovariantAreaFirstJet (Dflux.index i) p.val x)) a b)
    (u : SmoothNormalSection A) (i : Fin Dflux.count) (x : Vec l) (hx : x ∈ ball (Dflux.center i) (Dflux.radius i)) :
    Real.sqrt (linkChartMetric (A.param (Dflux.index i)) x).det *
        P.intrinsicHeightAngularPairing Dweak hk u p.val (A.param (Dflux.index i) x) =
      AnnularChartCover.chartAngularTestPairing (Dflux.index i)
        (fun b a y => (chartBesselPointEvalL hs' h₁ y (f i b a)).re) u x := by
  rw [E.intrinsicHeightAngularPairing_chartDensity Dflux Dweak hk p hU hm hb u i hx]
  simp only [AnnularChartCover.chartAngularTestPairing, hrep i _ _ x hx]

/-- Integration by parts on the compact link for the weak representative of the physical angular divergence. -/
theorem integral_intrinsicHeightAngularPairing_eq_neg_sum_divergenceLp
    (E : P.EmbeddedRegularSlice D smallness distortion) (Dflux Dweak : AnnularChartCover A) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    {s : ℝ} (h₀ : 0 ≤ s) (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (f : Fin Dflux.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hrep : ∀ i b a x, x ∈ ball (Dflux.center i) (Dflux.radius i) →
      (chartBesselPointEvalL hs' h₁ x (f i b a)).re =
        simonAngularFluxComponent A (Dflux.index i) x
          (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (Dflux.index i) x)
            (P.realizedCovariantAreaFirstJet (Dflux.index i) p.val x)) a b)
    (u : SmoothNormalSection A) :
    (∫ θ, P.intrinsicHeightAngularPairing Dweak hk u p.val θ ∂A.riemannianVolume) = -(∑ j, ∑ b, ∫ x in ball (Dflux.center j) (Dflux.radius j),
      Dflux.angularAdjointPartition j (A.param (Dflux.index j) x) *
        (u.val (A.param (Dflux.index j) x)).val b *
        (BesselPotentialSpace.inclusionLp h₀
          (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b)) x).re) :=
  Dflux.integral_angularPairing_eq_neg_sum_divergenceLp h₀ hs' h₁ _ f
    (E.intrinsicHeightAngularPairing_chartDensity_bessel Dflux Dweak hk p hU hm hb hs' h₁ f hrep) u

/-- Integration by parts on the compact link for the continuous representative of the physical angular divergence. -/
theorem integral_intrinsicHeightAngularPairing_eq_neg_sum_divergence
    (E : P.EmbeddedRegularSlice D smallness distortion) (Dflux Dweak : AnnularChartCover A) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    {s : ℝ} (hs : finrank ℝ (Vec l) < 2*s) (h₀ : 0 ≤ s) (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (f : Fin Dflux.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hrep : ∀ i b a x, x ∈ ball (Dflux.center i) (Dflux.radius i) →
      (chartBesselPointEvalL hs' h₁ x (f i b a)).re =
        simonAngularFluxComponent A (Dflux.index i) x
          (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (Dflux.index i) x)
            (P.realizedCovariantAreaFirstJet (Dflux.index i) p.val x)) a b)
    (u : SmoothNormalSection A) :
    (∫ θ, P.intrinsicHeightAngularPairing Dweak hk u p.val θ ∂A.riemannianVolume) = -(∑ j, ∑ b, ∫ x in ball (Dflux.center j) (Dflux.radius j),
      Dflux.angularAdjointPartition j (A.param (Dflux.index j) x) *
        (u.val (A.param (Dflux.index j) x)).val b *
        (chartBesselPointEvalL hs h₀ x
          (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b))).re) :=
  Dflux.integral_angularPairing_eq_neg_sum_divergence hs h₀ hs' h₁ _ f
    (E.intrinsicHeightAngularPairing_chartDensity_bessel Dflux Dweak hk p hU hm hb hs' h₁ f hrep) u

/-- The scaled high equation with the signed weak angular divergence and
the divided-height partial separated, tested on every smooth high section. -/
theorem scaled_intrinsicHighHeightEquation_divergenceLp
    (E : P.EmbeddedRegularSlice D smallness distortion) (Dflux : AnnularChartCover A)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    (p : SimonAnnularCenter n τ) (hU : IsOpen U)
    (hm : HasSimonGaugeModelGeometry A hsphere k n U v)
    (hb : ∀ c : SimonAnnularCenter n τ, (P.gauge c.val).2 ∈ U)
    {s : ℝ} (h₀ : 0 ≤ s) (hs' : finrank ℝ (Vec l) < 2 * (s+1)) (h₁ : 0 ≤ s+1)
    (f : Fin Dflux.count → Fin d → Fin l → H^{s+1}(Vec l))
    (hrep : ∀ i b a x, x ∈ ball (Dflux.center i) (Dflux.radius i) →
      (chartBesselPointEvalL hs' h₁ x (f i b a)).re =
        simonAngularFluxComponent A (Dflux.index i) x
          (fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk (Dflux.index i) x)
            (P.realizedCovariantAreaFirstJet (Dflux.index i) p.val x)) a b)
    (u : SmoothNormalSection A)
    (hu : is_high_link_section A k (smoothLinkSobolev A hsphere 0 u)) :
    let C := P.intrinsicNormalHeightCoefficient D hk u
    (l : ℝ) * C (0 : Fin (n+1)).succ p.val +
      p.val.1 * (∑ j : Fin (n+1), dirDeriv (coordDir n j) (C j.succ) p.val) -
      (∫ θ, P.intrinsicHeightValuePairing D hk u p.val θ ∂A.riemannianVolume) +
      (∑ j, ∑ b, ∫ x in ball (Dflux.center j) (Dflux.radius j),
        Dflux.angularAdjointPartition j (A.param (Dflux.index j) x) *
          (u.val (A.param (Dflux.index j) x)).val b *
          (BesselPotentialSpace.inclusionLp h₀
            (chartBesselDivergenceCLM (fun a => EuclideanSpace.single a 1) (f j b)) x).re) = 0 := by
  intro C
  have heq := E.scaled_intrinsicHighHeightEquation hM hk p hU hm hb u hu p
  change (l : ℝ) * C (0 : Fin (n+1)).succ p.val +
    p.val.1 * (∑ j : Fin (n+1), dirDeriv (coordDir n j) (C j.succ) p.val) =
      P.intrinsicNormalHeightCoefficient D hk u 0 p.val at heq
  rw [heq, E.intrinsicNormalHeightCoefficient_zero_eq_integral_value_add_angular hk p hU hm hb u,
    E.integral_intrinsicHeightAngularPairing_eq_neg_sum_divergenceLp Dflux D hk p hU hm hb
      h₀ hs' h₁ f hrep u]
  abel

end SimonPhysicalSlice.EmbeddedRegularSlice

end
end Schauder.Analyticity
