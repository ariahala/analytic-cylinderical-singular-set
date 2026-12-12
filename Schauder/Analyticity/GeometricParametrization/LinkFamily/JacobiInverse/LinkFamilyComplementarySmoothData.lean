import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryChartForcing
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementaryChartSobolevOrder
import Schauder.Geometry.Link.Jacobi.LinkTranslationChartGeometry

/-!
# Smooth data for the complementary link Jacobi inverse

For a smooth datum in the angular degree-one complement, the density-weighted
chart forcing has all local Sobolev orders. Bootstrapping the chart equation
and gluing its smooth representatives recovers a global smooth normal section
representing the weak inverse.
-/

namespace Schauder.Analyticity

open MeasureTheory Metric Set TauCeti TopologicalSpace
open scoped BigOperators ContDiff Distributions ENNReal InnerProductSpace SchwartzMap

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem contDiffOn_linkChartDensity (A : LinkAtlas l Γ) (i : Fin A.count) :
    ContDiffOn ℝ ∞ (fun p => Real.sqrt (linkChartMetric (A.param i) p).det)
      (A.param i).source := by
  rw [contDiffOn_infty]
  intro m p hp
  have hdet : ContDiffAt ℝ m (fun q => (linkChartMetric (A.param i) q).det) p := by
    simp only [Matrix.det_apply']
    refine ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun a _ => ?_)
    change ContDiffAt ℝ m (fun q =>
      ⟪linkChartVector (A.param i) (σ a) q, linkChartVector (A.param i) a q⟫_ℝ) p
    exact (A.contDiffAt_linkChartVector hp m (σ a)).inner ℝ (A.contDiffAt_linkChartVector hp m a)
  exact (hdet.sqrt (A.posDef_chartMetric hp).det_pos.ne').contDiffWithinAt

private theorem isLocallySobolevAt_of_smooth_linkChart_forcing
    (A : LinkAtlas l Γ) (i : Fin A.count) {Ω : Opens (Vec l)}
    (hsource : (Ω : Set (Vec l)) ⊆ (A.param i).source)
    (F : SmoothNormalSection A) (f : Vec l → Vec d)
    (hf : f =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (F.val (A.param i p)).val)
    {x : Vec l} (hx : x ∈ Ω) (s : ℝ) (j : Fin d) :
    (linkChartCoordDistribution Ω
      (fun p => Real.sqrt (linkChartMetric (A.param i) p).det • f p) j).IsLocallySobolevAt s x := by
  let ρ (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  let g (p : Vec l) := ρ p • (F.val (A.param i p)).val
  let coord : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hg : ContDiffOn ℝ ∞ g Ω :=
    ((contDiffOn_linkChartDensity A i).mono hsource).smul
      ((contDiffOn_infty.mpr (F.property i)).mono hsource)
  have heq : linkChartCoordDistribution Ω (fun p => ρ p • f p) j =
      Distribution.ofFun Ω (fun p => coord (g p)) volume ⊤ := by
    apply Distribution.ofFun_congr_ae
    filter_upwards [hf] with p hp
    exact congrArg (fun v => coord (ρ p • v)) hp
  change (linkChartCoordDistribution Ω (fun p => ρ p • f p) j).IsLocallySobolevAt s x
  rw [heq]
  exact Distribution.isLocallySobolevAt_ofFun (coord.contDiff.comp_contDiffOn hg) hx

private theorem exists_smooth_local_linkChart_representative
    (Ω : Opens (Vec l)) (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
    (hreg : ∀ y ∈ Ω, ∀ (s : ℝ) (j : Fin d),
      (linkChartCoordDistribution Ω u j).IsLocallySobolevAt s y)
    {x : Vec l} {r : ℝ} (hclosed : closedBall x r ⊆ Ω) :
    ∃ G : Vec l → Vec d, ContDiff ℝ ∞ G ∧
      u =ᵐ[(volume : Measure (Vec l)).restrict (ball x r)] G := by
  let coord (j : Fin d) : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hm (j : Fin d) :
      MemLp ((Ω : Set (Vec l)).indicator (fun p => coord j (u p))) 2 (volume : Measure (Vec l)) :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 ((coord j).comp_memLp u)
  let F (j : Fin d) := (hm j).toLp _
  have hF (j : Fin d) : F j =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => coord j (u p) := by
    filter_upwards [ae_restrict_of_ae (hm j).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure (Vec l))) Ω.isOpen.measurableSet] with p hp hΩ
    simpa only [Set.indicator_of_mem hΩ] using hp
  have hTD (j : Fin d) : TemperedDistribution.toDistribution Ω (F j : 𝓢'(Vec l, ℂ)) =
      linkChartCoordDistribution Ω u j := by
    rw [TemperedDistribution.toDistribution_toTemperedDistribution]
    exact Distribution.ofFun_congr_ae (hF j)
  choose g hg hrep using fun j : Fin d =>
    TauCeti.exists_smooth_ae_eq_ball_of_forall_isLocallySobolevAt Ω (F j)
      (fun y hy s => (hTD j).symm ▸ hreg y hy s j) hclosed
  let G (p : Vec l) : Vec d := WithLp.toLp 2 (fun j => (g j p).re)
  refine ⟨G, (contDiff_piLp 2).mpr fun j => Complex.reCLM.contDiff.comp (hg j), ?_⟩
  have hμ : (volume : Measure (Vec l)).restrict (ball x r) ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ (ball_subset_closedBall.trans hclosed)
  have hcoord (j : Fin d) : ∀ᵐ p ∂((volume : Measure (Vec l)).restrict (ball x r)),
      u p j = G p j := by
    filter_upwards [ae_mono hμ (hF j), hrep j] with p hp hgp
    exact congrArg Complex.re (hp.symm.trans hgp)
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  exact PiLp.ext (fun j => hp j)

private theorem linkJacobi_eq_of_smooth_weak_solution (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift κ : ℝ) (U F : SmoothNormalSection A)
    (hweak : ∀ w : shiftedJacobiSmoothCore A hsphere shift,
      κ * ⟪smoothLinkSobolev A hsphere 0 U,
        lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ -
        ⟪smoothLinkSobolev A hsphere 0 U, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ =
        ⟪smoothLinkSobolev A hsphere 0 F,
          lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ) :
    ∀ (i : Fin A.count) (p : (A.param i).source),
      linkJacobiAt A U i p + (κ - shift) • (U.val (A.param i p.val)).val =
        (F.val (A.param i p.val)).val := by
  obtain ⟨V, hV⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift U
  let X := smoothLinkSobolev A hsphere 0 U
  let Y := smoothLinkSobolev A hsphere 0 F
  let Z := smoothLinkSobolev A hsphere 0 V
  have hJet : Z = κ • X - Y := by
    apply ext_inner_right ℝ
    intro x
    refine (denseRange_smoothLinkSobolev A hsphere 0).induction_on x
      (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
    intro T
    obtain ⟨S, hS⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift T
    let w : shiftedJacobiSmoothCore A hsphere shift :=
      ⟨(smoothLinkSobolev A hsphere 1 T, smoothLinkSobolev A hsphere 0 S), T, S, hS, rfl⟩
    have hw := hweak w
    rw [shiftedJacobiCoreDomain_apply, shiftedJacobiCoreImage_apply] at hw
    dsimp only [w] at hw
    rw [lowerLinkSobolevCLM_smoothLinkSobolev] at hw
    have hsymm := A.integral_inner_shiftedJacobi_eq hsphere shift U T V S hV hS
    rw [← inner_smoothLinkSobolev_zero A hsphere V T,
      ← inner_smoothLinkSobolev_zero A hsphere U S] at hsymm
    let t := smoothLinkSobolev A hsphere 0 T
    let z := smoothLinkSobolev A hsphere 0 S
    change κ * ⟪X, t⟫_ℝ - ⟪X, z⟫_ℝ = ⟪Y, t⟫_ℝ at hw
    have hsmul : ⟪κ • X, t⟫_ℝ = κ * ⟪X, t⟫_ℝ := real_inner_smul_left X t κ
    change ⟪Z, t⟫_ℝ = ⟪κ • X - Y, t⟫_ℝ
    calc
      _ = ⟪X, z⟫_ℝ := hsymm
      _ = κ * ⟪X, t⟫_ℝ - ⟪Y, t⟫_ℝ := by linarith only [hw]
      _ = _ := by
        rw [inner_sub_left, hsmul]
  intro i p
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp
    ((A.param i).open_source.mem_nhds p.property)
  let Ω := ball p.val r
  have hΩ : IsOpen Ω := isOpen_ball
  have hc : IsCompact (closure Ω) :=
    (isCompact_closedBall p.val r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsource : closure Ω ⊆ (A.param i).source := closure_ball_subset_closedBall.trans hball
  obtain ⟨P, hP, _⟩ := A.exists_linkSobolev_zero_chartPairing hsphere i Ω hΩ hc hsource
  have hpjet : P Z = κ • P X - P Y := by rw [hJet, map_sub, map_smul]
  have hfield : (fun q => (V.val (A.param i q)).val) =ᵐ[(volume : Measure (Vec l)).restrict Ω]
      (fun q => κ • (U.val (A.param i q)).val - (F.val (A.param i q)).val) := by
    filter_upwards [hP U, hP V, hP F, Lp.coeFn_smul κ (P X), Lp.coeFn_sub (κ • P X) (P Y)]
      with q hUq hVq hFq hsmul hsub
    change P X q = _ at hUq
    change P Z q = _ at hVq
    change P Y q = _ at hFq
    rw [← hVq, hpjet, hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hUq, hFq]
  have hVp : (V.val (A.param i p.val)).val =
      κ • (U.val (A.param i p.val)).val - (F.val (A.param i p.val)).val :=
    Measure.eqOn_open_of_ae_eq hfield hΩ ((V.property i 0).continuousOn.mono (subset_closure.trans hsource))
      ((((U.property i 0).continuousOn.const_smul κ).sub (F.property i 0).continuousOn).mono
        (subset_closure.trans hsource)) (mem_ball_self hr)
  have hv := hV i p
  rw [hVp] at hv
  rw [sub_smul]
  apply sub_eq_zero.mp
  calc
    _ = (κ • (U.val (A.param i p.val)).val - (F.val (A.param i p.val)).val) -
        (shift • (U.val (A.param i p.val)).val - linkJacobiAt A U i p) := by abel
    _ = 0 := sub_eq_zero.mpr hv

set_option maxHeartbeats 600000 in
private theorem exists_smoothNormalSection_of_weak_linkJacobi_smooth_forcing (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift κ : ℝ) (u : LinkSobolev A 0)
    (F : SmoothNormalSection A)
    (hweak : ∀ w : shiftedJacobiSmoothCore A hsphere shift,
      κ * ⟪u, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ -
        ⟪u, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ =
        ⟪smoothLinkSobolev A hsphere 0 F,
          lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ) :
    ∃ U : SmoothNormalSection A, smoothLinkSobolev A hsphere 0 U = u := by
  apply A.exists_smoothNormalSection_of_locally_smoothLinkSobolev_zero hsphere u
  intro i x hx
  obtain ⟨r, hr, hrsource⟩ := nhds_basis_closedBall.mem_iff.mp ((A.param i).open_source.mem_nhds hx)
  let Ω : Opens (Vec l) := ⟨ball x r, isOpen_ball⟩
  have hc : IsCompact (closure (Ω : Set (Vec l))) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source :=
    closure_ball_subset_closedBall.trans hrsource
  obtain ⟨P, a, b, c, ha, hb, hz, hP, hPrincipal, hEq⟩ :=
    A.exists_linkJacobi_inhomogeneous_weak_chart_system hsphere i Ω hc hsource shift κ
  have hreg (y : Vec l) (hy : y ∈ Ω) (t : ℝ) (j : Fin d) :
      (linkChartCoordDistribution Ω (P u) j).IsLocallySobolevAt t y :=
    isLocallySobolevAt_of_linkJacobi_chart_forcing_all_orders A i Ω hc hsource ha hb hz
      hPrincipal (P u) (hEq u (smoothLinkSobolev A hsphere 0 F) hweak) hy
      (isLocallySobolevAt_of_smooth_linkChart_forcing A i (subset_closure.trans hsource)
        F (P (smoothLinkSobolev A hsphere 0 F)) (hP F) hy) j
  have hclosed : closedBall x (r / 2) ⊆ Ω := closedBall_subset_ball (half_lt_self hr)
  let V : Opens (Vec l) := ⟨ball x (r / 2), isOpen_ball⟩
  have hV : (V : Set (Vec l)) ⊆ Ω := ball_subset_closedBall.trans hclosed
  obtain ⟨G, hG, hGrep⟩ := exists_smooth_local_linkChart_representative Ω (P u) hreg hclosed
  have hμ : (volume : Measure (Vec l)).restrict V ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hV
  have hle : (volume : Measure (Vec l)).restrict V ≤
      (1 : ℝ≥0∞) • volume.restrict Ω := by simpa only [one_smul] using hμ
  have h₁ : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  let R : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω) →L[ℝ]
      Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict V) :=
    Lp.LpToLpOfMeasureLeSMul h₁ hle
  have hR (v : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) :
      R v =ᵐ[(volume : Measure (Vec l)).restrict V] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul h₁ hle v
  exact ⟨V, mem_ball_self (half_pos hr), hV.trans (subset_closure.trans hsource), R.comp P,
    fun U => (hR _).trans (ae_mono hμ (hP U)), G, hG.contDiffOn, (hR _).trans hGrep⟩

set_option maxHeartbeats 600000 in
/-- The complementary weak inverse has global smooth representatives for smooth
data. They realize its first-order Sobolev values and solve the shifted Jacobi
equation pointwise. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_smoothDataInverse
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    let C := (linkDegreeOneOrderZeroSubspace A k)ᗮ
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    ∃ (s : ℝ) (W : C →L[ℝ] LinkSobolev A 1), 1 ≤ s ∧
      (∀ f : C, L (W f) ∈ C ∧
        ∀ w : shiftedJacobiSmoothCore A hsphere s,
          (s + ((k : ℝ) - 1)) *
              ⟪L (W f), L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ -
            ⟪L (W f), shiftedJacobiCoreImage A hsphere s w⟫_ℝ =
              ⟪f.val, L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ) ∧
      ∀ (f : C) (F : SmoothNormalSection A), smoothLinkSobolev A hsphere 0 F = f.val →
        ∃ U : SmoothNormalSection A, smoothLinkSobolev A hsphere 1 U = W f ∧
          ∀ (i : Fin A.count) (p : (A.param i).source),
            linkJacobiAt A U i p + ((k : ℝ) - 1) • (U.val (A.param i p.val)).val =
              (F.val (A.param i p.val)).val := by
  intro C L
  obtain ⟨s, W, hs, hW⟩ := exists_linkDegreeOneComplement_shiftedJacobi_weakInverse A hsphere k
  refine ⟨s, W, hs, hW, ?_⟩
  intro f F hF
  have hw := (hW f).2
  rw [← hF] at hw
  obtain ⟨U, hU⟩ := exists_smoothNormalSection_of_weak_linkJacobi_smooth_forcing
    A hsphere s (s + ((k : ℝ) - 1)) (L (W f)) F hw
  refine ⟨U, lowerLinkSobolevCLM_zero_one_injective A hsphere
      ((lowerLinkSobolevCLM_smoothLinkSobolev A hsphere (Nat.zero_le 1) U).trans hU), ?_⟩
  rw [← hU] at hw
  simpa only [add_sub_cancel_left] using
    linkJacobi_eq_of_smooth_weak_solution A hsphere s (s + ((k : ℝ) - 1)) U F hw

end

end Schauder.Analyticity
