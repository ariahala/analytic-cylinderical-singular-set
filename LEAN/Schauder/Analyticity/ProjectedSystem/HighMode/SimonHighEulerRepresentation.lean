import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerHilbert
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerOverlap
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerL2Bound
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonClassicalAngularAdjoint
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonAreaDensityChartInvariant

/-! # The geometric high Euler representative of a smooth trial triple -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

set_option maxHeartbeats 3600000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 3500
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

omit [CompactSpace Γ] in
private theorem amplitudeValueJet_height_split (p : Point n) (i : Fin A.count) (x : Vec l)
    (η : C(Γ, Vec d)) :
    simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) η p i x =
      simonAreaDividedHeightSlot (p.1⁻¹ • η (A.param i x)) +
        simonAreaAngularGradientSlot
          (p.1⁻¹ • fderiv ℝ (fun y => η (A.param i y)) x) := by
  change _ = (0, 0, 0, p.1⁻¹ • η (A.param i x), 0, 0) +
    (0, 0, 0, 0, 0, p.1⁻¹ • fderiv ℝ (fun y => η (A.param i y)) x)
  simp only [simonAmplitudeValueJet, Prod.mk_add_mk, zero_add, add_zero]

omit [CompactSpace Γ] in
private theorem amplitudeValueJet_height_const (p : Point n) (i : Fin A.count) (x : Vec l)
    (w : Vec d) :
    simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) (ContinuousMap.const Γ w) p i x =
      simonAreaDividedHeightSlot (p.1⁻¹ • w) := by
  rw [amplitudeValueJet_height_split]
  have hz : p.1⁻¹ • (0 : Vec l →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    change p.1⁻¹ • (0 : Vec d) = 0
    exact smul_zero _
  simp only [ContinuousMap.const_apply, fderiv_const_apply, hz, map_zero, add_zero]

/-- At a smooth regular trial triple, the angular part of the high value
coefficient is the intrinsic pairing with a continuous normal adjoint. -/
theorem HasSimonGaugeModelGeometry.exists_highEulerAngularAdjoint
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (D : AnnularChartCover A) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p, x))
    (hreg : ∀ i x, x ∈ (A.param i).source → 0 < simonPhysicalFieldArea A v a b H p i x) :
    ∃ adj : C(Γ, Vec d), ∀ η : SmoothNormalSection A,
      (simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 (simonJacobiFixedField A η) 0 p -
        ∑ j, ∫ x in simonPrecompactAngularCell D j,
          simonPhysicalHeightValueCLM A v hk a b H (D.index j) p x
            ((η.val (A.param (D.index j) x)).val)) =
        p.1 ^ (k - 1) * ⟪linkContinuousJetL A adj, (smoothLinkSobolev A hs 0 η).val⟫_ℝ := by
  let Q (i : Fin A.count) (x : Vec l) : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l →L[ℝ] ℝ :=
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
  let μ (i : Fin A.count) (x : Vec l) := Real.sqrt (linkChartMetric (A.param i) x).det
  let g (η : SmoothNormalSection A) (i : Fin A.count) (x : Vec l) :=
    Q i x (simonAreaAngularGradientSlot
      (p.1⁻¹ • fderiv ℝ (fun y => (η.val (A.param i y)).val) x))
  let W (η : SmoothNormalSection A) :=
    simonPrecompactAngularFunction D (fun j => g η (D.index j))
  have hη (η : SmoothNormalSection A) (i : Fin A.count) (x : Vec l)
      (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ ∞ (fun y => (η.val (A.param i y)).val) x :=
    (contDiffOn_infty.mpr (η.property i)).contDiffAt ((A.param i).open_source.mem_nhds hx)
  have hgcompat (η : SmoothNormalSection A) (i j : Fin A.count) (x y : Vec l)
      (hx : x ∈ (A.param i).source) (hy : y ∈ (A.param j).source)
      (hxy : A.param i x = A.param j y) : g η i x = g η j y := by
    let ηc := simonJacobiFixedField A η
    let c := ContinuousMap.const Γ (ηc (A.param i x))
    have hsplit (i₀ : Fin A.count) (x₀ : Vec l)
        (he : ηc (A.param i₀ x₀) = ηc (A.param i x)) :
        g η i₀ x₀ =
          Q i₀ x₀ (simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) ηc p i₀ x₀) -
            Q i₀ x₀ (simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) c p i₀ x₀) := by
      have hfull := congrArg (Q i₀ x₀) (amplitudeValueJet_height_split (k := k) p i₀ x₀ ηc)
      have hconst := congrArg (Q i₀ x₀)
        (amplitudeValueJet_height_const (k := k) p i₀ x₀ (ηc (A.param i x)))
      rw [hfull, hconst, map_add, he, add_sub_cancel_left]
      rfl
    have hda := ha.differentiableAt (by simp)
    have hdb := hb.differentiableAt (by simp)
    have hdhx := (hH i x hx).differentiableAt (by simp)
    have hdhy := (hH j y hy).differentiableAt (by simp)
    have h1 := hg.physicalHeightValueCovector_eq_of_overlap hU hk a b H ηc p hp hbU hda hdb
      hx hy hxy hdhx hdhy ((hη η i x hx).differentiableAt (by simp))
      ((hη η j y hy).differentiableAt (by simp)) (hreg i x hx) (hreg j y hy)
    have h2 := hg.physicalHeightValueCovector_eq_of_overlap hU hk a b H c p hp hbU hda hdb
      hx hy hxy hdhx hdhy (differentiableAt_const _) (differentiableAt_const _)
      (hreg i x hx) (hreg j y hy)
    exact (hsplit i x rfl).trans
      ((congrArg₂ (· - ·) h1 h2).trans (hsplit j y (congrArg ηc hxy.symm)).symm)
  have hQ (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
      ContDiffAt ℝ ∞ (Q i) x := by
    have hpos : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x) := by
      rw [← hg.simonPhysicalFieldArea_eq_jetDensity hU hk a b H p i hp hx hbU
        (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
        ((hH i x hx).differentiableAt (by simp))]
      exact hreg i x hx
    have hq := hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk a b H p i hp hx hbU
      ha hb (hH i x hx) hpos
    have hins : ContDiffAt ℝ ∞ (fun y : Vec l => (p, y)) x := contDiffAt_const.prodMk contDiffAt_id
    exact hq.comp x (f := fun y : Vec l => (p, y)) hins
  let F (i : Fin D.count) (b₀ : Fin d) (a₀ : Fin l) (x : Vec l) :=
    simonRawAngularFluxComponent A (D.index i) x p.1⁻¹ (Q (D.index i) x) a₀ b₀
  have hF (i : Fin D.count) (b₀ : Fin d) (a₀ : Fin l) :
      ContDiffOn ℝ 1 (F i b₀ a₀) (A.param (D.index i)).source :=
    contDiffOn_simonRawAngularFluxComponent A (D.index i) p.1⁻¹ (Q (D.index i))
      (fun x hx => ((hQ (D.index i) x hx).of_le (by simp)).contDiffWithinAt) a₀ b₀
  have hchart (η : SmoothNormalSection A) (j : Fin D.count) (x : Vec l)
      (hx : x ∈ ball (D.center j) (D.radius j)) :
      μ (D.index j) x * W η (A.param (D.index j) x) =
        AnnularChartCover.chartAngularTestPairing (D.index j) (F j) η x := by
    have hx' := closedBall_subset_simonAngularSource D j (ball_subset_closedBall hx)
    change μ (D.index j) x * simonPrecompactAngularFunction D _ (A.param (D.index j) x) = _
    rw [simonPrecompactAngularFunction_param_of_compatible D (g η) (hgcompat η) hx']
    exact simonRawAngularFluxComponent_chartPairing A (D.index j) x hx' p.1⁻¹ (Q (D.index j)) η
  obtain ⟨adj, _, hadj⟩ := D.exists_normalAngularAdjoint_of_contDiffOn hs W F hF hchart
  refine ⟨adj, fun η => ?_⟩
  let ηc := simonJacobiFixedField A η
  let val (j : Fin D.count) (x : Vec l) :=
    simonPhysicalHeightValueCLM A v hk a b H (D.index j) p x (ηc (A.param (D.index j) x))
  let ang (j : Fin D.count) (x : Vec l) := p.1 ^ (k - 1) * μ (D.index j) x * g η (D.index j) x
  have hrow (j : Fin D.count) (x : Vec l) :
      simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 ηc 0 (D.index j) p x =
        val j x + ang j x := by
    simp only [simonPhysicalAmplitudeChartCoefficient, Fin.cases_zero,
      amplitudeValueJet_height_split, map_add, mul_add]
    rfl
  have hval (j : Fin D.count) : ContinuousOn (val j) (closedBall (D.center j) (D.radius j)) := by
    apply ContinuousOn.mono _ (closedBall_subset_simonAngularSource D j)
    intro x hx
    have hμ := (A.continuousOn_chartDensity (D.index j)) x hx
    have hQx := (hQ (D.index j) x hx).continuousAt.continuousWithinAt
      (s := (A.param (D.index j)).source)
    have hvx := (hη η (D.index j) x hx).continuousAt.continuousWithinAt
      (s := (A.param (D.index j)).source)
    change ContinuousWithinAt
      (fun z => (p.1 ^ (k - 1) * μ (D.index j) z) *
        Q (D.index j) z (simonAreaDividedHeightSlot (p.1⁻¹ • ηc (A.param (D.index j) z))))
      (A.param (D.index j)).source x
    exact (continuousWithinAt_const.mul hμ).mul
      (hQx.clm_apply (simonAreaDividedHeightSlot.continuous.continuousAt.comp_continuousWithinAt
        (hvx.const_smul p.1⁻¹)))
  have hang (j : Fin D.count) : ContinuousOn (ang j) (A.param (D.index j)).source := by
    intro x hx
    have hμ := (A.continuousOn_chartDensity (D.index j)) x hx
    have hQx := (hQ (D.index j) x hx).continuousAt.continuousWithinAt
      (s := (A.param (D.index j)).source)
    have hd := ((hη η (D.index j) x hx).continuousAt_fderiv (by simp)).continuousWithinAt
      (s := (A.param (D.index j)).source)
    exact (continuousWithinAt_const.mul hμ).mul
      (hQx.clm_apply (simonAreaAngularGradientSlot.continuous.continuousAt.comp_continuousWithinAt
        (hd.const_smul p.1⁻¹)))
  have hsum : simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 ηc 0 p =
      (∑ j, ∫ x in simonPrecompactAngularCell D j, val j x) +
        ∑ j, ∫ x in simonPrecompactAngularCell D j, ang j x := by
    simp only [simonPhysicalAmplitudeCoefficient, hrow, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    have hc := simonPrecompactAngularCell_subset_closedBall D j
    have hK := isCompact_closedBall (D.center j) (D.radius j)
    exact integral_add ((hval j).integrableOn_compact hK |>.mono_set hc)
      (((hang j).mono (closedBall_subset_simonAngularSource D j)).integrableOn_compact hK |>.mono_set hc)
  change simonPhysicalAmplitudeCoefficient A D v hk a b H 0 0 ηc 0 p -
    (∑ j, ∫ x in simonPrecompactAngularCell D j, val j x) = _
  rw [hsum, add_sub_cancel_left]
  rw [sum_integral_simonPrecompactAngularCell_eq_mul_integral D ang (fun j => g η (D.index j))
    (pow_ne_zero _ hp.ne') hang (fun _ _ _ => rfl)]
  rw [hadj η]
  apply congrArg (p.1 ^ (k - 1) * ·)
  calc
    _ = ⟪linkContinuousJetL A adj, linkContinuousJetL A ηc⟫_ℝ :=
      (inner_linkContinuousJetL A adj ηc).symm
    _ = _ := by rw [linkContinuousJetL_eq_smoothLinkSobolev A hs η ηc (fun _ => rfl)]

/-- For any smooth trial triple whose physical chart frames are regular at
the chosen positive base point, the tested high Euler balance is represented
by a geometric high L² vector. -/
theorem HasSimonGaugeModelGeometry.exists_highEulerRepresentative_of_smooth
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (D : AnnularChartCover A) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (h : Point n → SmoothNormalSection A) (p : Point n) (hp : 0 < p.1) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ∀ i x, x ∈ (A.param i).source →
      ContDiffAt ℝ ∞ (fun z : Point n × Vec l => ((h z.1).val (A.param i z.2)).val) (p, x))
    (hreg : ∀ i x, x ∈ (A.param i).source → 0 < simonPhysicalFieldArea A v a b
      (simonJacobiFixedField A ∘ h) p i x) :
    ∃ z, IsSimonHighEulerRepresentative A hs D v hk a b h p z := by
  let H := simonJacobiFixedField A ∘ h
  have hpos (j : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center j) (D.radius j)) :
      0 < simonAreaFirstJetDensity A v hk (D.index j) x
        (simonPhysicalFieldJet A a b H p (D.index j) x) := by
    have hx' := closedBall_subset_simonAngularSource D j hx
    rw [← hg.simonPhysicalFieldArea_eq_jetDensity hU hk a b H p (D.index j) hp hx' hbU
      (ha.differentiableAt (by simp)) (hb.differentiableAt (by simp))
      ((hH (D.index j) x hx').differentiableAt (by simp))]
    exact hreg (D.index j) x hx'
  obtain ⟨L, hL, hbase⟩ :=
    hg.exists_highEulerBaseValueCellFunctional hU hk D a b H p hp hbU ha hb
      (fun j x hx => hH (D.index j) x (closedBall_subset_simonAngularSource D j hx)) hpos
  obtain ⟨adj, hang⟩ := hg.exists_highEulerAngularAdjoint hU hk D a b H p hp hbU ha hb hH hreg
  let C (η : SmoothNormalSection A) (j : Fin D.count) (x : Vec l) :=
    L j x ((η.val (A.param (D.index j) x)).val)
  let B (η : SmoothNormalSection A) := ∑ j, ∫ x in simonPrecompactAngularCell D j, C η j x
  have hI (η : SmoothNormalSection A) (j : Fin D.count) :
      IntegrableOn (C η j) (simonPrecompactAngularCell D j) := by
    have hη := (η.property (D.index j) 0).continuousOn.mono
      (closedBall_subset_simonAngularSource D j)
    exact (((hL j).clm_apply hη).integrableOn_compact
      (isCompact_closedBall (D.center j) (D.radius j))).mono_set
      (simonPrecompactAngularCell_subset_closedBall D j)
  have hlin (η ξ : SmoothNormalSection A) (c : ℝ) :
      B (simonTestHeightCombination A η ξ c) = B η + c * B ξ := by
    have happly (j : Fin D.count) (x : Vec l) :
        C (simonTestHeightCombination A η ξ c) j x = C η j x + c * C ξ j x := by
      change L j x ((η.val (A.param (D.index j) x)).val +
        c • (ξ.val (A.param (D.index j) x)).val) = _
      rw [map_add, map_smul]
      rfl
    simp only [B, happly, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [integral_add (hI η j) ((hI ξ j).const_mul c), integral_const_mul]
  obtain ⟨M, _, hM⟩ := exists_bound_simonAngularCellValueFunctional D hs L hL
  obtain ⟨z, hz, hzpair⟩ := exists_geometricHighL2Representative_of_bound A hs k B hlin M hM
  let V := simonHighL2Space A k
  let _ : CompleteSpace V := (show IsClosed (V : Set (LinkJetL2 A 0)) from
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).inter
      (simonModelLowSpace A k).isClosed_orthogonal).completeSpace_coe
  let w := V.starProjection (linkContinuousJetL A adj)
  refine ⟨(p.1 ^ (k - 2))⁻¹ • (z - p.1 ^ (k - 1) • w),
    V.smul_mem _ (V.sub_mem hz (V.smul_mem _ (V.starProjection_apply_mem _))), ?_⟩
  intro η hη
  let e := (smoothLinkSobolev A hs 0 η).val
  have he : e ∈ V := ⟨(smoothLinkSobolev A hs 0 η).property,
    (simonModel_high_iff_orthogonal A _).mp (by
      simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hη)⟩
  have hw : ⟪w, e⟫_ℝ = ⟪linkContinuousJetL A adj, e⟫_ℝ := by
    change ⟪V.starProjection (linkContinuousJetL A adj), e⟫_ℝ = _
    rw [V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr he]
  have hv := hbase η
  change _ = B η at hv
  change ⟪(p.1 ^ (k - 2))⁻¹ • (z - p.1 ^ (k - 1) • w), e⟫_ℝ = _
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hw, hzpair η hη,
    ← hang η, ← hv]
  unfold simonHighEulerTested simonPhysicalTestedBalance
  dsimp only [H]
  ring

end
end Schauder.Analyticity
