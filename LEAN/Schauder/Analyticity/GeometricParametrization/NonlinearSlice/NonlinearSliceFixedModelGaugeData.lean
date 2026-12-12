import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeSolveFromBounds
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeInverseBound
import Schauder.Geometry.Link.Spectral.LinkTranslationIsolatedVertex
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeCenterMomentBound
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeUniformDerivative
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessHorizontalCharts

/-! # Quantitative moment data for every chart-small height in a fixed model family -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff NNReal Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- A fixed link family gives common root and trial radii for every horizontal
height meeting the chart tolerance, with pointwise angular values, moment
derivatives, inverse bounds and a unique zero in the closed trial ball. -/
theorem exists_fixedModelGaugeZeroData
    (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkdim : k = l + 1)
    {α : ℝ≥0} (C₀ : AnnularChartCover A) (hα : α ≤ 1)
    (V : ↥(linkDegreeOneSubspace A k) → linkNormalHolderHeightSpace C₀ α)
    (hv₀ : holderHeightSection C₀ (V 0) = 0)
    (hV : HasFDerivAt V (linkDegreeOneHolderInclusion C₀ hsphere k hα) 0)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U) (h0 : 0 ∈ U)
    (hΘ : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        (linkNormalGraphChart A (holderHeightSection C₀ (V z.1)) i z.2).val)
        (U ×ˢ (A.param i).source))
    (hT : ∀ i : Fin A.count,
      ContDiffOn ℝ ∞ (fun z : ↥(linkDegreeOneSubspace A k) × Vec l =>
        linkPolarNormalTransportAt (holderHeightSection C₀ (V z.1)) (A.param i z.2))
        (U ×ˢ (A.param i).source))
    (D : AnnularChartCover A) (parent : Fin D.count → Fin (annularChartCover A).count)
    (hCore : ∀ j, unitAnnulusClosedChartCore D j (1 / 2) 2 1 ⊆
      witnessHorizontalDomain (n := n) (annularChartCover A) (parent j)) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
    let Moment := ↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)
    let htranslation := linkTranslationJetLinear_injective_of_minimalConeLink A (by omega) hcone hsphere
    let C := annularChartCover A
    let v := fun a => holderHeightSection C₀ (V a)
    let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
    let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
    let G : Fin D.count → Set (ℝ × Vec l × Vec n) := fun j => witnessHorizontalDomain C (parent j)
    ∀ q : ℝ≥0, 0 < q → (q : ℝ) ≤ 1 / 2 →
    ∀ Rmax ηmax smax : ℝ, 0 < Rmax → 0 < ηmax → 0 < smax →
    ∃ R η displacement ζ inverseBound s : ℝ,
      0 < R ∧ R ≤ Rmax ∧ 0 < η ∧ η ≤ ηmax ∧ η ≤ 1 / 8 ∧
      0 ≤ displacement ∧ 0 < ζ ∧ 0 ≤ inverseBound ∧
      0 < s ∧ s ≤ smax ∧ closedBall 0 R ⊆ U ∧
      ∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
        (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) u s) →
        (∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
          ∀ t ∈ ball (0 : Trial) (2 * R), ∃! z : UnitAnnulusPhysicalRoot Γ,
            z ∈ ball (unitAnnulusPhysicalModel x) η ∧
              UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 x z) ∧
        ∀ (r : ℝ) (hr : r ∈ Icc (1 / 2 : ℝ) 2), ∀ Y ∈ closedBall (0 : Vec n) 1,
          ∃ (f : Trial → C(Γ, Vec d)) (df : Trial → C(Γ, Trial →L[ℝ] Vec d)),
            (∀ t ∈ closedBall (0 : Trial) R,
              let dM := (unitAnnulusGaugeMoments A hsphere k).comp
                ((linkContinuousJetL A).comp (continuousMapPointwiseLinear (df t)))
              let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation
                ((by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1)
              HasFDerivAt (fun a => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f a)))
                dM t ∧ ‖dM - unitAnnulusGaugeModelL A hsphere k r‖ ≤ ‖linkContinuousJetL A‖ * ζ ∧
              ‖L.symm.toContinuousLinearMap.comp dM - ContinuousLinearMap.id ℝ Trial‖ ≤ (q : ℝ) ∧
              ∃ E : Trial ≃L[ℝ] Moment, E.toContinuousLinearMap = dM ∧
                ‖E.symm.toContinuousLinearMap‖ ≤ inverseBound) ∧
            (∀ t ∈ ball (0 : Trial) (2 * R), ∀ θ : Γ,
              ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, Y)) η,
                UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, Y) z → f t θ = z.2.2) ∧
            (∀ θ : Γ, ‖f 0 θ‖ ≤ displacement) ∧
            (let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation
                ((by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1)
             ‖L.symm (unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f 0)))‖ ≤ (q : ℝ) * R) ∧
            ∃! t : Trial, t ∈ closedBall 0 R ∧
              unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f t)) = 0 := by
  have hmin : is_minimal_spherical_link A := hcone.1
  let htranslation := linkTranslationJetLinear_injective_of_minimalConeLink A (by omega) hcone hsphere
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
  let v := fun a => holderHeightSection C₀ (V a)
  let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
  let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
  dsimp only
  intro q hq₀ hqhalf Rmax ηmax smax hRmax hηmax hsmax
  have hModel (θ : Γ) : Θ (0, θ) = θ.val ∧ T (0, θ) = 1 := by
    change linkDirection (v 0) θ = θ.val ∧ linkPolarNormalTransportAt (v 0) θ = 1
    rw [show v 0 = 0 from hv₀]
    exact ⟨by simp [linkDirection, hsphere θ], linkPolarNormalTransportAt_zero hsphere θ⟩
  have hVelocity (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source)
      (a : ↥(linkDegreeOneSubspace A k)) :
      (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) ∈
        sphericalNormalFiber Γ (A.param i p) := by
    obtain ⟨w, _, _, hEq⟩ :=
      exists_smoothModelLinkVelocity_for_unitAnnulusGaugeModelTrialNormalL C₀ hsphere k hα V hv₀ hV
        hU h0 hΘ ((0 : Vec d), a)
    have h := hEq i p hp 1
    rw [unitAnnulusGaugeModelTrialNormalL_apply] at h
    change -(sphericalNormalFiber Γ (A.param i p)).starProjection (0 : Vec d) -
        (1 : ℝ) • (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) =
      (-(linkTranslationSection A hsphere (0 : Vec d)).val (A.param i p) -
        (1 : ℝ) • w.val (A.param i p)).val at h
    have hzero : (linkTranslationSection A hsphere (0 : Vec d)).val (A.param i p) = 0 := by
      apply Subtype.ext
      change (sphericalNormalFiber Γ (A.param i p)).starProjection 0 = 0
      exact map_zero _
    have hValue : (fderiv ℝ (unitAnnulusAngularChartField A i Θ) (0, p)) (a, 0) =
        (w.val (A.param i p)).val := by
      simpa only [hzero, map_zero, neg_zero, one_smul, zero_sub, Submodule.coe_neg, neg_inj] using h
    rw [hValue]
    exact (w.val (A.param i p)).property
  let C := annularChartCover A
  let G : Fin D.count → Set (ℝ × Vec l × Vec n) := fun j => witnessHorizontalDomain C (parent j)
  have hG (j : Fin D.count) : IsOpen (G j) := isOpen_witnessHorizontalDomain C (parent j)
  let J := linkContinuousJetL A
  let L₁ := unitAnnulusGaugeModelEquiv A hsphere k 1 htranslation zero_lt_one
  let Kinv := max ‖L₁.symm.toContinuousLinearMap‖ ((1 / 2 : ℝ)⁻¹)
  have hKinv : 0 ≤ Kinv := (norm_nonneg L₁.symm.toContinuousLinearMap).trans (le_max_left _ _)
  let Kbar := max 1 (Kinv * ‖J‖)
  have hKbar : 0 < Kbar := zero_lt_one.trans_le (le_max_left _ _)
  have hqreal : 0 < (q : ℝ) := by exact_mod_cast hq₀
  let ζ := (q : ℝ) / Kbar
  have hζ : 0 < ζ := div_pos hqreal hKbar
  have hζbound : Kbar * ζ = (q : ℝ) := by
    change Kbar * ((q : ℝ) / Kbar) = (q : ℝ)
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hKbar.ne']
  obtain ⟨δD, η, hδD, hη, hηcap, hUniform⟩ :=
    exists_uniform_unitAnnulusPhysicalIntersection_normalDerivative_close_within_radius
      D hsphere (1 / 2) 2 1 (by norm_num) Θ T hU h0 hΘ hT hModel hVelocity G hG hCore ζ hζ
      (min ηmax (1 / 8)) (lt_min hηmax (by norm_num))
  obtain ⟨rU, hrU, hUball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds h0)
  let R := min (min δD rU / 2) Rmax
  have hR : 0 < R := lt_min (half_pos (lt_min hδD hrU)) hRmax
  have hRcap : R ≤ Rmax := min_le_right _ _
  have hRmin : R < min δD rU :=
    (min_le_left _ _).trans_lt (half_lt_self (lt_min hδD hrU))
  have hDoubleR : 2 * R ≤ min δD rU := by
    have h : R ≤ min δD rU / 2 := min_le_left _ _
    linarith only [h]
  have hTrialWide : ball (0 : Trial) (2 * R) ⊆ ball 0 δD :=
    ball_subset_ball (hDoubleR.trans (min_le_left _ _))
  have hTrial : closedBall (0 : Trial) R ⊆ ball 0 δD :=
    closedBall_subset_ball (hRmin.trans_le (min_le_left _ _))
  have hRU : closedBall (0 : ↥(linkDegreeOneSubspace A k)) R ⊆ U :=
    (closedBall_subset_ball (hRmin.trans_le (min_le_right _ _))).trans hUball
  obtain ⟨δC, gain, hδC, hGain, hCenter⟩ :=
    exists_uniform_unitAnnulusCenterMomentBound D hsphere k (1 / 2) 2 1
      (by norm_num) Θ T hU h0 (fun j => hΘ (D.index j)) (fun j => hT (D.index j))
      hModel G hG hCore η hη
  let s := min δD (min δC (min smax ((q : ℝ) * R / (Kbar * gain))))
  have hdenom : 0 < Kbar * gain := mul_pos hKbar hGain
  have hs : 0 < s := lt_min hδD (lt_min hδC (lt_min hsmax (div_pos (mul_pos hqreal hR) hdenom)))
  have hsD : s ≤ δD := min_le_left _ _
  have hsRest : s ≤ min δC (min smax ((q : ℝ) * R / (Kbar * gain))) := min_le_right _ _
  have hsC : s ≤ δC := hsRest.trans (min_le_left _ _)
  have hsBudget : s ≤ min smax ((q : ℝ) * R / (Kbar * gain)) := hsRest.trans (min_le_right _ _)
  have hCenterBudget : Kbar * (gain * s) ≤ (q : ℝ) * R := by
    calc
      Kbar * (gain * s) = s * (Kbar * gain) := by ac_rfl
      _ ≤ (q : ℝ) * R := (le_div_iff₀ hdenom).mp (hsBudget.trans (min_le_right _ _))
  refine ⟨R, η, gain * s, ζ, 2 * Kinv, s, hR, hRcap, hη,
    hηcap.trans (min_le_left _ _), hηcap.trans (min_le_right _ _),
    mul_nonneg hGain.le hs.le, hζ, mul_nonneg (by norm_num) hKinv, hs,
    hsBudget.trans (min_le_left _ _), hRU, ?_⟩
  intro u hu
  obtain ⟨hRoots, hMatch⟩ := hUniform u (fun j => (hu j).mono hsD)
  refine ⟨fun x hx t ht => hRoots x hx t (hTrialWide ht), ?_⟩
  intro r hr Y hY
  obtain ⟨F, hF, hSmooth, hNear⟩ := hMatch r hr Y hY
  let S := ball (0 : Trial) δD
  have hS : IsOpen S := isOpen_ball
  obtain ⟨f, df, hf, hDeriv⟩ :=
    Schauder.Analyticity.exists_unitAnnulusGaugeMoments_hasFDerivAt A hsphere k hS F hSmooth
  have hFmatch (t : Trial) (ht : t ∈ S) (θ : Γ) (z : UnitAnnulusPhysicalRoot Γ)
      (hz : z ∈ ball (unitAnnulusPhysicalModel (r, θ, Y)) η)
      (hZ : UnitAnnulusPhysicalIsRoot Θ T u t.1 t.2 (r, θ, Y) z) : f t θ = z.2.2 :=
    (hf t ht θ).1.trans (hF t ht θ z hz hZ)
  obtain ⟨hf0, hM0⟩ := hCenter u (fun j => (hu j).mono hsC) s hs.le
    (fun j => (hu j).2.1) r hr Y hY (f 0)
    (fun θ z hz hZ => hFmatch 0 (mem_ball_self hδD) θ z hz hZ)
  have hrPos : 0 < r := (by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1
  let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation hrPos
  let κ := ‖L.symm.toContinuousLinearMap‖ * ‖J‖
  have hLinv : ‖L.symm.toContinuousLinearMap‖ ≤ Kinv :=
    unitAnnulusGaugeModelEquiv_inverse_norm_le A hsphere k htranslation
      (by norm_num : 0 < (1 / 2 : ℝ)) hr.1
  have hκ : κ ≤ Kbar :=
    (mul_le_mul_of_nonneg_right hLinv (norm_nonneg J)).trans (le_max_right _ _)
  let M0 := unitAnnulusGaugeMoments A hsphere k (J (f 0))
  have hCenterNormalized : ‖L.symm M0‖ ≤ (q : ℝ) * R := by
    calc
      ‖L.symm M0‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖M0‖ :=
        L.symm.toContinuousLinearMap.le_opNorm M0
      _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖J‖ * (gain * s)) :=
        mul_le_mul_of_nonneg_left hM0 (norm_nonneg L.symm.toContinuousLinearMap)
      _ = κ * (gain * s) := (mul_assoc _ _ _).symm
      _ ≤ Kbar * (gain * s) := mul_le_mul_of_nonneg_right hκ (mul_nonneg hGain.le hs.le)
      _ ≤ (q : ℝ) * R := hCenterBudget
  have hq : q < 1 := by exact_mod_cast hqhalf.trans_lt (by norm_num : (1 / 2 : ℝ) < 1)
  have hResidual : κ * (gain * s) ≤ (1 - (q : ℝ)) * R :=
    (mul_le_mul_of_nonneg_right hκ (mul_nonneg hGain.le hs.le)).trans
      (hCenterBudget.trans (mul_le_mul_of_nonneg_right (by linarith only [hqhalf]) hR.le))
  have hSmall : κ * ζ ≤ (q : ℝ) := by
    rw [← hζbound]
    exact mul_le_mul_of_nonneg_right hκ hζ.le
  have hPointwise (t : Trial) (ht : t ∈ S) (a : Trial) : ∃ w : SmoothNormalSection A,
      satisfies_link_eigen_equation A ((k : ℝ) - 1) w ∧ normalizedLinkParameter A k w a.2 ∧
      ∀ θ : Γ, ‖df t θ a - (-(linkTranslationSection A hsphere a.1).val θ - r • w.val θ).val‖
        ≤ ζ * ‖a‖ := by
    obtain ⟨w, hEig, hw, hEq⟩ :=
      exists_smoothModelLinkVelocity_for_unitAnnulusGaugeModelTrialNormalL C₀ hsphere k hα V hv₀ hV
        hU h0 hΘ a
    refine ⟨w, hEig, hw, ?_⟩
    intro θ
    obtain ⟨i, p, hp, hpθ, hi⟩ := hNear t ht θ
    have hpt : ‖(fderiv ℝ (fun b : Trial => F (b, θ)) t -
        unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p)) a‖ ≤
        ζ * ‖a‖ := (ContinuousLinearMap.le_opNorm _ a).trans
          (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    have hModelAt : unitAnnulusGaugeModelTrialNormalL A i (unitAnnulusAngularChartField A i Θ) (r, p) a =
        (-(linkTranslationSection A hsphere a.1).val (A.param i p) - r • w.val (A.param i p)).val :=
      hEq i p hp r
    rw [← (hf t ht θ).2, _root_.sub_apply, hModelAt, hpθ] at hpt
    exact hpt
  have hLid : L.symm.toContinuousLinearMap.comp L.toContinuousLinearMap =
      ContinuousLinearMap.id ℝ Trial := by
    apply ContinuousLinearMap.ext
    intro a
    exact L.symm_apply_apply a
  refine ⟨f, df, ?_, fun t ht => hFmatch t (hTrialWide ht), hf0, hCenterNormalized, ?_⟩
  · intro t ht
    let dM := (unitAnnulusGaugeMoments A hsphere k).comp
      (J.comp (continuousMapPointwiseLinear (df t)))
    have hClose : ‖dM - unitAnnulusGaugeModelL A hsphere k r‖ ≤ ‖J‖ * ζ :=
      norm_unitAnnulusGaugeMomentDerivative_sub_model_le A hmin hsphere hk r (df t)
        hζ.le (hPointwise t (hTrial ht))
    have hPre : ‖L.symm.toContinuousLinearMap.comp dM - ContinuousLinearMap.id ℝ Trial‖ ≤ (q : ℝ) := by
      rw [← hLid, ← ContinuousLinearMap.comp_sub]
      have hL : L.toContinuousLinearMap = unitAnnulusGaugeModelL A hsphere k r :=
        unitAnnulusGaugeModelEquiv_toContinuousLinearMap A hsphere k r htranslation hrPos
      rw [hL]
      calc
        _ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖dM - unitAnnulusGaugeModelL A hsphere k r‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ ‖L.symm.toContinuousLinearMap‖ * (‖J‖ * ζ) :=
          mul_le_mul_of_nonneg_left hClose (norm_nonneg L.symm.toContinuousLinearMap)
        _ = κ * ζ := (mul_assoc _ _ _).symm
        _ ≤ (q : ℝ) := hSmall
    obtain ⟨E, hE, hEinv⟩ :=
      exists_continuousLinearEquiv_of_preconditioned_sub_id_le_half dM L (hPre.trans hqhalf)
    exact ⟨hDeriv t (hTrial ht), hClose, hPre, E, hE,
      hEinv.trans (mul_le_mul_of_nonneg_left hLinv (by norm_num))⟩
  · obtain ⟨t, ht, htZero, _, htUnique⟩ :=
      exists_unique_unitAnnulusGaugeZero_of_pointwise_bounds A hmin hsphere hk htranslation r hrPos
        hR.le hq (mul_nonneg hGain.le hs.le) hζ.le f df
        (fun a ha => hDeriv a (hTrial ha)) hf0 (fun a ha => hPointwise a (hTrial ha))
        hResidual hSmall
    exact ⟨t, ⟨ht, htZero⟩, fun a ha => htUnique a ha.1 ha.2⟩

end Schauder.Analyticity
