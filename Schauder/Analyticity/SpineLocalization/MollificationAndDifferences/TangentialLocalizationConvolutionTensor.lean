import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionJets
import Schauder.Estimates.FixedDomain.Minimal.Tensor.LinkTensorMetric

/-! Tangential averaging preserves the chart equations of the conical tensor witnesses. -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

open private tangentialConvolve_add from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionOperators
open private continuousOn_dirDeriv_of_contDiffOn from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationConvolutionJets

noncomputable section

variable {l d n s : ℕ} {Γ : Set (Vec d)}

private abbrev ChartLp (l d : ℕ) := Lp (Vec d) 2 (volume : Measure (Vec l))

private def tensorValueCLM (A : LinkAtlas l Γ) (b s : ℕ)
    (i : Fin A.count) (a : Fin b → Fin d) : LinkTensorSobolev A b s →L[ℝ] ChartLp l d :=
  (PiLp.proj 2 (fun _ : LinkTensorJetIndex A b s => ChartLp l d)
    ⟨⟨0, Nat.zero_lt_succ s⟩, (i, a)⟩).comp (linkTensorSobolevSubspace A b s).subtypeL

private def scalarJetCLM (A : LinkAtlas l Γ) {j : ℕ} (hj : j ≤ s)
    (i : Fin A.count) (a : Fin j → Fin d) : LinkSobolev A s →L[ℝ] ChartLp l d :=
  (PiLp.proj 2 (fun _ : LinkJetIndex A s => ChartLp l d)
    ⟨⟨j, Nat.lt_succ_of_le hj⟩, (i, a)⟩).comp (linkSobolevSubspace A s).subtypeL

private def cellRestrict (A : LinkAtlas l Γ) (i : Fin A.count) :
    ChartLp l d →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict (A.integrationCell i)) :=
  LpToLpRestrictCLM (Vec l) (Vec d) ℝ volume 2 (A.integrationCell i)

private theorem cellRestrict_eq_iff (A : LinkAtlas l Γ) (i : Fin A.count) (f g : ChartLp l d) :
    cellRestrict A i f = cellRestrict A i g ↔
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i → f x = g x := by
  let D := A.integrationCell i
  have hD : MeasurableSet D := A.measurableSet_integrationCell i
  have hf := LpToLpRestrictCLM_coeFn ℝ D f
  have hg := LpToLpRestrictCLM_coeFn ℝ D g
  constructor
  · intro h
    apply (ae_restrict_iff' hD).mp
    filter_upwards [hf, hg] with x hfx hgx
    change (cellRestrict A i f) x = f x at hfx
    change (cellRestrict A i g) x = g x at hgx
    rw [← hfx, ← hgx, h]
  · intro h
    apply Lp.ext
    filter_upwards [hf, hg, (ae_restrict_iff' hD).mpr h] with x hfx hgx hx
    change (cellRestrict A i f) x = f x at hfx
    change (cellRestrict A i g) x = g x at hgx
    exact hfx.trans (hx.trans hgx.symm)

private theorem tangentialConvolve_eq_of_eqOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (ℓ : ℝ) (K : Vec n → ℝ)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {u v : Point n → E}
    (he : EqOn u v (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    tangentialConvolve ℓ K u p = tangentialConvolve ℓ K v p := by
  unfold tangentialConvolve
  apply setIntegral_congr_fun measurableSet_closedBall
  intro a ha
  have ha' : ‖a‖ ≤ ℓ := by simpa only [Metric.mem_closedBall, dist_zero_right] using ha
  have hfit' : ‖a‖ + 1 * R ≤ S := by
    rw [one_mul]
    exact (add_le_add ha' (le_refl R)).trans hfit
  change K a • u (spineRescale a 1 p) = K a • v (spineRescale a 1 p)
  rw [he (mapsTo_spineRescale_cylinder a zero_lt_one hfit' hp)]

private theorem map_tangentialConvolve_eq_of_eqOn {E F W : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (L : E →L[ℝ] W) (J : F →L[ℝ] W) (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K)
    {R S : ℝ} (hfit : ℓ + R ≤ S) {u : Point n → E} {v : Point n → F}
    (hu : ContinuousOn u (cylinder n S)) (hv : ContinuousOn v (cylinder n S))
    (he : EqOn (L ∘ u) (J ∘ v) (cylinder n S)) {p : Point n} (hp : p ∈ cylinder n R) :
    L (tangentialConvolve ℓ K u p) = J (tangentialConvolve ℓ K v p) := by
  rw [tangentialConvolve_apply_clm ℓ K hK hfit L hu hp,
    tangentialConvolve_apply_clm ℓ K hK hfit J hv hp]
  exact tangentialConvolve_eq_of_eqOn ℓ K hfit he hp

private def axialMixedCoefficient (j : Fin (n + 1)) : ℝ := if j = 0 then 1 else 0

set_option maxHeartbeats 1000000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- Average the supplied conical tensor witnesses. Their chart equalities are
transported in the restricted chart L² spaces, with no choice of new tensor
representatives on the overlap. -/
theorem has_cone_angular_blocks_tangentialConvolve
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (ℓ : ℝ) (K : Vec n → ℝ) (hK : Continuous K) {R S : ℝ} (hfit : ℓ + R ≤ S)
    {z q : Point n → LinkSobolev A s} (hz : ContDiffOn ℝ 1 z (cylinder n S))
    (hq : ContinuousOn q (cylinder n S))
    {U : Point n → LinkTensorSobolev A 1 s}
    {M : Point n → PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)}
    {H : Point n → LinkTensorSobolev A 2 s}
    (hU : ContinuousOn U (cylinder n S)) (hM : ContinuousOn M (cylinder n S))
    (hH : ContinuousOn H (cylinder n S))
    (hBlocks : ∀ p ∈ cylinder n S, has_cone_angular_blocks A hs z q p (U p) (M p) (H p)) :
    ∀ p ∈ cylinder n R, has_cone_angular_blocks A hs
      (tangentialConvolve ℓ K z) (tangentialConvolve ℓ K q) p
      (tangentialConvolve ℓ K U p) (tangentialConvolve ℓ K M p) (tangentialConvolve ℓ K H p) := by
  let : CompleteSpace (LinkSobolev A s) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A s : Set (LinkJetL2 A s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 1 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 1 s : Set (LinkTensorJetL2 A 1 s))).completeSpace_coe
  let : CompleteSpace (LinkTensorSobolev A 2 s) :=
    (isClosed_closure : IsClosed (linkTensorSobolevSubspace A 2 s : Set (LinkTensorJetL2 A 2 s))).completeSpace_coe
  let _ : NormedSpace ℝ (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
    PiLp.normedSpace 2 ℝ (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)
  let _ : CompleteSpace (PiLp 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)) :=
    PiLp.completeSpace 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s)
  intro p hp i
  let P := cellRestrict A i
  let T₁ := tensorValueCLM A 1 s i
  let T₂ := tensorValueCLM A 2 s i
  let J₁ := scalarJetCLM A (show 1 ≤ s by omega) i
  let J₂ := scalarJetCLM A hs i
  let Lg := metricLinkTensorCLM A hsphere s
  let D (j : Fin (n + 1)) := dirDeriv (coordDir n j) z
  let Dr := dirDeriv (radialDir n) z
  let Dc (j : Fin (n + 1)) := dirDeriv (coordDir n j) (tangentialConvolve ℓ K z) p
  let Drc := dirDeriv (radialDir n) (tangentialConvolve ℓ K z) p
  let qc := tangentialConvolve ℓ K q p
  have hD (j : Fin (n + 1)) : ContinuousOn (D j) (cylinder n S) :=
    continuousOn_dirDeriv_of_contDiffOn hz (coordDir n j)
  have hDr : ContinuousOn Dr (cylinder n S) := continuousOn_dirDeriv_of_contDiffOn hz (radialDir n)
  have hUc (a : Fin 1 → Fin d) : P (T₁ a (tangentialConvolve ℓ K U p)) = P (J₁ a qc) := by
    refine map_tangentialConvolve_eq_of_eqOn (P.comp (T₁ a)) (P.comp (J₁ a)) ℓ K hK hfit hU hq ?_ hp
    intro x hx
    apply (cellRestrict_eq_iff A i _ _).mpr
    filter_upwards [hBlocks x hx i] with y hy
    intro hy'
    exact (hy hy').1 a
  have hMc (j : Fin (n + 1)) (a : Fin 1 → Fin d) :
      P (T₁ a (tangentialConvolve ℓ K M p j)) =
        P (J₁ a (Dc j) - axialMixedCoefficient j • J₁ a qc) := by
    let b := axialMixedCoefficient j
    let Dsub (x : Point n) := D j x - b • q x
    have hDsub : ContinuousOn Dsub (cylinder n S) := (hD j).sub (hq.const_smul b)
    have hSub : tangentialConvolve ℓ K Dsub p = Dc j - b • qc := by
      change tangentialConvolve ℓ K (fun x => D j x - b • q x) p = _
      rw [tangentialConvolve_sub ℓ K hK hfit (u := D j) (v := fun x => b • q x)
          (hD j) (hq.const_smul b) hp,
        tangentialConvolve_radial_smul ℓ K (fun _ => b) q p]
      exact congrArg (fun w => w - b • qc) (dirDeriv_tangentialConvolve ℓ K hK hfit _ hz hp).symm
    have hEq : P (T₁ a (tangentialConvolve ℓ K M p j)) = P (J₁ a (tangentialConvolve ℓ K Dsub p)) := by
      let L := (P.comp (T₁ a)).comp (PiLp.proj 2 (fun _ : Fin (n + 1) => LinkTensorSobolev A 1 s) j)
      refine map_tangentialConvolve_eq_of_eqOn L (P.comp (J₁ a)) ℓ K hK hfit hM hDsub ?_ hp
      intro x hx
      apply (cellRestrict_eq_iff A i _ _).mpr
      change ∀ᵐ y ∂(volume : Measure (Vec l)), y ∈ A.integrationCell i →
        T₁ a (M x j) y = J₁ a (Dsub x) y
      rw [show J₁ a (Dsub x) = J₁ a (D j x) - b • J₁ a (q x) from by simp only [Dsub, map_sub, map_smul]]
      filter_upwards [hBlocks x hx i, Lp.coeFn_sub (J₁ a (D j x)) (b • J₁ a (q x)),
        Lp.coeFn_smul b (J₁ a (q x))] with y hy hys hyb
      intro hy'
      have h := (hy hy').2.1 j a
      change T₁ a (M x j) y = J₁ a (D j x) y - if j = 0 then J₁ a (q x) y else 0 at h
      change (b • J₁ a (q x)) y = b • J₁ a (q x) y at hyb
      rw [hys]
      change T₁ a (M x j) y = J₁ a (D j x) y - (b • J₁ a (q x)) y
      rw [hyb]
      by_cases hj : j = 0 <;> simpa only [b, axialMixedCoefficient, hj,
        ite_true, ite_false, one_smul, zero_smul] using h
    rw [hEq, hSub, map_sub, map_smul]
  have hHc (a : Fin 2 → Fin d) : P (T₂ a (tangentialConvolve ℓ K H p)) =
      P (J₂ a qc + T₂ a (Lg Drc)) := by
    let F (x : Point n) := P (J₂ a (q x))
    let G (x : Point n) := P (T₂ a (Lg (Dr x)))
    have hF : ContinuousOn F (cylinder n S) :=
      (P.comp (J₂ a)).continuous.comp_continuousOn hq
    have hG : ContinuousOn G (cylinder n S) :=
      ((P.comp (T₂ a)).comp Lg).continuous.comp_continuousOn hDr
    have he : EqOn ((P.comp (T₂ a)) ∘ H) (fun x => F x + G x) (cylinder n S) := by
      intro x hx
      change P (T₂ a (H x)) = P (J₂ a (q x)) + P (T₂ a (Lg (Dr x)))
      rw [← map_add]
      apply (cellRestrict_eq_iff A i _ _).mpr
      filter_upwards [hBlocks x hx i, Lp.coeFn_add (J₂ a (q x)) (T₂ a (Lg (Dr x))),
        linkTensorValueComponent_metricLinkTensorCLM A hsphere (Dr x) i a] with y hy hya hym
      intro hy'
      rw [hya]
      have hm := hym hy'
      change T₂ a (Lg (Dr x)) y = _ at hm
      change T₂ a (H x) y = J₂ a (q x) y + T₂ a (Lg (Dr x)) y
      rw [hm]
      exact (hy hy').2.2 a
    rw [show P (J₂ a qc + T₂ a (Lg Drc)) = P (J₂ a qc) + P (T₂ a (Lg Drc)) from map_add _ _ _]
    have hv := tangentialConvolve_apply_clm ℓ K hK hfit (P.comp (T₂ a)) hH hp
    change P (T₂ a (tangentialConvolve ℓ K H p)) = tangentialConvolve ℓ K ((P.comp (T₂ a)) ∘ H) p at hv
    rw [hv, tangentialConvolve_eq_of_eqOn ℓ K hfit he hp, tangentialConvolve_add ℓ K hK hfit hF hG hp]
    have hF' := tangentialConvolve_apply_clm ℓ K hK hfit (P.comp (J₂ a)) hq hp
    have hG' := tangentialConvolve_apply_clm ℓ K hK hfit ((P.comp (T₂ a)).comp Lg) hDr hp
    change P (J₂ a qc) = tangentialConvolve ℓ K F p at hF'
    change P (T₂ a (Lg (tangentialConvolve ℓ K Dr p))) = tangentialConvolve ℓ K G p at hG'
    have hDr' : Drc = tangentialConvolve ℓ K Dr p :=
      dirDeriv_tangentialConvolve ℓ K hK hfit (radialDir n) hz hp
    rw [← hF', ← hG', hDr']
  have hUae (a : Fin 1 → Fin d) := (cellRestrict_eq_iff A i _ _).mp (hUc a)
  have hMae (j : Fin (n + 1)) (a : Fin 1 → Fin d) :
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        T₁ a (tangentialConvolve ℓ K M p j) x =
          J₁ a (Dc j) x - if j = 0 then J₁ a qc x else 0 := by
    let b := axialMixedCoefficient j
    filter_upwards [(cellRestrict_eq_iff A i _ _).mp (hMc j a),
      Lp.coeFn_sub (J₁ a (Dc j)) (b • J₁ a qc), Lp.coeFn_smul b (J₁ a qc)] with x hx hxs hxb
    intro hx'
    change (b • J₁ a qc) x = b • J₁ a qc x at hxb
    rw [hx hx', hxs]
    change J₁ a (Dc j) x - (b • J₁ a qc) x = _
    rw [hxb]
    by_cases hj : j = 0 <;> simp only [b, axialMixedCoefficient, hj, ite_true, ite_false, zero_smul, one_smul]
  have hHae (a : Fin 2 → Fin d) :
      ∀ᵐ x ∂(volume : Measure (Vec l)), x ∈ A.integrationCell i →
        T₂ a (tangentialConvolve ℓ K H p) x = J₂ a qc x +
          ⟪(projectedTangentCoord (A.param i x) (a 0)).val,
            (projectedTangentCoord (A.param i x) (a 1)).val⟫_ℝ •
          linkJetComponent A Drc 0 (Nat.zero_le s) i Fin.elim0 x := by
    filter_upwards [(cellRestrict_eq_iff A i _ _).mp (hHc a), Lp.coeFn_add (J₂ a qc) (T₂ a (Lg Drc)),
      linkTensorValueComponent_metricLinkTensorCLM A hsphere Drc i a] with x hx hxa hxm
    intro hx'
    have hm := hxm hx'
    change T₂ a (Lg Drc) x = _ at hm
    rw [hx hx', hxa]
    change J₂ a qc x + T₂ a (Lg Drc) x = _
    rw [hm]
  filter_upwards [ae_all_iff.mpr hUae, ae_all_iff.mpr (fun j => ae_all_iff.mpr (hMae j)),
    ae_all_iff.mpr hHae] with x hxU hxM hxH
  intro hx
  exact ⟨fun a => hxU a hx, fun j a => hxM j a hx, fun a => hxH a hx⟩

end

end Schauder.Analyticity
