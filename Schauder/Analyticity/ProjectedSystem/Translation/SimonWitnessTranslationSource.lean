import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceAreaLift
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceCurrent
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourcePhysicalBound
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceUnit
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonWitnessAngularAdjoint

/-! # The translation source on the canonical Simon slice -/

namespace Schauder.Analyticity

open MeasureTheory Metric Module Set
open scoped ENNReal NNReal

variable {d l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
set_option maxSynthPendingDepth 5 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 150000 in
set_option maxRecDepth 1100 in
set_option maxHeartbeats 3000000 in
/-- For a fixed translation test, one canonical Simon witness realizes the angular flux,
high-mode adjoint and translation equation on the physical and unit cylinders. On the
inner physical cylinder the integrated current minus its affine Taylor part is bounded
by `A₃ * ε²` in the base Hölder norm. -/
theorem SimonData.exists_physicalTranslationSource
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ)
    (s : ℕ) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) (j : Fin (n+1)) (w : Vec d) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ) := by push_cast; linarith
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (D Dm : AnnularChartCover A) (A₁ A₂ A₃ : ℝ), 0 ≤ A₁ ∧ 0 ≤ A₂ ∧ 0 ≤ A₃ ∧
      ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ (Cs : ℕ → ℝ) (C R J D₀ μ ε₀ : ℝ), 0 < μ ∧ 0 < ε₀ ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 < σ → σ ≤ 1 → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        IsMultiplicityOneStationary (k+n) M → ∃ τ' ∈ Ioo (0 : ℝ) (τ/1024),
          SimonLinkFamilyAgreement chart U v b τ' ∧
          ∃ (q : ball (0 : Vec n) τ' → PhysicalAngularSlice Γ B)
            (S : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ' ε R C Cs q),
            (∀ p : SimonAnnularCenter n τ', (S.gauge p.val).2 ∈ U) ∧
            S.IsCanonicalAtScale μ ∧ S.EmbeddedRegularSlice (annularChartCover A) J D₀ ∧
            (∀ α : ℝ≥0, (α : ℝ) ≤ σ → S.HasAngularFluxEstimate D hk s hm α (A₁*ε) (A₂*ε^2)) ∧
            S.HasHighEquationAngularAdjoint (annularChartCover A) D hk s hs
              (by simpa only [Nat.cast_add,Nat.cast_one] using hm) ∧
            (∀ α : ℝ≥0, (α : ℝ) ≤ σ → cylHolder α (τ'/16) (fun p =>
              S.intrinsicTranslationCurrent Dm hk w j p -
                ∫ θ, simonPrecompactAngularFunction Dm (fun i x =>
                  simonTranslationCurrentAffineIntegrand A v hk (Dm.index i) x
                    (S.realizedCovariantAreaFirstJet (Dm.index i) p x) j w) θ ∂A.riemannianVolume) ≤
              ENNReal.ofReal (A₃ * ε^2)) ∧
            (∀ p : SimonAnnularCenter n τ', translationOp k (fun y => (S.gauge y).1) p.val =
              p.val.1⁻¹ • simonTranslationSource A hsphere (annularChartCover A) v hk hl hcone
                (fun y => (S.gauge y).1) (fun y => (S.gauge y).2) S.height p.val) ∧
            ∀ p ∈ cylinder n 1, translationOp k S.unitCenter p =
              p.1⁻¹ • simonTranslationSource A hsphere (annularChartCover A) v hk hl hcone
                (fun y => (S.gauge y).1) (fun y => (S.gauge y).2) S.height (spineRescale 0 (τ'/16) p) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ) := by push_cast; linarith
  obtain ⟨U,v,hU,h0,hv,hg,Cs,Hs,C₀,hCs,C,J,D₀,hC,hJ,hD,R,η,hR,hη,μ,hμ,e,he,hSlice⟩ :=
    SimonData.exists_canonicalEmbeddedInitialSlice_of_coveredAnnuli chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨D,L,hL,δ,hδ,hFlux⟩ := hg.exists_physicalAngularFluxBound chart hk hcone.1 hint s hm
  obtain ⟨Dm,r,F,hr,hF,hEval⟩ := hg.exists_translationSourceAreaLift chart hk hcone.1 hint (s+1) hm
  obtain ⟨T,hT,δT,hδT,hcurrent⟩ :=
    hasPhysicalTranslationMomentBound_of_areaLift Dm hsphere v hk s hm j w hr F hF hEval
  let Δ := min δ δT
  have hΔ : 0 < Δ := lt_min hδ hδT
  obtain ⟨f,hf,hCover⟩ := chart.exists_excess_threshold_hasCoveredSimonAnnuli (n := n) hsphere hk K hK bounds
  let W := 18*(C + Cs s) + 3*(Hs s)
  have hW : 0 ≤ W := by dsimp only [W]; positivity [(hCs s).1, (hCs s).2.1]
  have hden : 0 < W + 1 := by positivity
  let ε₀ := min (min e f) ((Δ/2)/(W+1))
  have hε₀ : 0 < ε₀ := lt_min (lt_min he hf) (div_pos (half_pos hΔ) hden)
  refine ⟨D,Dm,L*W,L*W^2,T*W^2,mul_nonneg hL hW,mul_nonneg hL (sq_nonneg W),mul_nonneg hT (sq_nonneg W),
    U,v,hU,h0,hv,hg,Cs,C,R,J,D₀,μ,ε₀,hμ,hε₀,?_⟩
  intro σ τ ε M Φ b hσ hσ₁ hτ hτ₂ hε hsml hData hM
  have hlim := hsml.trans (min_le_left (min e f) ((Δ/2)/(W+1)))
  obtain ⟨τ',hτ',hData',hAnnuli⟩ := hCover hσ hτ (by linarith only [hτ₂,hτ]) hε
    (hlim.trans (min_le_right _ _)) hData hM
  have hτ'₂ : 2*τ' ≤ 1 := by linarith only [hτ'.2,hτ₂,hτ]
  obtain ⟨hag,q,χ,hq,hFrozen,S,hlabel,hcan,hEmbed,_⟩ :=
    hSlice σ τ' ε M Φ b hσ hσ₁ hτ'.1 hτ'₂ hε (hlim.trans (min_le_left _ _)) hData' hAnnuli
  have hχ (y) (θ) : ((χ y).val θ).val = (q y).normal θ := (hq y).2.2.2.1 θ
  have hsmall : W * ε < Δ := by
    have hb := (le_div_iff₀ hden).mp (hsml.trans (min_le_right (min e f) ((Δ/2)/(W+1))))
    linarith only [hb,hε,hΔ,mul_add ε W 1,mul_comm ε W,mul_one ε]
  have hτ'₁ : τ' ≤ 1 := by linarith only [hτ'₂,hτ'.1]
  have hflux' (α : ℝ≥0) (hασ : (α : ℝ) ≤ σ) :
      S.HasAngularFluxEstimate D hk s hm α ((L*W)*ε) ((L*W^2)*ε^2) := by
    have h := hFlux S hτ'.1 hτ'₁ hασ hσ₁ hε hC (fun t => (hCs t).1) (hCs s).2.1 hχ
      (hFrozen s) (hsmall.trans_le (min_le_left _ _))
    change S.HasAngularFluxEstimate D hk s hm α (L*(W*ε)) (L*(W*ε)^2) at h
    simpa only [mul_pow,mul_assoc] using h
  refine ⟨τ',hτ',hag,q,S,hlabel,hcan,hEmbed,hflux',
    hEmbed.highEquationAngularAdjoint_of_flux hM hk hU hg hlabel hτ'.1 s hs hm
      (hflux' 0 (by simpa only [NNReal.coe_zero] using hσ.le)),?_,
    hEmbed.translationOp_eq_source hM hk hl hcone hU hg hlabel,
    fun _ hp => hEmbed.unitCenter_translationOp_eq_source hM hk hl hcone hτ'.1 hU hg hlabel hp⟩
  intro α hασ
  have hb := hcurrent S hτ'.1 hτ'₁ hασ hσ₁ hε hC (fun t => (hCs t).1) (hCs s).2.1
    hχ (hFrozen s) (hsmall.trans_le (min_le_right _ _))
  change _ ≤ ENNReal.ofReal (T * (W*ε)^2) at hb
  refine (cylHolder_congr α (τ'/16) (v := fun p => simonTranslationTaylorMoment Dm v hk j w
    (fun i => S.realizedCovariantAreaFirstJet (Dm.index i) p)) (fun p hp => ?_)).trans_le ?_
  · let c : SimonAnnularCenter n τ' := ⟨p,hp.1,ball_subset_ball (by linarith only [hτ'.1]) hp.2⟩
    exact hEmbed.intrinsicTranslationCurrent_sub_affine_eq_remainder Dm hk hU hg h0 hv c (hlabel c) j w
  · simpa only [mul_pow,mul_assoc] using hb

section

variable {n : ℕ} {hs : ∀ θ : Γ, ‖θ.val‖ = 1}
  {U : Set ↥(linkDegreeOneSubspace A k)} {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ}

set_option maxHeartbeats 1500000 in
/-- A single cover gives mixed estimates for the translation moments of the given physical
gauge family. This cover works for all base indices and transverse test vectors. -/
theorem HasSimonGaugeModelGeometry.exists_mixedBounds_translationTaylorMoment
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (chart : NormalizedLinkChart A k)
    (hk : k = l+1) (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k)
    {s : ℕ} (hs₂ : 2 ≤ s) (hm : Module.finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    ∃ D : AnnularChartCover A, ∀ (j : Fin (n+1)) (w : Vec d),
      HasMixedTranslationTaylorMomentEstimate D hs s v hk j w := by
  obtain ⟨D,r,F,hr,hF,hEval⟩ := hg.exists_translationSourceAreaLift chart hk hmin hint (s+1) hm
  exact ⟨D,fun j w => Schauder.Analyticity.exists_mixedBounds_translationTaylorMoment D hs hs₂ v hk hm j w hr F hF hEval⟩

end

end Schauder.Analyticity
