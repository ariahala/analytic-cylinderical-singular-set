import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceFixedModelGaugeData
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalFamilyComparison
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessGaugeRegularImage

/-! # The gauge zero on the horizontal Simon witness -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff NNReal Topology

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- Uniform gauge data for any chart-small height on the comparison cover.
The caller caps the trial and physical root radii, the horizontal chart
tolerance, and the preconditioned Jacobian and center margins. The two
horizontal Simon comparison heights satisfy the same chart tolerance, so
the common solve applies to both, or to an already chosen comparison
with those bounds. -/
theorem SimonLinkFamilyAgreement.exists_unitAnnulusGaugeZeroComparisonData
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkdim : k = l + 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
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
    (hidx : ∀ j, D.index j = (annularChartCover A).index (parent j))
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
    ∃ B : ℕ → ℝ, (∀ N, 0 ≤ B N) ∧
    ∀ q : ℝ≥0, 0 < q → (q : ℝ) ≤ 1 / 2 →
    ∀ Rmax ηmax smax : ℝ, 0 < Rmax → 0 < ηmax → 0 < smax →
    ∃ R η ε₀ displacement ζ inverseBound s : ℝ,
      0 < R ∧ R ≤ Rmax ∧ 0 < η ∧ η ≤ ηmax ∧ η ≤ 1 / 8 ∧
      0 < ε₀ ∧ 0 ≤ displacement ∧ 0 < ζ ∧ 0 ≤ inverseBound ∧
      0 < s ∧ s ≤ smax ∧ closedBall 0 R ⊆ U ∧
      (∀ u : UnitAnnulusPhysicalBase Γ n → Vec d,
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
              unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f t)) = 0) ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n))
        (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ →
        ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
          let L := fderiv ℝ Φ y
          let θ := linkDirection (v (b y).val)
          ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            IsHorizontalSimonPatch A θ L (Φ y, y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k + n) (weight M).support)
              ρ (bound 2 (1 / 2) * ε * ρ ^ σ) h ∧
            (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h s ∧
              UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
                (tangentHorizontalHeight L θ) s) ∧
            HorizontalSimonHolderComparison C h L θ B (ε * ρ ^ σ) ∧
            (∀ j, UnitAnnulusHorizontalChartSmall A (D.index j) (G j) h s ∧
              UnitAnnulusHorizontalChartSmall A (D.index j) (G j) (tangentHorizontalHeight L θ) s) ∧
            ∀ (x : UnitAnnulusPhysicalBase Γ n), x.1 ∈ Icc (7 / 8) (11 / 8) → ‖x.2.2‖ ≤ 1 →
              ∀ (t : Trial) (z : UnitAnnulusPhysicalRoot Γ),
                z ∈ ball (unitAnnulusPhysicalModel x) η →
                UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 x z →
                (Φ y, y) + ρ • (t.1 + x.1 • Θ (t.2, x.2.1) +
                    T (t.2, x.2.1) z.2.2, x.2.2) ∈
                  splitCoords d n '' regularSet (k + n) (weight M).support := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let v := fun a => holderHeightSection C₀ (V a)
  obtain ⟨B, hB, hComparison⟩ :=
    SimonLinkFamilyAgreement.exists_horizontalHolderComparison_with_regular
      chart n hsphere K hK bound hU h0 v hΘ
  refine ⟨B, hB, ?_⟩
  intro q hq₀ hqhalf Rmax ηmax smax hRmax hηmax hsmax
  obtain ⟨R,η,displacement,ζ,Kinv,s,hR,hRcap,hη,hηcap,hηsmall,hdis,hζ,hKinv,hs,hscap,hRU,hSolve⟩ :=
    exists_fixedModelGaugeZeroData n hsphere hcone hk hkdim C₀ hα V hv₀ hV hU h0 hΘ hT
      D parent hCore q hq₀ hqhalf Rmax ηmax smax hRmax hηmax hsmax
  obtain ⟨ε₀,hε₀,hWitness⟩ := hComparison s hs
  refine ⟨R,η,ε₀,displacement,ζ,Kinv,s,hR,hRcap,hη,hηcap,hηsmall,hε₀,hdis,hζ,hKinv,hs,
    hscap,hRU,hSolve,?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨h, hPatch, hSmallOuter, hHolder, hRegular⟩ :=
    hWitness σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  refine ⟨h, hPatch, hSmallOuter, hHolder, ?_, ?_⟩
  · intro j
    rw [hidx j]
    exact hSmallOuter (parent j)
  · intro x hr hY t z hz hRoot
    exact hRoot.mem_regular_of_horizontal hz hηsmall hr hY hRegular

set_option maxHeartbeats 4200000 in
set_option synthInstance.maxHeartbeats 100000 in
/-- The actual normal displacements of the horizontal comparison witness
have a unique gauge zero on a common closed trial ball. The standing
cone hypotheses give translation injectivity. On that same ball, the
actual moment derivative is invertible with a uniform inverse bound. -/
theorem SimonLinkFamilyAgreement.exists_unitAnnulusGaugeZero
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hcone : is_minimal_cone_link A) (hk : 2 ≤ k) (hkdim : k = l + 1)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ)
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
        (U ×ˢ (A.param i).source)) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let Trial := Vec d × ↥(linkDegreeOneSubspace A k)
    let Moment := ↥(unitAnnulusTranslationMomentSubspace A hsphere) × ↥(linkDegreeOneSubspace A k)
    let htranslation := linkTranslationJetLinear_injective_of_minimalConeLink A (by omega) hcone hsphere
    let C := annularChartCover A
    let v := fun a => holderHeightSection C₀ (V a)
    let Θ := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkDirection (v p.1) p.2
    let T := fun p : ↥(linkDegreeOneSubspace A k) × Γ => linkPolarNormalTransportAt (v p.1) p.2
    ∃ (D : AnnularChartCover A) (G : Fin D.count → Set (ℝ × Vec l × Vec n))
      (B : ℕ → ℝ) (R η ε₀ displacement ζ inverseBound : ℝ),
      (∀ j, IsOpen (G j)) ∧ (∀ j, unitAnnulusClosedChartCore D j (1 / 2) 2 1 ⊆ G j) ∧
      (∀ N, 0 ≤ B N) ∧ 0 < R ∧ 0 < η ∧ 0 < ε₀ ∧ 0 ≤ displacement ∧ 0 < ζ ∧
      0 ≤ inverseBound ∧ closedBall 0 R ⊆ U ∧
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d + n))
        (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ →
        ∀ y ∈ ball 0 τ, ∀ ρ : ℝ, 0 < ρ → ρ < τ / 16 →
          ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            IsHorizontalSimonPatch A (linkDirection (v (b y).val)) (fderiv ℝ Φ y)
              (Φ y, y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k + n) (weight M).support)
              ρ (bound 2 (1 / 2) * ε * ρ ^ σ) h ∧
            HorizontalSimonHolderComparison C h (fderiv ℝ Φ y) (linkDirection (v (b y).val))
              B (ε * ρ ^ σ) ∧
            (∀ x ∈ unitAnnulusClosedPhysicalCore Γ n (1 / 2) 2 1,
              ∀ t ∈ closedBall (0 : Trial) R, ∃! z : UnitAnnulusPhysicalRoot Γ,
                z ∈ ball (unitAnnulusPhysicalModel x) η ∧
                  UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 x z) ∧
            ∀ (r : ℝ) (hr : r ∈ Icc (1 / 2 : ℝ) 2), ∀ Y ∈ closedBall (0 : Vec n) 1,
              ∃ (f : Trial → C(Γ, Vec d)) (df : Trial → C(Γ, Trial →L[ℝ] Vec d)),
                (∀ t ∈ closedBall (0 : Trial) R,
                  let dM := (unitAnnulusGaugeMoments A hsphere k).comp
                    ((linkContinuousJetL A).comp (continuousMapPointwiseLinear (df t)))
                  let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation
                    ((by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1)
                  HasFDerivAt (fun a => unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f a)))
                    dM t ∧ ‖dM - unitAnnulusGaugeModelL A hsphere k r‖ ≤ ‖linkContinuousJetL A‖ * ζ ∧
                  ‖L.symm.toContinuousLinearMap.comp dM - ContinuousLinearMap.id ℝ Trial‖ ≤ 1 / 2 ∧
                  ∃ E : Trial ≃L[ℝ] Moment, E.toContinuousLinearMap = dM ∧
                    ‖E.symm.toContinuousLinearMap‖ ≤ inverseBound) ∧
                (∀ t ∈ closedBall (0 : Trial) R, ∀ θ : Γ,
                  ∀ z ∈ ball (unitAnnulusPhysicalModel (r, θ, Y)) η,
                    UnitAnnulusPhysicalIsRoot Θ T h t.1 t.2 (r, θ, Y) z → f t θ = z.2.2) ∧
                (∀ θ : Γ, ‖f 0 θ‖ ≤ displacement) ∧
                (let L := unitAnnulusGaugeModelEquiv A hsphere k r htranslation
                    ((by norm_num : 0 < (1 / 2 : ℝ)).trans_le hr.1)
                 ‖L.symm (unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f 0)))‖ ≤ R / 2) ∧
                ∃! t : Trial, t ∈ closedBall 0 R ∧
                  unitAnnulusGaugeMoments A hsphere k (linkContinuousJetL A (f t)) = 0 := by
  let C := annularChartCover A
  obtain ⟨D, parent, hidx, hCore⟩ := C.exists_inner_horizontal_cover n
  let G : Fin D.count → Set (ℝ × Vec l × Vec n) := fun j => witnessHorizontalDomain C (parent j)
  obtain ⟨B, hB, hData⟩ :=
    SimonLinkFamilyAgreement.exists_unitAnnulusGaugeZeroComparisonData chart n hsphere
      hcone hk hkdim K hK bound C₀ hα V hv₀ hV hU h0 hΘ hT D parent hidx hCore
  obtain ⟨R, η, ε₀, displacement, ζ, inverseBound, _, hR, _, hη, _, _, hε₀,
    hDisp, hζ, hInv, _, _, hRU, hSolve, hWitness⟩ :=
    hData (1 / 2) (by norm_num) (by norm_num) 1 1 1 one_pos one_pos one_pos
  have hTrial : closedBall (0 : Vec d × ↥(linkDegreeOneSubspace A k)) R ⊆ ball 0 (2 * R) :=
    closedBall_subset_ball (by linarith only [hR])
  refine ⟨D, G, B, R, η, ε₀, displacement, ζ, inverseBound, fun j => isOpen_witnessHorizontalDomain C (parent j),
    hCore, hB, hR, hη, hε₀, hDisp, hζ, hInv, hRU, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨h, hPatch, _, hHolder, hSmall, _⟩ :=
    hWitness σ τ ε M Φ b hσ hτ hτ₁ hε hsmall hSimon hAgree y hy ρ hρ hρτ
  obtain ⟨hRoots, hFields⟩ := hSolve h (fun j => (hSmall j).1)
  refine ⟨h, hPatch, hHolder, fun x hx t ht => hRoots x hx t (hTrial ht), ?_⟩
  intro r hr Y hY
  obtain ⟨f, df, hd, hm, hc, hCenter, hZero⟩ := hFields r hr Y hY
  have hhalf : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  refine ⟨f, df, ?_, fun t ht => hm t (hTrial ht), hc, ?_, hZero⟩
  · intro t ht
    simpa only [hhalf] using hd t ht
  · simpa only [hhalf, div_mul_eq_mul_div, one_mul] using hCenter

end Schauder.Analyticity
