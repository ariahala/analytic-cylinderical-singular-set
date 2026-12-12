import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.SimonWitnessNormalizedSlice
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.NonlinearSliceWeightedGaugeFields

/-! # Comparison with the frozen tilted-cylinder slice -/

namespace Schauder.Analyticity

open Metric Set
open scoped ContDiff

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

set_option cleanup.letToHave false in
/-- On the whole normalized annulus the tangent-cylinder member of the solved
comparison is the physical similarity of its unit slice, with the unique physical root
in the common model neighborhood at every angle. Its horizontal radius
scales, its horizontal angle and link label stay fixed, and its center and
normal displacement follow the tilt and dilation. One unit slice works at every
rescaling radius about the given spine point. The weighted radius and
spine estimates compare the witness directly to these explicit fields. -/
theorem SimonData.exists_frozenTangentSlice
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bound : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    let S := unitAnnulusNormalizedBase n
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ R η : ℝ, 0 < R ∧ 0 < η ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bound →
        SimonLinkFamilyAgreement chart U v b τ ∧ ∀ y ∈ ball 0 τ,
        let L := fderiv ℝ Φ y
        let θ := linkDirection (chart.height (b y)).val
        let Θ := fun q : B × Γ => linkDirection (v q.1) q.2
        let T := fun q : B × Γ => linkPolarNormalTransportAt (v q.1) q.2
        ∃ q : PhysicalAngularSlice Γ B,
          q.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L θ) 1 0 ∧
          ∀ ρ : ℝ, 0 < ρ → ρ < τ/16 → ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
            IsHorizontalSimonPatch A θ L (Φ y,y) (splitCoords d n '' (weight M).support)
              (splitCoords d n '' regularSet (k+n) (weight M).support)
              ρ (bound 2 (1/2) * ε * ρ ^ σ) h ∧
            ∃ (g : Point n → Vec d × B) (w : Point n → C(Γ, Vec d)),
              ContDiffOn ℝ ∞ g S ∧ ContDiffOn ℝ ∞ w S ∧
              (∀ e ∈ S,
                let qK := q.similarity (L e.2) e.1
                (qK.center, qK.label) ∈ ball 0 R ∧ g e ∈ ball 0 R ∧
                qK.IsNormalized A hsphere k Θ T (tangentHorizontalHeight L θ) e.1 e.2 ∧
                (∀ ξ : Γ, let x : UnitAnnulusPhysicalBase Γ n := (e.1, ξ, e.2)
                  let z : UnitAnnulusPhysicalRoot Γ := (qK.horizontalRadius ξ, qK.horizontalAngle ξ, qK.normal ξ)
                  z ∈ ball (unitAnnulusPhysicalModel x) η ∧
                  ∀ z' ∈ ball (unitAnnulusPhysicalModel x) η,
                    UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L θ) qK.center qK.label x z' →
                      z' = z) ∧
                ∃ q₁ : PhysicalAngularSlice Γ B, (q₁.center, q₁.label) = g e ∧ q₁.normal = w e ∧
                  q₁.IsNormalized A hsphere k Θ T h e.1 e.2) ∧
              ∀ α : ℝ, 0 ≤ α → α ≤ 1 →
                WeightedNormalizedSliceBounds (fun e => (L e.2 + e.1 • q.center, q.label)) g
                  (fun e => e.1 • q.normal) w α (C * (ε * ρ ^ σ)) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let S := unitAnnulusNormalizedBase n
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_ball
  have hunit : ((1, 0) : Point n) ∈ S :=
    ⟨⟨by norm_num, by norm_num⟩, mem_ball_self (by norm_num)⟩
  obtain ⟨U, v, hU, h0, hv, R, η, hR, hη, Cg, Ch, hC, ε₀, hε₀, hData⟩ :=
    SimonData.exists_normalizedTangentSliceComparison chart n hsphere hk hl hcone hint K hK bound
  obtain ⟨C, hC₀, hWeighted⟩ :=
    exists_weightedNormalizedSliceBounds (E := C(Γ, Vec d)) (B := B) n d
      (Cg 2) (Ch 2) (hC 2).1 (hC 2).2
  refine ⟨U, v, hU, h0, hv, R, η, hR, hη, C, hC₀, ε₀, hε₀, ?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  obtain ⟨hAgree, hAnnulus⟩ := hData σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hSimon
  refine ⟨hAgree, ?_⟩
  intro y hy
  let L := fderiv ℝ Φ y
  obtain ⟨_, _, gRef, _, _, _, ⟨_, _, _, _, hGeomRef, _⟩, _, q, hqRef, _, hq, hNear, _⟩ :=
    hAnnulus y hy (τ/32) (by positivity) (by linarith only [hτ])
  have hTrialRef : (q.center, q.label) ∈ ball 0 R := by
    rw [hqRef]
    exact (hGeomRef (1, 0) hunit).1
  refine ⟨q, hq, ?_⟩
  intro ρ hρ hρτ
  obtain ⟨h, hPatch, g₀, g₁, v₀, v₁, ⟨hg₀, hg₁, hv₀, hv₁, hGeom, hJets⟩, hFrozen,
    _, _, _, _, _, hUnique⟩ := hAnnulus y hy ρ hρ hρτ
  obtain ⟨hqg, hqv, hRoots⟩ := hUnique q hTrialRef hq hNear
  let gK (e : Point n) := (L e.2 + e.1 • q.center, q.label)
  let vK (e : Point n) := e.1 • q.normal
  have hG : EqOn g₀ gK S := by
    intro e he
    obtain ⟨ha, hb, _⟩ := hFrozen e he
    exact Prod.ext (ha.trans (congrArg (fun a => L e.2 + e.1 • a) (congrArg Prod.fst hqg).symm))
      (hb.trans (congrArg Prod.snd hqg).symm)
  have hV : EqOn v₀ vK S := by
    intro e he
    exact (hFrozen e he).2.2.trans (congrArg (fun z => e.1 • z) hqv.symm)
  refine ⟨h, hPatch, g₁, v₁, hg₁, hv₁, ?_, ?_⟩
  · intro e he
    obtain ⟨hTrial, hTrial₁, _, q₁, _, hq₁g, _, hq₁v, _, hq₁⟩ := hGeom e he
    have hTrialK : gK e ∈ ball 0 R := by
      rw [← hG he]
      exact hTrial
    exact ⟨hTrialK, hTrial₁, q.isNormalized_tangentCylinder A hsphere k _ _ L _ hq
      ((by norm_num : (0 : ℝ) < 3/4).trans he.1.1) e.2, hRoots e he, q₁, hq₁g, hq₁v, hq₁⟩
  · intro α hα hα₁
    obtain ⟨hg, hv', _⟩ := hJets 2 α hα hα₁
    exact hWeighted hα hα₁ (mul_nonneg hε (Real.rpow_nonneg hρ.le _))
      (hg₀.congr hG.symm) hg₁ (hv₀.congr hV.symm) hv₁
      (hg.congr_of_isOpen hS (fun e he => congrArg (g₁ e - ·) (hG he)))
      (hv'.congr_of_isOpen hS (fun e he => congrArg (v₁ e - ·) (hV he)))

end Schauder.Analyticity
