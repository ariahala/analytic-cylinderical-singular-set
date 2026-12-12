import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonFrozenProfileBounds
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessAnnularFamily
import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceFrozenTangentLipschitz

/-! # Hölder dependence of the frozen physical slice on the Simon spine -/

namespace Schauder.Analyticity

open Set Metric

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]

private theorem IsFrozenSimonProfile.eq_of_smallTangentGauge {chart : NormalizedLinkChart A k}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
    {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η R' η' : ℝ} {y : Vec n}
    {q q' : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)} {χ χ' : SmoothNormalSection A}
    (hq : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    (ht : q'.IsSmallTangentGauge hsphere v (fderiv ℝ Φ y,(b y).val) R' η')
    (hc : ∀ θ, (χ'.val θ).val = q'.normal θ)
    (hmatch : (chart.height (b y)).val = v (b y).val) (hR : R' ≤ R) (hη : η' ≤ η) :
    (q'.center,q'.label) = (q.center,q.label) ∧ χ' = χ := by
  obtain ⟨hg,hn⟩ := hq.2.2.2.2 q' (ball_subset_ball hR ht.trial) (by rw [hmatch]; exact ht.normalized)
    (fun θ => ball_subset_ball hη (ht.near θ))
  exact ⟨hg,Subtype.ext (funext fun θ => Subtype.ext ((hc θ).trans
    ((congrArg (fun w : C(Γ,Vec d) => w θ) hn).trans (hq.2.2.2.1 θ).symm)))⟩

omit [CompactSpace Γ] in
set_option cleanup.letToHave false in
set_option maxHeartbeats 2600000 in
/-- The same normalized tangent slices that occur in the physical annular estimates
satisfy the four frozen Hölder bounds of Corollary 2.8. Their constants and smallness
threshold are fixed before the surface, every Sobolev order uses the same profiles,
and this estimate uses only the tilt and link parameter control. -/
theorem SimonData.exists_solvedAnnularSliceFamily_with_frozenHolder_and_model
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      HasSimonGaugeModelGeometry A hsphere k n U v ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ,
      0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1/8 ∧ η ≤ δ/64 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∀ raw : (c : SimonAnnularCenter n τ) → SimonAnnularGraph chart M Φ b bounds ε σ c.val,
            Nonempty (SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw) := by
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let B := ↥(linkDegreeOneSubspace A k)
  let X := (Vec n →L[ℝ] Vec d) × B
  obtain ⟨U,v,hU,h0,hv,⟨D,parent,hi,hgeom⟩,Cs,hCs,C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,ε₁,hε₁,hdata⟩ :=
    SimonData.exists_solvedAnnularSliceFamily chart n hsphere hk hl hcone hint K hK bounds
  obtain ⟨R',η',r,_,hR',_,hη',hr,Cg,hCg,J,hJ,hsolve,hlip⟩ :=
    hgeom.exists_lipschitz_frozenTangentGauges hsphere hk hl hcone hU h0 hv hi hR hη
  let H (s : ℕ) := (J (s+2) + 2*Cg)*K
  have hH (s) : 0 ≤ H s := mul_nonneg (add_nonneg (hJ _) (by positivity)) hK.le
  refine ⟨U,v,hU,h0,hv,⟨D,parent,hi,hgeom⟩,Cs,fun s => H s+K,fun s => ⟨hCs s,add_nonneg (hH s) hK.le⟩,
    C,hC,R,η,δ,hR,hη,hδ,hδ₈,hηδ,min ε₁ (r/K),lt_min hε₁ (div_pos hr hK),?_⟩
  intro σ τ ε M Φ b hσ hτ hτ₂ hε hsmall hs
  obtain ⟨hag,q,χ,hq,hF⟩ := hdata σ τ ε M Φ b hσ hτ hτ₂ hε (hsmall.trans (min_le_left _ _)) hs
  have hdouble : ball (0 : Vec n) τ ⊆ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ])
  have hτ₁ : τ ≤ 1 := by linarith only [hτ₂,hτ]
  let t (y : ball (0 : Vec n) τ) : X := (fderiv ℝ Φ y.val,(b y.val).val)
  have hdiff (y z : ball (0 : Vec n) τ) : ‖t y-t z‖ ≤ K*ε*dist y.val z.val ^ σ :=
    hs.parameters_holder y.val (hdouble y.property) z.val (hdouble z.property)
  have ht (y : ball (0 : Vec n) τ) : t y ∈ closedBall (0 : X) r := by
    have h := hs.parameters_holder y.val (hdouble y.property) 0 (mem_ball_self (by positivity))
    rw [hs.tilt_zero,hs.link_zero] at h
    change ‖t y - 0‖ ≤ _ at h
    rw [sub_zero] at h
    have he := (le_div_iff₀ hK).mp (hsmall.trans (min_le_right _ _))
    apply mem_closedBall_zero_iff.mpr
    exact (h.trans (mul_le_of_le_one_right (mul_nonneg hK.le hε)
      (Real.rpow_le_one dist_nonneg ((mem_ball.mp y.property).le.trans hτ₁) hσ))).trans
      (by simpa only [mul_comm] using he)
  choose q' χ' hq' hχ' using fun y : ball (0 : Vec n) τ => hsolve (t y) (ht y)
  have heq (y) := (hq y).eq_of_smallTangentGauge (hq' y) (hχ' y)
    (hag.height_eq y.val (hdouble y.property)) hR' hη'
  refine ⟨hag,q,χ,hq,?_,hF⟩
  intro s
  apply frozenSimonHolderEstimate_of_increments hs hag hτ hτ₁ hσ hK.le hε hR hη q χ hq s (hH s)
  intro y z
  obtain ⟨hg,hw⟩ := hlip (t z) (ht z) (t y) (ht y) (q' z) (q' y) (χ' z) (χ' y)
    (hq' z) (hq' y) (hχ' z) (hχ' y)
  rw [(heq y).1,(heq z).1] at hg
  have hx := (hw (s+2)).trans (mul_le_mul_of_nonneg_left (hdiff y z) (hJ _))
  rw [(heq y).2,(heq z).2] at hx
  have hG := hg.trans (mul_le_mul_of_nonneg_left (hdiff y z) hCg)
  have ha := (norm_fst_le (((q y).center,(q y).label)-((q z).center,(q z).label))).trans hG
  have hb := (norm_snd_le (((q y).center,(q y).label)-((q z).center,(q z).label))).trans hG
  change ‖(q y).center-(q z).center‖ ≤ _ at ha
  change ‖(q y).label-(q z).label‖ ≤ _ at hb
  exact (add_le_add (add_le_add hx ha) hb).trans_eq (by dsimp [H]; ring)

omit [CompactSpace Γ] in
/-- The common frozen profiles and their Hölder bounds across all annuli. -/
theorem SimonData.exists_solvedAnnularSliceFamily_with_frozenHolder
    (chart : NormalizedLinkChart A k) (n : ℕ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (hint : DegreeOneIntegrable A k)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
    let B := ↥(linkDegreeOneSubspace A k)
    ∃ (U : Set B) (v : B → NormalSection Γ), IsOpen U ∧ (0 : B) ∈ U ∧ v 0 = 0 ∧
      ∃ Cs Hs : ℕ → ℝ, (∀ s, 0 ≤ Cs s ∧ 0 ≤ Hs s) ∧ ∃ C ≥ 0, ∃ R η δ : ℝ,
      0 < R ∧ 0 < η ∧ 0 < δ ∧ δ ≤ 1/8 ∧ η ≤ δ/64 ∧ ∃ ε₀ > 0,
      ∀ (σ τ ε : ℝ) (M : VarifoldMeasure (d+n)) (Φ : Vec n → Vec d) (b : Vec n → chart.domain),
        0 ≤ σ → 0 < τ → 2*τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ → SimonData chart M Φ b σ τ K ε bounds →
        SimonLinkFamilyAgreement chart U v b τ ∧
        ∃ (q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ B) (χ : ball (0 : Vec n) τ → SmoothNormalSection A),
          (∀ y, IsFrozenSimonProfile chart hsphere Φ b v R η y.val (q y) (χ y)) ∧
          (∀ s, FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (Hs s * ε)) ∧
          ∀ raw : (c : SimonAnnularCenter n τ) → SimonAnnularGraph chart M Φ b bounds ε σ c.val,
            Nonempty (SimonAnnularSliceFamily chart hsphere M Φ b v bounds σ τ ε R η δ C Cs q raw) := by
  obtain ⟨U,v,hU,h0,hv,_,h⟩ := SimonData.exists_solvedAnnularSliceFamily_with_frozenHolder_and_model chart n hsphere hk hl hcone hint K hK bounds
  exact ⟨U,v,hU,h0,hv,h⟩

end Schauder.Analyticity
