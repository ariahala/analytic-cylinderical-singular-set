import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonFullRescalingMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalCoverage
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSlicePhysicalCore

/-! # The aligned enlarged annulus in the fixed-center mass estimate -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

noncomputable section

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}

/-- The oriented ambient point represented by the aligned transverse and axial coordinates. -/
def simonAlignedToAmbient (L : Vec n →L[ℝ] Vec d) (z : Vec d × Vec n) : Vec (d + n) :=
  (splitCoords d n).symm (spineRotation L z)

/-- The inverse alignment on the centered Euclidean blow-up space. -/
def simonAmbientToAligned (L : Vec n →L[ℝ] Vec d) (x : Vec (d + n)) : Vec d × Vec n :=
  inverseSpineRotation L (splitCoords d n x)

private theorem continuous_simonAlignedToAmbient (L : Vec n →L[ℝ] Vec d) :
    Continuous (simonAlignedToAmbient L) := by
  change Continuous (fun z => (splitCoords d n).symm (spineRotation L z))
  simpa only [Function.comp_def, spineRotationCLM_apply] using
    (splitCoords d n).symm.continuous.comp (spineRotationCLM L).continuous

private theorem continuous_simonAmbientToAligned (L : Vec n →L[ℝ] Vec d) :
    Continuous (simonAmbientToAligned L) := by
  change Continuous (fun x => inverseSpineRotation L (splitCoords d n x))
  simpa only [Function.comp_def, inverseSpineRotationCLM_apply] using
    (inverseSpineRotationCLM L).continuous.comp (splitCoords d n).continuous

private theorem continuous_linkDirection_of_smoothSection (v : SmoothNormalSection A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) : Continuous (linkDirection v.val) := by
  let _ := A.chartedSpace
  let u (θ : Γ) := θ.val + (v.val θ).val
  have hu : Continuous u := continuous_subtype_val.add (SmoothNormalSection.contMDiff_ambient A v).continuous
  have hne (θ : Γ) : ‖u θ‖ ≠ 0 := by
    have hDir : ‖‖u θ‖⁻¹ • u θ‖ = 1 := by
      simpa only [linkDirection, mem_sphere, dist_zero_right, u] using
        linkDirection_mem_sphere v.val θ (hsphere θ)
    intro h
    simp [h] at hDir
  exact (hu.norm.inv₀ hne).smul hu

/-- The exact enlarged unit base of the annular comparison, placed on the
model cylinder in Euclidean blow-up coordinates. -/
def simonComparisonAnnularCore (L : Vec n →L[ℝ] Vec d) (v : NormalSection Γ) : Set (Vec (d + n)) :=
  (fun q : ℝ × Γ × Vec n => simonAlignedToAmbient L (q.1 • linkDirection v q.2.1, q.2.2)) ''
    closedAnnularBase 1

/-- The full enlarged radial and axial window gives a compact model core. -/
theorem isCompact_simonComparisonAnnularCore (L : Vec n →L[ℝ] Vec d) (v : SmoothNormalSection A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    IsCompact (simonComparisonAnnularCore (n := n) L v.val) := by
  have hBase : IsCompact (closedAnnularBase (Γ := Γ) (n := n) 1) := by
    convert isCompact_unitAnnulusClosedPhysicalCore A n (1 / 4) 4 4 using 1
    ext q
    simp [closedAnnularBase, unitAnnulusClosedPhysicalCore, mem_closedBall, dist_zero_right, and_assoc]
  have hDirection := continuous_linkDirection_of_smoothSection v hsphere
  exact hBase.image ((continuous_simonAlignedToAmbient L).comp
    ((continuous_fst.smul (hDirection.comp continuous_snd.fst)).prodMk continuous_snd.snd))

/-- The comparison core lies in the actual tilted tangent carrier. -/
theorem simonComparisonAnnularCore_subset_cylinderAt (y : Vec n) :
    simonComparisonAnnularCore (fderiv ℝ Φ y) (chart.height (b y)).val ⊆ cylinderAt chart Φ b y := by
  rintro _ ⟨q, hq, rfl⟩
  have hRadial : 0 < q.1 := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hq.1
  change splitCoords d n (simonAlignedToAmbient _ _) ∈ centeredCylinder _ _
  rw [simonAlignedToAmbient, ContinuousLinearEquiv.apply_symm_apply]
  refine ⟨_, ⟨?_, mem_univ _⟩, rfl⟩
  exact Or.inr ⟨q.1, ⟨linkDirection _ q.2.1, mem_range_self q.2.1⟩, hRadial, rfl⟩

/-- The tilted comparison cylinder is closed because the deformed angular
image is compact and spherical. -/
theorem isClosed_cylinderAt_of_sphere (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (y : Vec n) :
    IsClosed (cylinderAt chart Φ b y) := by
  let v := chart.height (b y)
  let L := fderiv ℝ Φ y
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hLinkClosed : IsCompact (range (linkDirection v.val)) :=
    isCompact_range (continuous_linkDirection_of_smoothSection v hsphere)
  have hCone : IsClosed (deformedCone v.val) := by
    apply isClosed_radialCone_of_compact hLinkClosed
    rintro ⟨x, ⟨θ, rfl⟩⟩
    simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere v.val θ (hsphere θ)
  have hEq : centeredCylinder L v.val = inverseSpineRotation L ⁻¹' (deformedCone v.val ×ˢ univ) := by
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      simpa only [mem_preimage, inverseSpineRotation_spineRotation] using hq
    · intro hz
      exact ⟨inverseSpineRotation L z, hz, spineRotation_inverseSpineRotation L z⟩
  change IsClosed ((splitCoords d n) ⁻¹' centeredCylinder L v.val)
  rw [hEq]
  have hInv : Continuous (inverseSpineRotation L) := by
    have h := (inverseSpineRotationCLM L).continuous
    convert h using 1
    exact (funext fun z => inverseSpineRotationCLM_apply L z).symm
  exact ((hCone.prod isClosed_univ).preimage hInv).preimage (splitCoords d n).continuous

/-- Euclidean balls in the alignment have the sum of the squared block distances. -/
def simonAlignedBall (z : Vec d × Vec n) (t : ℝ) : Set (Vec d × Vec n) :=
  {q | ‖q.1 - z.1‖ ^ 2 + ‖q.2 - z.2‖ ^ 2 < t ^ 2}

/-- The exact alignment preserves ambient Euclidean distance. -/
theorem dist_sq_simonAlignedToAmbient (L : Vec n →L[ℝ] Vec d) (z q : Vec d × Vec n) :
    dist (simonAlignedToAmbient L z) (simonAlignedToAmbient L q) ^ 2 =
      ‖z.1 - q.1‖ ^ 2 + ‖z.2 - q.2‖ ^ 2 := by
  rw [dist_eq_norm, simonAlignedToAmbient, simonAlignedToAmbient, ← map_sub,
    ← spineRotationCLM_apply L z, ← spineRotationCLM_apply L q, ← map_sub,
    norm_sq_splitCoords_symm, spineRotationCLM_apply, norm_sq_spineRotation_add]
  rfl

/-- The weighted mass of an aligned Euclidean ball is the mass of its ambient ball. -/
theorem measureReal_map_simonAmbientToAligned_ball (μ : Measure (Vec (d + n)))
    (L : Vec n →L[ℝ] Vec d) (z : Vec d × Vec n) {t : ℝ} (ht : 0 < t) :
    (μ.map (simonAmbientToAligned L)).real (simonAlignedBall z t) =
      μ.real (ball (simonAlignedToAmbient L z) t) := by
  have hMeas : MeasurableSet (simonAlignedBall z t) :=
    (isOpen_lt (by fun_prop : Continuous fun q : Vec d × Vec n =>
      ‖q.1 - z.1‖ ^ 2 + ‖q.2 - z.2‖ ^ 2) continuous_const).measurableSet
  have hPre : simonAmbientToAligned L ⁻¹' simonAlignedBall z t =
      ball (simonAlignedToAmbient L z) t := by
    ext x
    change ‖(simonAmbientToAligned L x).1 - z.1‖ ^ 2 +
      ‖(simonAmbientToAligned L x).2 - z.2‖ ^ 2 < t ^ 2 ↔ dist x (simonAlignedToAmbient L z) < t
    rw [← dist_sq_simonAlignedToAmbient,
      show simonAlignedToAmbient L (simonAmbientToAligned L x) = x by
        rw [simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
          ContinuousLinearEquiv.symm_apply_apply]]
    exact sq_lt_sq₀ dist_nonneg ht.le
  rw [Measure.real, Measure.map_apply (continuous_simonAmbientToAligned L).measurable hMeas, hPre]
  rfl

/-- Full vague convergence at a Simon center gives the aligned near-unit mass
budget around the enlarged comparison core if the core is regular in the
model cylinder. -/
theorem SimonData.exists_aligned_annularCore_mass_lt_of_full_vague_limit
    {M : VarifoldMeasure (d + n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {y : Vec n} (hy : y ∈ ball 0 (2 * τ))
    (hRegular : simonComparisonAnnularCore (fderiv ℝ Φ y) (chart.height (b y)).val ⊆
      regularSet (k + n) (cylinderAt chart Φ b y))
    (hV : let p := (splitCoords d n).symm (Φ y, y)
      let W := surfaceVarifold (k + n) (cylinderAt chart Φ b y)
      ∀ f : Vec (d + n) × PlaneMatrix (d + n) → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun ρ => ∫ q, f q ∂blowup (k + n) M p ρ) (𝓝[>] 0) (𝓝 (∫ q, f q ∂W)))
    {η : ℝ} (hη : 0 < η) :
    let p := (splitCoords d n).symm (Φ y, y)
    let L := fderiv ℝ Φ y
    let K := simonComparisonAnnularCore L (chart.height (b y)).val
    ∃ (δ t₀ : ℝ), 0 < δ ∧ 0 < t₀ ∧ IsCompact (cthickening δ K) ∧
      ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ z : Vec d × Vec n, simonAlignedToAmbient L z ∈ cthickening δ K →
        ∀ t : ℝ, 0 < t → t ≤ t₀ →
        ((weight (blowup (k + n) M p ρ)).map (simonAmbientToAligned L)).real (simonAlignedBall z t) <
          (1 + η) * (volume : Measure (Vec (k + n))).real (ball 0 1) * t ^ (k + n) := by
  let p := (splitCoords d n).symm (Φ y, y)
  let W := surfaceVarifold (k + n) (cylinderAt chart Φ b y)
  let L := fderiv ℝ Φ y
  let K := simonComparisonAnnularCore L (chart.height (b y)).val
  have hTan : W ∈ tangents (k + n) M p := by
    change W ∈ tangents (k + n) M ((splitCoords d n).symm (Φ y, y))
    rw [hS.tangent_unique y hy]
    exact mem_singleton _
  let _ : IsLocallyFiniteMeasure W := hTan.1
  have hClosed : IsClosed (cylinderAt chart Φ b y) := isClosed_cylinderAt_of_sphere hsphere y
  let _ : IsLocallyFiniteMeasure (weight W) := isLocallyFiniteMeasure_weight_surfaceVarifold hClosed
  have hCompact : IsCompact K := isCompact_simonComparisonAnnularCore L _ hsphere
  have hOne (x : Vec (d + n)) (hx : x ∈ K) : HasAreaDensity (k + n) (weight W) x 1 :=
    hasAreaDensity_one_of_mem_regularSet_of_eq_regularArea
      (weight_surfaceVarifold_of_aemeasurable (k + n) _
        (aemeasurable_tangentProjection_restrict_regularSet (k + n) hClosed)) (hRegular hx)
  obtain ⟨δ, t₀, hδ, ht₀, hTube, hMass⟩ :=
    hM.exists_cthickening_eventually_weight_blowup_ball_lt_of_full_vague_limit hV hCompact hOne hη
  refine ⟨δ, t₀, hδ, ht₀, hTube, ?_⟩
  filter_upwards [hMass] with ρ hρ z hz t ht htt₀
  rw [measureReal_map_simonAmbientToAligned_ball _ L z ht]
  exact hρ (simonAlignedToAmbient L z) hz t ht htt₀

end

end Schauder.Analyticity
