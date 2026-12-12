import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMassFromData
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonAnnularGraph
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnularHeightExcess

/-! # Upper mass bounds at support points of a Simon annulus -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d + n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- Rescaled support in the radius-three ball lies within the specified
distance of the actual tangent cylinder when the annular excess is below
the corresponding quantitative threshold. -/
theorem SimonData.exists_comparisonPoint_of_annularExcess
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    {y : Vec n} (hy : y ∈ ball 0 τ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    {ρ : ℝ} (hρ : 0 < ρ) (hρτ : ρ < τ / 16)
    (hSmall : ENNReal.ofReal (C * ε * (6 * ρ) ^ σ) ^ 2 <
      volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal (a / 12) ^ (k + n + 2)) :
    let p := (splitCoords d n).symm (Φ y, y)
    ∀ x ∈ ball p (3 * ρ), x ∈ (weight M).support →
      ∃ z, z - p ∈ cylinderAt chart Φ b y ∧ dist x z < a * ρ := by
  intro p x hx hxSupport
  have hτ : 0 < τ := lt_of_le_of_lt (by positivity : 0 ≤ dist y 0) hy
  let K : Set (Vec (d + n)) := {z | z - p ∈ cylinderAt chart Φ b y}
  have hK : K.Nonempty := by
    refine ⟨p, ?_⟩
    change p - p ∈ cylinderAt chart Φ b y
    rw [sub_self]
    change splitCoords d n 0 ∈ centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val
    rw [map_zero]
    refine ⟨0, ⟨mem_insert _ _, mem_univ _⟩, ?_⟩
    simp [spineRotation]
  have hR : 0 < 6 * ρ := by linarith only [hρ]
  have hRτ : 6 * ρ < τ := by linarith only [hρτ, hτ]
  let δ := a * ρ / 2
  have hδ : 0 < δ := by dsimp [δ]; exact half_pos (mul_pos ha hρ)
  have hδR : δ ≤ (6 * ρ) / 2 := by
    dsimp [δ]
    nlinarith only [mul_le_mul_of_nonneg_right ha₁ hρ.le, hρ]
  have hx' : x ∈ ball p ((6 * ρ) / 2) := by
    rwa [show (6 * ρ) / 2 = 3 * ρ by ring]
  have hRatio : δ / (6 * ρ) = a / 12 := by
    apply (div_eq_iff hR.ne').2
    dsimp [δ]
    ring
  have hScale : ENNReal.ofReal δ ^ (k + n + 2) / ENNReal.ofReal (6 * ρ) ^ (k + n + 2) =
      ENNReal.ofReal (a / 12) ^ (k + n + 2) := by
    rw [← ENNReal.ofReal_pow hδ.le, ← ENNReal.ofReal_pow hR.le,
      ← ENNReal.ofReal_div_of_pos (pow_pos hR _), ← div_pow, hRatio,
      ENNReal.ofReal_pow (by positivity : 0 ≤ a / 12)]
  have hExcess : heightExcessSq (k + n) (weight M) K p (6 * ρ) <
      volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal δ ^ (k + n + 2) /
        ENNReal.ofReal (6 * ρ) ^ (k + n + 2) := by
    rw [div_eq_mul_inv, mul_assoc, ← div_eq_mul_inv, hScale]
    exact (hS.excess_decay y hy (6 * ρ) hR hRτ).trans_lt hSmall
  simpa only [K, mem_ofPred_eq, show 2 * δ = a * ρ by dsimp [δ]; ring] using
    hM.exists_near_mem_of_heightExcessSq_lt hK hx' hxSupport hδ hδR hExcess

private theorem SimonData.eventually_uniform_exists_comparisonPoint_of_annularExcess
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ ball 0 τ,
      let p := (splitCoords d n).symm (Φ y, y)
      ∀ x ∈ ball p (3 * ρ), x ∈ (weight M).support →
        ∃ z, z - p ∈ cylinderAt chart Φ b y ∧ dist x z < a * ρ := by
  let e (ρ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (C * ε * (6 * ρ) ^ σ) ^ 2
  let B : ℝ≥0∞ := volume (ball (0 : Vec (k + n)) 1) * ENNReal.ofReal (a / 12) ^ (k + n + 2)
  have hB : 0 < B := by
    dsimp [B]
    exact pos_iff_ne_zero.mpr (mul_ne_zero (measure_ball_pos _ _ zero_lt_one).ne'
      (pow_ne_zero _ (ENNReal.ofReal_pos.mpr (by positivity)).ne'))
  have hρ₀ : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hρScaled : Tendsto (fun ρ : ℝ => 6 * ρ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using hρ₀.const_mul (6 : ℝ)
  have hPow := hρScaled.rpow_const_nhds_zero hσ
  have hErr : Tendsto e (𝓝[>] 0) (𝓝 0) := by
    have h := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hPow.const_mul (C * ε)))
    simpa [e,Function.comp_def] using h
  filter_upwards [hErr.eventually (Iio_mem_nhds hB), Ioo_mem_nhdsGT (show 0 < τ / 16 by positivity)]
    with ρ hSmall hρ y hy
  exact hS.exists_comparisonPoint_of_annularExcess hM hy ha ha₁ hρ.1 hρ.2 hSmall

/-- At a fixed Simon spine center, the support in the rescaled radius-three ball
lies eventually within any prescribed distance of the actual tangent cylinder. -/
theorem SimonData.eventually_exists_comparisonPoint_of_annularExcess
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) {y : Vec n} (hy : y ∈ ball 0 τ) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    let p := (splitCoords d n).symm (Φ y, y)
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ x ∈ ball p (3 * ρ), x ∈ (weight M).support →
      ∃ z, z - p ∈ cylinderAt chart Φ b y ∧ dist x z < a * ρ := by
  have hτ : 0 < τ := lt_of_le_of_lt (by positivity : 0 ≤ dist y 0) hy
  exact (hS.eventually_uniform_exists_comparisonPoint_of_annularExcess hM hσ hτ ha ha₁).mono
    fun _ h => h y hy

private theorem simonAlignedToAmbient_simonAmbientToAligned (L : Vec n →L[ℝ] Vec d)
    (x : Vec (d + n)) : simonAlignedToAmbient L (simonAmbientToAligned L x) = x := by
  rw [simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
    ContinuousLinearEquiv.symm_apply_apply]

private theorem simonAmbientToAligned_simonAlignedToAmbient (L : Vec n →L[ℝ] Vec d)
    (z : Vec d × Vec n) : simonAmbientToAligned L (simonAlignedToAmbient L z) = z := by
  rw [simonAmbientToAligned, simonAlignedToAmbient, ContinuousLinearEquiv.apply_symm_apply,
    inverseSpineRotation_spineRotation]

private theorem simonAlignedToAmbient_smul (L : Vec n →L[ℝ] Vec d) (r : ℝ)
    (z : Vec d × Vec n) : simonAlignedToAmbient L (r • z) = r • simonAlignedToAmbient L z := by
  simp only [simonAlignedToAmbient, ← spineRotationCLM_apply, map_smul]

private theorem simonAmbientToAligned_smul (L : Vec n →L[ℝ] Vec d)
    (r : ℝ) (x : Vec (d + n)) : simonAmbientToAligned L (r • x) = r • simonAmbientToAligned L x := by
  simp only [simonAmbientToAligned, map_smul, ← inverseSpineRotationCLM_apply]

private theorem aligned_dist_sq (L : Vec n →L[ℝ] Vec d) (x z : Vec (d + n)) :
    dist x z ^ 2 = ‖(simonAmbientToAligned L x).1 - (simonAmbientToAligned L z).1‖ ^ 2 +
      ‖(simonAmbientToAligned L x).2 - (simonAmbientToAligned L z).2‖ ^ 2 := by
  simpa only [simonAlignedToAmbient_simonAmbientToAligned] using
    dist_sq_simonAlignedToAmbient L (simonAmbientToAligned L x) (simonAmbientToAligned L z)

private theorem centered_norm_sq (L : Vec n →L[ℝ] Vec d) (x : Vec (d + n)) :
    ‖x‖ ^ 2 = ‖(simonAmbientToAligned L x).1‖ ^ 2 + ‖(simonAmbientToAligned L x).2‖ ^ 2 := by
  have hZero : simonAmbientToAligned L 0 = 0 := by
    simp only [simonAmbientToAligned, map_zero, ← inverseSpineRotationCLM_apply]
  simpa only [dist_zero_right, hZero, Prod.fst_zero, Prod.snd_zero, sub_zero] using aligned_dist_sq L x 0

private theorem exists_controlledParam_of_near_solid (L : Vec n →L[ℝ] Vec d)
    (v : NormalSection Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {x z : Vec (d + n)}
    (hx : simonAmbientToAligned L x ∈ annularSolid 1)
    (hz : splitCoords d n z ∈ centeredCylinder L v) (hd : dist x z < 1 / 8) :
    ∃ q ∈ witnessParameterRegion Γ n 3,
      simonAlignedToAmbient L (q.1 • linkDirection v q.2.1,q.2.2) = z := by
  let a := simonAmbientToAligned L x
  let c := simonAmbientToAligned L z
  have hDist : dist x z ^ 2 = ‖a.1 - c.1‖ ^ 2 + ‖a.2 - c.2‖ ^ 2 := aligned_dist_sq L x z
  have hFst : ‖a.1 - c.1‖ ≤ dist x z :=
    (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp (by nlinarith only [hDist, sq_nonneg ‖a.2 - c.2‖])
  have hSnd : ‖a.2 - c.2‖ ≤ dist x z :=
    (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp (by nlinarith only [hDist, sq_nonneg ‖a.1 - c.1‖])
  change (1 : ℝ) / 2 < ‖a.1‖ ∧ ‖a.1‖ < 2 * 1 ∧ ‖a.2‖ < 2 * 1 at hx
  have hLow : 1 / 3 < ‖c.1‖ := by linarith only [hx.1, hd, hFst, norm_sub_norm_le a.1 c.1]
  have hHigh : ‖c.1‖ < 3 := by
    have hRev := norm_sub_norm_le c.1 a.1
    rw [norm_sub_rev] at hRev
    linarith only [hx.2.1, hd, hFst, hRev]
  have hAxial : ‖c.2‖ < 3 := by
    have hRev := norm_sub_norm_le c.2 a.2
    rw [norm_sub_rev] at hRev
    linarith only [hx.2.2, hd, hSnd, hRev]
  obtain ⟨q,hq,hEq⟩ := hz
  have hc : c = q := by
    change inverseSpineRotation L (splitCoords d n z) = q
    rw [← hEq, inverseSpineRotation_spineRotation]
  rw [← hc] at hq
  have hCone : c.1 ∈ radialCone (range (linkDirection v)) := hq.1
  rcases hCone with hZero | ⟨r,θ,hr,hEq⟩
  · have hz' : c.1 = 0 := hZero
    norm_num [hz'] at hLow
  · obtain ⟨θ',hθ⟩ := θ.property
    have hEq' : c.1 = r • linkDirection v θ' := hEq.trans (congrArg (r • ·) hθ.symm)
    have hUnit : ‖linkDirection v θ'‖ = 1 := by
      simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere v θ' (hsphere θ')
    have hRadial : ‖c.1‖ = r := by
      rw [hEq', norm_smul, Real.norm_of_nonneg hr.le, hUnit, mul_one]
    refine ⟨(r,θ',c.2),⟨⟨?_,?_⟩,hAxial⟩,?_⟩
    · rwa [← hRadial]
    · rwa [← hRadial]
    · change simonAlignedToAmbient L (r • linkDirection v θ',c.2) = z
      rw [← hEq']
      exact simonAlignedToAmbient_simonAmbientToAligned L z

private theorem mem_centeredCylinder_smul (L : Vec n →L[ℝ] Vec d) (v : NormalSection Γ)
    {z : Vec (d + n)} (hz : splitCoords d n z ∈ centeredCylinder L v)
    {t : ℝ} (ht : 0 < t) : splitCoords d n (t • z) ∈ centeredCylinder L v := by
  obtain ⟨q,hq,hEq⟩ := hz
  refine ⟨t • q,⟨?_,mem_univ _⟩,?_⟩
  · have hq₁ : q.1 ∈ radialCone (range (linkDirection v)) := hq.1
    change t • q.1 ∈ radialCone (range (linkDirection v))
    rcases hq₁ with hZero | ⟨r,θ,hr,hEq⟩
    · have hq₀ : q.1 = 0 := hZero
      rw [hq₀, smul_zero]
      exact mem_insert _ _
    · exact Or.inr ⟨t*r,θ,mul_pos ht hr,by rw [mul_smul,hEq]⟩
  · rw [← spineRotationCLM_apply, map_smul, spineRotationCLM_apply, hEq, map_smul]

private theorem SimonData.eventually_uniform_controlledParam_of_annularSolid_support
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1 / 8) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ ball 0 τ,
      let p := (splitCoords d n).symm (Φ y, y)
      let L := fderiv ℝ Φ y
      let v := (chart.height (b y)).val
      ∀ x ∈ (weight M).support, simonAmbientToAligned L (x - p) ∈ annularSolid ρ →
        ∃ q ∈ witnessParameterRegion Γ n 3,
          dist (ρ⁻¹ • (x - p)) (simonAlignedToAmbient L (q.1 • linkDirection v q.2.1,q.2.2)) < a := by
  have hNear := hS.eventually_uniform_exists_comparisonPoint_of_annularExcess hM hσ hτ ha
    (ha₁.trans (by norm_num))
  filter_upwards [hNear,(self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ)]
    with ρ hNearρ hρ' y hy p L v x hx hSolid
  have hρ : 0 < ρ := hρ'
  let X := ρ⁻¹ • (x - p)
  have hxBall : x ∈ ball p (3 * ρ) := by
    have hFe : ‖(simonAmbientToAligned L (x - p)).1‖ < 2 * ρ := hSolid.2.1
    have hSe : ‖(simonAmbientToAligned L (x - p)).2‖ < 2 * ρ := hSolid.2.2
    have hSquares := centered_norm_sq L (x - p)
    have hNorm₁ : ‖(simonAmbientToAligned L (x - p)).1‖ ^ 2 < (2 * ρ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hFe
    have hNorm₂ : ‖(simonAmbientToAligned L (x - p)).2‖ ^ 2 < (2 * ρ) ^ 2 :=
      (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mpr hSe
    rw [mem_ball, dist_eq_norm]
    apply (sq_lt_sq₀ (norm_nonneg _) (by positivity)).mp
    nlinarith only [hSquares,hNorm₁,hNorm₂,sq_nonneg ρ]
  obtain ⟨z,hz,hDist⟩ := hNearρ y hy x hxBall hx
  let Z := ρ⁻¹ • (z - p)
  have hZX : dist X Z < a := by
    change ‖X - Z‖ < a
    have he : X - Z = ρ⁻¹ • (x - z) := by
      dsimp only [X,Z]
      rw [← smul_sub,sub_sub_sub_cancel_right]
    rw [he,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hρ.le),← div_eq_inv_mul]
    exact (div_lt_iff₀ hρ).mpr (by rwa [dist_eq_norm] at hDist)
  have hX : simonAmbientToAligned L X ∈ annularSolid 1 := by
    have hEq : simonAmbientToAligned L X = ρ⁻¹ • simonAmbientToAligned L (x - p) :=
      simonAmbientToAligned_smul L _ _
    have hAbs := Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)
    have hLow : ρ / 2 < ‖(simonAmbientToAligned L (x - p)).1‖ := hSolid.1
    have hHigh : ‖(simonAmbientToAligned L (x - p)).1‖ < 2 * ρ := hSolid.2.1
    have hAx : ‖(simonAmbientToAligned L (x - p)).2‖ < 2 * ρ := hSolid.2.2
    rw [hEq]
    change 1 / 2 < ‖ρ⁻¹ • (simonAmbientToAligned L (x - p)).1‖ ∧
      ‖ρ⁻¹ • (simonAmbientToAligned L (x - p)).1‖ < 2 * 1 ∧
      ‖ρ⁻¹ • (simonAmbientToAligned L (x - p)).2‖ < 2 * 1
    simp only [norm_smul,hAbs,← div_eq_inv_mul,mul_one,lt_div_iff₀ hρ,div_lt_iff₀ hρ]
    refine ⟨?_,hHigh,hAx⟩
    convert hLow using 1; ring
  have hZCylinder : splitCoords d n Z ∈ centeredCylinder L v :=
    mem_centeredCylinder_smul L v hz (inv_pos.mpr hρ)
  obtain ⟨q,hq,hEq⟩ := exists_controlledParam_of_near_solid L v hsphere hX hZCylinder (hZX.trans_le ha₁)
  refine ⟨q,hq,?_⟩
  rw [hEq]
  exact hZX

/-- At any fixed Simon spine center, the mass estimate on the enlarged model
tube gives the near-unit upper bound in the original coordinates at every
support point in the aligned solid. The tested ball may extend past the
boundary of the solid. -/
theorem SimonData.eventually_annularSolid_support_ball_mass_lt
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hk : k = l + 1) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    {y : Vec n} (hy : y ∈ ball 0 τ) {η : ℝ} (hη : 0 < η) :
    let p := (splitCoords d n).symm (Φ y, y)
    let L := fderiv ℝ Φ y
    ∃ t₀ > 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ x ∈ (weight M).support,
      simonAmbientToAligned L (x - p) ∈ annularSolid ρ →
      ∀ t : ℝ, 0 < t → t ≤ t₀ → (weight M).real (ball x (ρ * t)) <
        (1 + η) * (volume : Measure (Vec (k + n))).real (ball 0 1) * (ρ * t) ^ (k + n) := by
  intro p L
  let v := (chart.height (b y)).val
  let K := simonComparisonAnnularCore L v
  have hτ : 0 < τ := lt_of_le_of_lt (by positivity : 0 ≤ dist y 0) hy
  have hy₂ : y ∈ ball 0 (2 * τ) := ball_subset_ball (by linarith only [hτ]) hy
  obtain ⟨δ,t₀,hδ,ht₀,_,hMass⟩ := hS.exists_aligned_annularCore_mass_lt hM hk hsphere hy₂ hη
  let a := min δ (1 / 8)
  have ha : 0 < a := lt_min hδ (by norm_num)
  have hNear := (hS.eventually_uniform_controlledParam_of_annularSolid_support hM hσ hτ hsphere ha
    (min_le_right _ _)).mono fun _ h => h y hy
  refine ⟨t₀,ht₀,?_⟩
  filter_upwards [hNear,hMass,(self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ)]
    with ρ hNearρ hMassρ hρ₀ x hx hSolid t ht htle
  let X := ρ⁻¹ • (x - p)
  obtain ⟨q,hq,hZX⟩ := hNearρ x hx hSolid
  let Z := simonAlignedToAmbient L (q.1 • linkDirection v q.2.1,q.2.2)
  have hZ : Z ∈ K := by
    refine ⟨q,⟨?_,?_,?_⟩,rfl⟩
    · linarith only [hq.1.1]
    · linarith only [hq.1.2]
    · linarith only [hq.2]
  have hTube : simonAlignedToAmbient L (simonAmbientToAligned L X) ∈ cthickening δ K := by
    rw [simonAlignedToAmbient_simonAmbientToAligned]
    exact mem_cthickening_of_dist_le X Z δ K hZ (hZX.le.trans (min_le_left _ _))
  have hUpper := hMassρ (simonAmbientToAligned L X) hTube t ht htle
  rw [measureReal_map_simonAmbientToAligned_ball _ L _ ht,
    simonAlignedToAmbient_simonAmbientToAligned] at hUpper
  have hCenter : p + ρ • X = x := by
    dsimp [X]
    rw [smul_inv_smul₀ hρ₀.ne']
    abel
  change (weight (blowup (k+n) M p ρ)).real (ball X t) < _ at hUpper
  rw [Measure.real,weight_blowup_ball (k+n) M p X t hρ₀,hCenter] at hUpper
  simp only [ENNReal.toReal_mul,ENNReal.toReal_inv,ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hρ₀.le] at hUpper
  calc
    _ < ((1 + η) * (volume : Measure (Vec (k + n))).real (ball 0 1) * t ^ (k + n)) * ρ ^ (k + n) := by
      apply (div_lt_iff₀ (pow_pos hρ₀ _)).mp
      rw [div_eq_inv_mul]
      exact hUpper
    _ = _ := by rw [mul_pow]; ring

/-- At sufficiently small scales, uniformly over the spine centers, every support
point in the full annular solid lies within the specified scaled distance
of the controlled graph. The graph point may fall outside the solid. -/
theorem SimonData.eventually_uniform_near_controlledAnnularGraph_of_mem_solid
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hτ : 0 < τ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ y ∈ ball 0 τ,
      let p := (splitCoords d n).symm (Φ y,y)
      let L := fderiv ℝ Φ y
      ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y),
        ∀ x ∈ (weight M).support, simonAmbientToAligned L (x-p) ∈ annularSolid ρ →
        ∃ q ∈ witnessParameterRegion Γ n 3,
          let F := ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
          dist x (p + simonAlignedToAmbient L F) < a * ρ := by
  let e := min (a / 2) (1 / 16)
  have he : 0 < e := lt_min (half_pos ha) (by norm_num)
  have he₁ : e ≤ 1 / 16 := min_le_right _ _
  have he₂ : e ≤ a / 2 := min_le_left _ _
  have hNear := hS.eventually_uniform_controlledParam_of_annularSolid_support hM hσ hτ hsphere he
    (he₁.trans (by norm_num))
  have hρLim : Tendsto (fun ρ : ℝ => ρ) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hErr : Tendsto (fun ρ : ℝ => bounds 2 (1 / 2) * ε * ρ ^ σ) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using (hρLim.rpow_const_nhds_zero hσ).const_mul (bounds 2 (1 / 2) * ε)
  filter_upwards [hNear,hErr.eventually (Iio_mem_nhds he),
    (self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ)]
    with ρ hNearρ hErrρ hρ' y hy p L raw x hx hSolid
  have hρ : 0 < ρ := hρ'
  obtain ⟨q,hq,hqNear⟩ := hNearρ y hy x hx hSolid
  let X := ρ⁻¹ • (x - p)
  let θ := linkDirection (chart.height (b y)).val
  let P := (q.1 • θ q.2.1,q.2.2)
  let G := rescaledSimonGraph θ raw.height q
  have hHeight : ‖raw.height q‖ < e := by
    let D := annularChartCover A
    obtain ⟨i,u,hu,huθ⟩ := D.covers q.2.1
    have hEstimate := raw.annulus.chart_bound i (q.1,u,q.2.2) hq.1.1 hq.1.2
      (ball_subset_closedBall hu) hq.2
    have hParam : (q.1,A.param (D.index i) u,q.2.2) = q := by rw [huθ]
    have hHeightBound : ‖raw.height (q.1,A.param (D.index i) u,q.2.2)‖ ≤
        bounds 2 (1 / 2) * ε * ρ ^ σ := hEstimate.1
    rw [hParam] at hHeightBound
    exact hHeightBound.trans_lt hErrρ
  have hDiff : P.1 - G.1 = -raw.height q := by
    change (q.1 • θ q.2.1) - (q.1 • θ q.2.1 + raw.height q) = -raw.height q
    abel
  have hDist : dist (simonAlignedToAmbient L P) (simonAlignedToAmbient L G) = ‖raw.height q‖ := by
    apply (sq_eq_sq₀ dist_nonneg (norm_nonneg _)).mp
    rw [dist_sq_simonAlignedToAmbient,hDiff,norm_neg]
    simp [P,G,rescaledSimonGraph]
  have hNearG : dist X (simonAlignedToAmbient L G) < 2 * e := by
    have hTri := dist_triangle X (simonAlignedToAmbient L P) (simonAlignedToAmbient L G)
    change dist X (simonAlignedToAmbient L P) < e at hqNear
    linarith only [hTri,hqNear,hDist,hHeight]
  refine ⟨q,hq,?_⟩
  change dist x (p + simonAlignedToAmbient L (ρ • G)) < a * ρ
  have hEq : x - (p + simonAlignedToAmbient L (ρ • G)) = ρ • (X - simonAlignedToAmbient L G) := by
    rw [simonAlignedToAmbient_smul,smul_sub,sub_add_eq_sub_sub]
    dsimp only [X]
    rw [smul_inv_smul₀ hρ.ne']
  rw [dist_eq_norm,hEq,norm_smul,Real.norm_of_nonneg hρ.le]
  rw [dist_eq_norm] at hNearG
  nlinarith only [mul_lt_mul_of_pos_left hNearG hρ,mul_le_mul_of_nonneg_left he₂ hρ.le]

/-- At sufficiently small scales about a fixed spine center, every support
point in the full annular solid lies within the specified scaled distance
of the controlled graph. The graph point may fall outside the solid. -/
theorem SimonData.eventually_near_controlledAnnularGraph_of_mem_solid
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {y : Vec n} (hy : y ∈ ball 0 τ)
    {a : ℝ} (ha : 0 < a) :
    let p := (splitCoords d n).symm (Φ y,y)
    let L := fderiv ℝ Φ y
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y),
      ∀ x ∈ (weight M).support, simonAmbientToAligned L (x-p) ∈ annularSolid ρ →
      ∃ q ∈ witnessParameterRegion Γ n 3,
        let F := ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
        dist x (p + simonAlignedToAmbient L F) < a * ρ := by
  have hτ : 0 < τ := lt_of_le_of_lt (by positivity : 0 ≤ dist y 0) hy
  exact (hS.eventually_uniform_near_controlledAnnularGraph_of_mem_solid hM hσ hτ hsphere ha).mono
    fun _ h => h y hy

/-- At a fixed Simon spine center and at sufficiently small scales, a support
point in the interior solid is arbitrarily close, in scaled units, to a point
of the same selected controlled graph in the full solid. -/
theorem SimonData.eventually_near_controlledAnnularGraph
    (hS : SimonData chart M Φ b σ τ C ε bounds) (hM : IsMultiplicityOneStationary (k + n) M)
    (hσ : 0 < σ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {y : Vec n} (hy : y ∈ ball 0 τ)
    {a : ℝ} (ha : 0 < a) :
    let p := (splitCoords d n).symm (Φ y,y)
    let L := fderiv ℝ Φ y
    ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y),
      ∀ x ∈ (weight M).support, let w := simonAmbientToAligned L (x-p)
      3 * ρ / 4 < ‖w.1‖ → ‖w.1‖ < 3 * ρ / 2 → ‖w.2‖ < ρ →
      ∃ q ∈ witnessParameterRegion Γ n 3,
        let F := ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
        F ∈ annularSolid ρ ∧ dist x (p + simonAlignedToAmbient L F) < a * ρ := by
  intro p L
  let e := min a (1 / 8)
  have he : 0 < e := lt_min ha (by norm_num)
  have hNear := hS.eventually_near_controlledAnnularGraph_of_mem_solid hM hσ hsphere hy he
  filter_upwards [hNear,(self_mem_nhdsWithin : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 0 < ρ)]
    with ρ hNearρ hρ' raw x hx w hLow hHigh hAxial
  have hρ : 0 < ρ := hρ'
  have hSolid : w ∈ annularSolid ρ := by
    exact ⟨by linarith only [hLow,hρ],by linarith only [hHigh,hρ],by linarith only [hAxial,hρ]⟩
  obtain ⟨q,hq,hqNear⟩ := hNearρ raw x hx hSolid
  let F := ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
  let z := p + simonAlignedToAmbient L F
  have hNearZ : dist x z < (1 / 8) * ρ :=
    hqNear.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) hρ.le)
  have hAlignZ : simonAmbientToAligned L (z - p) = F := by
    dsimp only [z]
    rw [add_sub_cancel_left, simonAmbientToAligned_simonAlignedToAmbient]
  have hSquares := aligned_dist_sq L (x-p) (z-p)
  rw [hAlignZ, dist_sub_right] at hSquares
  change dist x z ^ 2 = ‖w.1 - F.1‖ ^ 2 + ‖w.2 - F.2‖ ^ 2 at hSquares
  have hFst : ‖w.1 - F.1‖ ≤ dist x z := (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    (by nlinarith only [hSquares,sq_nonneg ‖w.2 - F.2‖])
  have hSnd : ‖w.2 - F.2‖ ≤ dist x z := (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    (by nlinarith only [hSquares,sq_nonneg ‖w.1 - F.1‖])
  refine ⟨q,hq,?_,hqNear.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) hρ.le)⟩
  change ρ / 2 < ‖F.1‖ ∧ ‖F.1‖ < 2 * ρ ∧ ‖F.2‖ < 2 * ρ
  refine ⟨?_,?_,?_⟩
  · linarith only [hLow,norm_sub_norm_le w.1 F.1,hFst,hNearZ,hρ]
  · have hNorm := norm_sub_norm_le F.1 w.1
    rw [norm_sub_rev] at hNorm
    linarith only [hHigh,hNorm,hFst,hNearZ,hρ]
  · have hNorm := norm_sub_norm_le F.2 w.2
    rw [norm_sub_rev] at hNorm
    linarith only [hAxial,hNorm,hSnd,hNearZ,hρ]

end Schauder.Analyticity
