import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonInitialPhysicalSlice
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessNearestSpine

/-! # The nearest-stratum support point on the same solved Simon annulus -/

namespace Schauder.Analyticity

open Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
variable {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
variable {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η δ E : ℝ}

/-- A point on the aligned unit mid-sphere has a horizontal preimage on the
same covered graph. In horizontal coordinates its base lies strictly inside
the radius-`1/8` ball on which the solved gauge and height are glued. -/
theorem SolvedSimonAnnulus.exists_horizontal_preimage_in_core_of_aligned_midSphere
    {c : Point n} (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c E)
    (hlocal : u.Localized) (hc : 0 < c.1) (hδ : δ ≤ 1)
    (hrot : ‖spineRotationCLM (fderiv ℝ Φ c.2) - 1‖ ≤ 1/32)
    {X : Vec d × Vec n}
    (hX : (Φ c.2,c.2) + c.1 • X ∈ splitCoords d n '' (weight M).support)
    (hRad : ‖(inverseSpineRotation (fderiv ℝ Φ c.2) X).1‖ = 1)
    (hAx : (inverseSpineRotation (fderiv ℝ Φ c.2) X).2 = 0) :
    ∃ z ∈ witnessParameterRegion Γ n 2,
      (z.1,z.2.2) ∈ ball ((1,0) : Point n) (1/16) ∧
      unitAnnulusHorizontalGraph u.horizontal z = X := by
  let L := fderiv ℝ Φ c.2
  let Y := inverseSpineRotation L X
  have hY₁ : ‖Y.1‖ = 1 := hRad
  have hY₂ : Y.2 = 0 := hAx
  have hY : ‖Y‖ = 1 := by
    change max ‖Y.1‖ ‖Y.2‖ = 1
    rw [hY₁, hY₂, norm_zero, max_eq_left zero_le_one]
  have hDiff : (spineRotationCLM L - 1) Y = X - Y := by
    rw [sub_apply, spineRotationCLM_apply, one_apply_eq_self,
      show spineRotation L Y = X from spineRotation_inverseSpineRotation L X]
  have hNear : ‖X - Y‖ ≤ 1/32 := by
    calc
      ‖X - Y‖ = ‖(spineRotationCLM L - 1) Y‖ := congrArg norm hDiff.symm
      _ ≤ ‖spineRotationCLM L - 1‖ * ‖Y‖ := (spineRotationCLM L - 1).le_opNorm Y
      _ ≤ 1/32 := by rw [hY, mul_one]; exact hrot
  have hX₂ : ‖X.2‖ ≤ 1/32 := by
    simpa only [Prod.snd_sub, hY₂, sub_zero] using (norm_snd_le (X - Y)).trans hNear
  have hX₁ : |‖X.1‖ - 1| ≤ 1/32 := by
    simpa only [hY₁] using
      (abs_norm_sub_norm_le X.1 Y.1).trans ((norm_fst_le (X - Y)).trans hNear)
  have hSolid : inverseSpineRotation L X ∈ annularSolid 1 := by
    change 1/2 < ‖Y.1‖ ∧ ‖Y.1‖ < 2 * 1 ∧ ‖Y.2‖ < 2 * 1
    rw [hY₁, hY₂, norm_zero]
    norm_num
  obtain ⟨_, hImage, hCover⟩ := hlocal
  obtain ⟨⟨s,θ,y⟩, hz, hEq⟩ := mem_horizontalImage_of_mem_support_of_localized_graph
    hc hImage hCover hX hSolid (hX₂.trans_lt (by norm_num))
  have hYeq : y = X.2 := congrArg Prod.snd hEq
  have hSeq : s • θ.val + u.horizontal (s,θ,y) = X.1 := congrArg Prod.fst hEq
  have hSdiff : s • θ.val - X.1 = -u.horizontal (s,θ,y) := by rw [← hSeq]; abel
  have hs : 0 ≤ s := (show (0 : ℝ) ≤ 1/3 by norm_num).trans hz.1.1.le
  have hS : |s - ‖X.1‖| ≤ δ/64 := by
    have h := abs_norm_sub_norm_le (s • θ.val) X.1
    rw [norm_smul, Real.norm_of_nonneg hs, hsphere, mul_one, hSdiff, norm_neg] at h
    exact h.trans (u.small _ hz)
  have hR : dist s 1 ≤ δ/64 + 1/32 := by
    rw [Real.dist_eq]
    exact (abs_sub_le s ‖X.1‖ 1).trans (add_le_add hS hX₁)
  refine ⟨(s,θ,y), hz, ?_, hEq⟩
  rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_zero_right, hYeq]
  exact ⟨hR.trans_lt (by linarith only [hδ]), hX₂.trans_lt (by norm_num)⟩

variable {σ τ ε K C : ℝ} {bounds : ℕ → ℝ → ℝ} {Cs : ℕ → ℝ}
variable {χ : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

/-- A small nearest-stratum center puts the whole solved base ball inside the
physical parameter cylinder of the canonical slice. -/
theorem spineRescale_mem_simonAnnularCenter_of_small_center
    {c : Point n} (hc : 0 < c.1) (hr : c.1 < τ/64) (hy : ‖c.2‖ < τ/32)
    {e : Point n} (he : e ∈ ball ((1,0) : Point n) (1/8)) :
    spineRescale c.2 c.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ := by
  rw [mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, abs_lt, dist_zero_right] at he
  have hr₀ : 0 < e.1 := by linarith only [he.1.1]
  have hr₁ : e.1 < 9/8 := by linarith only [he.1.2]
  change (c.1 * e.1, c.2 + c.1 • e.2) ∈ _
  refine ⟨⟨mul_pos hc hr₀, ?_⟩, mem_ball_zero_iff.mpr ?_⟩
  · have h₁ := mul_lt_mul_of_pos_left hr₁ hc
    have h₂ := mul_lt_mul_of_pos_right hr (by norm_num : (0 : ℝ) < 9/8)
    linarith only [h₁, h₂, hc, hr]
  · have h₁ := (norm_add_le c.2 (c.1 • e.2))
    rw [norm_smul, Real.norm_of_nonneg hc.le] at h₁
    have h₂ := mul_lt_mul_of_pos_left he.2 hc
    have h₃ := mul_lt_mul_of_pos_right hr (by norm_num : (0 : ℝ) < 1/8)
    linarith only [h₁, h₂, h₃, hy, hc, hr]

set_option cleanup.letToHave false in
/-- The center and scaled displacement used to lift a nearby off-stratum
point through an annular chart. The smaller box keeps the entire normalized
base ball inside the physical parameter cylinder. -/
theorem SimonData.exists_nearestAlignedCoreCenter_of_mem_small_box
    (hs : SimonData chart M Φ b σ τ K ε bounds) (hτ : 0 < τ)
    {X : Vec (d+n)} (hX : splitCoords d n X ∈ box d n (τ/128))
    (hOff : X ∉ densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n))) :
    ∃ c : SimonAnnularCenter n τ,
      c.val.1 = dist X ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      IsMinOn (dist X) (densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)))
        ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      (∀ e ∈ ball ((1,0) : Point n) (1/8),
        spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ∧
      ∃ Q : Vec d × Vec n,
        splitCoords d n X = (Φ c.val.2,c.val.2) + c.val.1 • Q ∧
        ‖(inverseSpineRotation (fderiv ℝ Φ c.val.2) Q).1‖ = 1 ∧
        (inverseSpineRotation (fderiv ℝ Φ c.val.2) Q).2 = 0 := by
  let S := densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n))
  let p := splitCoords d n X
  obtain ⟨y,hy,_,hMin,hρ,hρτ,hAx,hRad⟩ := hs.exists_nearestStratumPoint_of_mem_small_box hτ hX hOff
  let o : Vec d × Vec n := (Φ y,y)
  let Y := (splitCoords d n).symm o
  let ρ := dist X Y
  change 0 < ρ at hρ
  change IsMinOn (dist X) S Y at hMin
  have hZero : (0 : Vec (d+n)) ∈ S := by
    have hz : (0 : Vec d × Vec n) ∈ stratumGraph Φ (2*τ) := by
      refine ⟨0,mem_ball_self (by positivity),?_⟩
      change (Φ 0,(0 : Vec n)) = 0
      rw [hs.graph_zero]
      rfl
    rw [← hs.density_graph] at hz
    obtain ⟨z,hz,hz0⟩ := hz.1
    have hEq : z = 0 := (splitCoords d n).injective (hz0.trans (map_zero _).symm)
    exact hEq ▸ hz
  have hp₁ : ‖p.1‖ < τ/128 := mem_ball_zero_iff.mp hX.1
  have hp₂ : ‖p.2‖ < τ/128 := mem_ball_zero_iff.mp hX.2
  have hDistZero : dist X 0 < τ/64 := by
    apply (sq_lt_sq₀ dist_nonneg (by positivity : 0 ≤ τ/64)).mp
    rw [dist_sq_splitCoords (d := d) (n := n) X 0, map_zero, Prod.fst_zero, Prod.snd_zero,
      sub_zero, sub_zero]
    have h₁ := (sq_lt_sq₀ (norm_nonneg p.1) (by positivity : 0 ≤ τ/128)).mpr hp₁
    have h₂ := (sq_lt_sq₀ (norm_nonneg p.2) (by positivity : 0 ≤ τ/128)).mpr hp₂
    change ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 < (τ/64)^2
    nlinarith only [h₁, h₂, sq_nonneg τ]
  have hρSmall : ρ < τ/64 := ((isMinOn_iff.mp hMin) 0 hZero).trans_lt hDistZero
  have hAxDist : ‖p.2-y‖ ≤ ρ := by
    apply (sq_le_sq₀ (norm_nonneg _) hρ.le).mp
    change _ ≤ dist X Y ^ 2
    rw [dist_sq_splitCoords (d := d) (n := n) X Y]
    rw [show splitCoords d n Y = o from (splitCoords d n).apply_symm_apply o]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hySmall : ‖y‖ < τ/32 := by
    have hy' := norm_add_le (y-p.2) p.2
    rw [sub_add_cancel, norm_sub_rev] at hy'
    linarith only [hy', hAxDist, hp₂, hρSmall, hτ]
  let c : SimonAnnularCenter n τ := ⟨(ρ,y),⟨⟨hρ,hρτ⟩,hy⟩⟩
  let Q : Vec d × Vec n := ρ⁻¹ • (p-o)
  have hQ : o + ρ • Q = p := by
    dsimp only [Q]
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul]
    abel
  let L := fderiv ℝ Φ y
  have hAlign : inverseSpineRotation L Q = ρ⁻¹ • inverseSpineRotation L (p-o) := by
    dsimp only [Q]
    rw [← inverseSpineRotationCLM_apply, map_smul, inverseSpineRotationCLM_apply]
  have hQRad : ‖(inverseSpineRotation L Q).1‖ = 1 := by
    change ‖(inverseSpineRotation L (p-o)).1‖ = ρ at hRad
    rw [hAlign]
    change ‖ρ⁻¹ • (inverseSpineRotation L (p-o)).1‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ.le), hRad, inv_mul_cancel₀ hρ.ne']
  have hQAx : (inverseSpineRotation L Q).2 = 0 := by
    change (inverseSpineRotation L (p-o)).2 = 0 at hAx
    rw [hAlign]
    change ρ⁻¹ • (inverseSpineRotation L (p-o)).2 = 0
    rw [hAx, smul_zero]
  have hInside (e : Point n) (he : e ∈ ball ((1,0) : Point n) (1/8)) :
      spineRescale y ρ e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ :=
    spineRescale_mem_simonAnnularCenter_of_small_center (c := (ρ,y)) hρ hρSmall hySmall he
  exact ⟨c,rfl,hMin,hInside,Q,hQ.symm,hQRad,hQAx⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 1000000 in
/-- The nearest-stratum rescaling of an off-stratum support point belongs to
the horizontal graph actually used to solve the physical slice at that center.
The margins keep both the target base and any inverse in the smaller solved
ball within the physical parameter cylinder of the same slice. -/
theorem SimonPhysicalSlice.exists_nearestWitnessCore_of_mem_support_small_box
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (hs : SimonData chart M Φ b σ τ K ε bounds) (hτ : 0 < τ)
    {X : Vec (d+n)} (hXS : X ∈ (weight M).support)
    (hX : splitCoords d n X ∈ box d n (τ/128))
    (hOff : X ∉ densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n))) :
    ∃ (c : SimonAnnularCenter n τ) (η δ : ℝ)
      (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val
        (bounds 2 (1/2)*ε*c.val.1^σ)),
      c.val.1 = dist X ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      IsMinOn (dist X) (densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)))
        ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      (∀ e ∈ ball ((1,0) : Point n) (1/8),
        spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ∧
      u.Localized ∧
      EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) ∧
      EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val) ∧
      ∃ z ∈ witnessParameterRegion Γ n 2,
        (z.1,z.2.2) ∈ ball ((1,0) : Point n) (1/16) ∧
        splitCoords d n X = (Φ c.val.2,c.val.2) + c.val.1 • unitAnnulusHorizontalGraph u.horizontal z := by
  obtain ⟨c,hRadius,hMin,hInside,Q,hXeq,hQRad,hQAx⟩ :=
    hs.exists_nearestAlignedCoreCenter_of_mem_small_box hτ hX hOff
  obtain ⟨η,δ,_,hδ,hSol⟩ := P.local_solutions
  obtain ⟨u,hLocal,hRot,hHeight,hGauge⟩ := hSol c
  have hSup : (Φ c.val.2,c.val.2) + c.val.1 • Q ∈ splitCoords d n '' (weight M).support := by
    rw [← hXeq]
    exact ⟨X,hXS,rfl⟩
  obtain ⟨z,hz,hCore,hGraph⟩ := u.exists_horizontal_preimage_in_core_of_aligned_midSphere
    hLocal c.property.1.1 hδ hRot hSup hQRad hQAx
  refine ⟨c,η,δ,u,hRadius,hMin,hInside,hLocal,hHeight,hGauge,z,hz,hCore,?_⟩
  rwa [hGraph]

set_option cleanup.letToHave false in
/-- The nearest-witness lift with the exact selected raw graph retained. In
particular its chart estimates apply to the horizontal height used by the
solved gauge and by the glued physical slice. -/
theorem SimonPhysicalSlice.exists_nearestSelectedWitnessCore_of_mem_support_small_box
    (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs χ)
    (hSelected : P.HasSelectedAnnularChartsAt η δ) (hδ : δ ≤ 1)
    (hs : SimonData chart M Φ b σ τ K ε bounds) (hτ : 0 < τ)
    {X : Vec (d+n)} (hXS : X ∈ (weight M).support)
    (hX : splitCoords d n X ∈ box d n (τ/128))
    (hOff : X ∉ densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n))) :
    ∃ (c : SimonAnnularCenter n τ) (raw : SimonAnnularGraph chart M Φ b bounds ε σ c.val)
      (u : SolvedSimonAnnulus chart hsphere M Φ b v R η δ c.val
        (bounds 2 (1/2)*ε*c.val.1^σ)),
      c.val.1 = dist X ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      IsMinOn (dist X) (densityStratum (k+n) M (surfaceVarifold (k+n) (modelCylinder Γ n)))
        ((splitCoords d n).symm (Φ c.val.2,c.val.2)) ∧
      (∀ e ∈ ball ((1,0) : Point n) (1/8),
        spineRescale c.val.2 c.val.1 e ∈ Ioo (0 : ℝ) (τ/16) ×ˢ ball (0 : Vec n) τ) ∧
      raw.CoversSolid ∧ u.horizontal = raw.horizontal ∧
      EqOn P.height (physicalAnnularHeight c.val u.normal) (physicalAnnularBaseBall c.val) ∧
      EqOn P.gauge (physicalAnnularGauge c.val (Φ c.val.2) u.gauge) (physicalAnnularBaseBall c.val) ∧
      ∃ z ∈ witnessParameterRegion Γ n 2,
        (z.1,z.2.2) ∈ ball ((1,0) : Point n) (1/16) ∧
        splitCoords d n X = (Φ c.val.2,c.val.2) + c.val.1 • unitAnnulusHorizontalGraph u.horizontal z := by
  obtain ⟨c,hRadius,hMin,hInside,Q,hXeq,hQRad,hQAx⟩ :=
    hs.exists_nearestAlignedCoreCenter_of_mem_small_box hτ hX hOff
  obtain ⟨raw,hCoverage,u,hHorizontal,hLocal,hRot,hHeight,hGauge⟩ := hSelected c
  have hSup : (Φ c.val.2,c.val.2) + c.val.1 • Q ∈ splitCoords d n '' (weight M).support := by
    rw [← hXeq]
    exact ⟨X,hXS,rfl⟩
  obtain ⟨z,hz,hCore,hGraph⟩ := u.exists_horizontal_preimage_in_core_of_aligned_midSphere
    hLocal c.property.1.1 hδ hRot hSup hQRad hQAx
  refine ⟨c,raw,u,hRadius,hMin,hInside,hCoverage,hHorizontal,hHeight,hGauge,z,hz,hCore,?_⟩
  rwa [hGraph]

end Schauder.Analyticity
