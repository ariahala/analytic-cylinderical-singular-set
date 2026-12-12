import Schauder.Analyticity.Deduction.TangentCylinderRecovery.SimonTiltedLabelAnalytic
import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonWitnessMixedAnnularSobolev

/-! # The angular rays of an original frozen Simon profile -/

namespace Schauder.Analyticity

open Set Metric

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} [CompactSpace Γ]
  {chart : NormalizedLinkChart A k} {hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1}
  {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {R η : ℝ} {y : Vec n}
  {q : PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)} {χ : SmoothNormalSection A}

/-- The horizontal trace vector of the frozen slice is its positive horizontal
radius times the original tangent-cylinder direction at the solved angle. -/
theorem IsFrozenSimonProfile.horizontalLinkTrace_eq
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label) (ξ : Γ) :
    horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val) ξ =
      q.horizontalRadius ξ • tangentHorizontalLinearMap (fderiv ℝ Φ y)
        (linkDirection (chart.height (b y)).val (q.horizontalAngle ξ)) := by
  have hroot := sub_eq_zero.mp (h.1.1 ξ).2.2
  change (q.horizontalRadius ξ) • (q.horizontalAngle ξ).val +
    tangentHorizontalHeight (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val)
      (q.horizontalRadius ξ,q.horizontalAngle ξ,(0 : Vec n)) =
    q.center + (1 : ℝ) • linkDirection (v q.label) ξ +
      linkPolarNormalTransportAt (v q.label) ξ (q.normal ξ) at hroot
  rw [← hβ, ← h.2.2.2.1 ξ, one_smul] at hroot
  change _ = horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val) ξ at hroot
  rw [← hroot]
  simp only [tangentHorizontalHeight, tangentHorizontalGraph, add_sub_cancel, map_zero,
    zero_add, map_smul]

/-- Straightening and normalization send each frozen ray to the original
deformed link at its solved angle. The ray is nonzero. -/
theorem IsFrozenSimonProfile.straightenedHorizontalDirection_eq
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label) (ξ : Γ) :
    let Ξ := horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val)
    Ξ ξ ≠ 0 ∧ straightenedHorizontalDirection (fderiv ℝ Φ y) Ξ ξ =
      linkDirection (chart.height (b y)).val (q.horizontalAngle ξ) := by
  let θ := linkDirection (chart.height (b y)).val (q.horizontalAngle ξ)
  have hθ : ‖θ‖ = 1 := by
    simpa only [θ, mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere (chart.height (b y)).val (q.horizontalAngle ξ)
        (hsphere (q.horizontalAngle ξ))
  have hr := (h.1.1 ξ).1
  let L := fderiv ℝ Φ y
  let Ξ := horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val)
  have htrace : Ξ ξ = q.horizontalRadius ξ • tangentHorizontalLinearMap L θ :=
    h.horizontalLinkTrace_eq hβ ξ
  have hΞ : horizontalStraighteningMap L (Ξ ξ) = q.horizontalRadius ξ • θ := by
    rw [htrace, map_smul, horizontalStraighteningMap_tangentHorizontalLinearMap]
  refine ⟨?_, ?_⟩
  · intro hzero
    change Ξ ξ = 0 at hzero
    rw [hzero, map_zero] at hΞ
    have hθ₀ := (smul_eq_zero.mp hΞ.symm).resolve_left hr.ne'
    rw [hθ₀, norm_zero] at hθ
    exact zero_ne_one hθ
  · change NormedSpace.normalize (horizontalStraighteningMap L (Ξ ξ)) = θ
    rw [hΞ, NormedSpace.normalize_smul_of_pos hr,
      NormedSpace.normalize_eq_self_of_norm_eq_one hθ]

/-- The rays of a frozen profile lie in the same centered cylinder used to
construct it, with its original tilt and normalized Simon label. -/
theorem IsFrozenSimonProfile.horizontalSliceCylinder_subset
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label) :
    horizontalSliceCylinder (fderiv ℝ Φ y)
      (horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val)) ⊆
        centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val := by
  let L := fderiv ℝ Φ y
  let w := (chart.height (b y)).val
  rw [centeredCylinder_eq_spine_union_tangentHorizontalGraph_image]
  rintro p ⟨ξ, r, hr, hp⟩
  rw [h.horizontalLinkTrace_eq hβ ξ, smul_smul] at hp
  rcases hr.eq_or_lt with hr₀ | hrPos
  · have he : p.1 = L p.2 := by simpa only [← hr₀, zero_mul, zero_smul, add_zero] using hp
    exact Or.inl ⟨p.2, Prod.ext he.symm rfl⟩
  · have hs : 0 < r * q.horizontalRadius ξ := mul_pos hrPos (h.1.1 ξ).1
    refine Or.inr ⟨(r*q.horizontalRadius ξ,q.horizontalAngle ξ,p.2),hs,Prod.ext ?_ rfl⟩
    simpa only [L, w, tangentHorizontalGraph, map_smul] using hp.symm

/-- The ray-cylinder hypothesis of the trace decoder is exactly coverage by
the frozen angular map. The original model directions are already embedded. -/
theorem IsFrozenSimonProfile.horizontalSliceCylinder_eq_iff_surjective
    (h : IsFrozenSimonProfile chart hsphere Φ b v R η y q χ)
    {β : chart.domain} (hβ : (chart.height β).val = v q.label) :
    horizontalSliceCylinder (fderiv ℝ Φ y)
      (horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val)) =
        centeredCylinder (fderiv ℝ Φ y) (chart.height (b y)).val ↔
      Function.Surjective q.horizontalAngle := by
  let L := fderiv ℝ Φ y
  let w := (chart.height (b y)).val
  let Ξ := horizontalLinkTrace chart q.center β (fun ω => (χ.val ω).val)
  constructor
  · intro hEq ζ
    have hRange := range_straightenedHorizontalDirection_eq L Ξ w hsphere
      (fun ξ => (h.straightenedHorizontalDirection_eq hβ ξ).1) hEq
    have hζ : linkDirection w ζ ∈ range (straightenedHorizontalDirection L Ξ) :=
      hRange.symm ▸ mem_range_self ζ
    obtain ⟨ξ,hξ⟩ := hζ
    rw [(h.straightenedHorizontalDirection_eq hβ ξ).2] at hξ
    exact ⟨ξ, (chart.minimal (b y)).1.injective hξ⟩
  · intro hsurj
    apply (h.horizontalSliceCylinder_subset hβ).antisymm
    rw [centeredCylinder_eq_spine_union_tangentHorizontalGraph_image]
    rintro p (⟨z,rfl⟩ | ⟨a,ha,rfl⟩)
    · obtain ⟨B,hB⟩ := (chart.minimal (b y)).2.2
      obtain ⟨_,ξ,rfl⟩ := hB.1.1
      exact ⟨ξ,0,le_rfl,by rw [zero_smul,add_zero]⟩
    · obtain ⟨ξ,hξ⟩ := hsurj a.2.1
      have hr := (h.1.1 ξ).1
      refine ⟨ξ,a.1 / q.horizontalRadius ξ,div_nonneg ha.le hr.le,?_⟩
      change L a.2.2 + tangentHorizontalLinearMap L (a.1 • linkDirection w a.2.1) =
        L a.2.2 + (a.1 / q.horizontalRadius ξ) • Ξ ξ
      have htrace : Ξ ξ = q.horizontalRadius ξ •
          tangentHorizontalLinearMap L (linkDirection w (q.horizontalAngle ξ)) :=
        h.horizontalLinkTrace_eq hβ ξ
      rw [htrace,smul_smul,div_mul_cancel₀ _ hr.ne',hξ,map_smul]

end Schauder.Analyticity
