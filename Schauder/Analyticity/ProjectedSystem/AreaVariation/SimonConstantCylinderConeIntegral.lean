import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonConstantCylinderLinkAtlas
import Schauder.StationaryLinkCone

/-! # Atlas invariance of the transverse cone first variation -/

namespace Schauder.Analyticity

open Set MeasureTheory Metric
open scoped InnerProductSpace

noncomputable section

variable {d l : ℕ} {Γ : Set (Vec d)}

private def coneFirstVariationDensity (l : ℕ) (X : Vec d → Vec d) (z : ℝ × Γ) : ℝ :=
  let θ := z.2
  let DX := fderiv ℝ X (z.1 • θ.val)
  z.1 ^ l * (⟪DX θ.val, θ.val⟫_ℝ +
    ∑ j : Fin d, let e := (projectedTangentCoord θ j).val; ⟪DX e, e⟫_ℝ)

private theorem continuous_coneFirstVariationDensity (A : LinkAtlas l Γ)
    {X : Vec d → Vec d} (hX : ContDiff ℝ 1 X) :
    Continuous (coneFirstVariationDensity (Γ := Γ) l X) := by
  have hθ : Continuous (fun z : ℝ × Γ => z.2.val) := continuous_subtype_val.comp continuous_snd
  have hD : Continuous (fun z : ℝ × Γ => fderiv ℝ X (z.1 • z.2.val)) :=
    (hX.continuous_fderiv one_ne_zero).comp (continuous_fst.smul hθ)
  have he (j : Fin d) : Continuous (fun z : ℝ × Γ => (projectedTangentCoord z.2 j).val) := by
    change Continuous (fun z : ℝ × Γ => (linkTangentFiber Γ z.2).starProjection
      (EuclideanSpace.single j 1))
    exact ((continuous_linkTangentProjection A).comp continuous_snd).clm_apply continuous_const
  have hSum : Continuous (fun z : ℝ × Γ => ∑ j : Fin d,
      ⟪fderiv ℝ X (z.1 • z.2.val) (projectedTangentCoord z.2 j).val,
        (projectedTangentCoord z.2 j).val⟫_ℝ) :=
    continuous_finsetSum Finset.univ fun j _ => (hD.clm_apply (he j)).inner (he j)
  exact (continuous_fst.pow l).mul (((hD.clm_apply hθ).inner hθ).add hSum)

private theorem hasCompactSupport_coneFirstVariationDensity (A : LinkAtlas l Γ)
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) {X : Vec d → Vec d} (hc : HasCompactSupport X) :
    HasCompactSupport (coneFirstVariationDensity (Γ := Γ) l X) := by
  let : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Vec d)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_univ (X := Γ)))
  intro z hz
  have hs : z.1 • z.2.val ∈ tsupport X := by
    by_contra hn
    have hzero := fderiv_of_notMem_tsupport (𝕜 := ℝ) hn
    exact hz (by simp [coneFirstVariationDensity, hzero])
  have hnorm := mem_closedBall_zero_iff.mp (hR hs)
  rw [norm_smul, hunit z.2, mul_one, Real.norm_eq_abs, abs_le] at hnorm
  exact ⟨hnorm, mem_univ _⟩

open private LinkAtlas.isFiniteMeasure_riemannianVolume from Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

/-- Cone first variation against a compactly supported test is a single
intrinsic angular integral, independent of how the link is partitioned. -/
private theorem linkConeFirstVariation_eq_integral (A : LinkAtlas l Γ)
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) {X : Vec d → Vec d}
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    linkConeFirstVariation A X =
      ∫ θ, (∫ r in Ioi (0 : ℝ), coneFirstVariationDensity l X (r, θ)) ∂A.riemannianVolume := by
  let := LinkAtlas.isFiniteMeasure_riemannianVolume A
  have hI : Integrable (coneFirstVariationDensity (Γ := Γ) l X)
      ((volume : Measure ℝ).prod A.riemannianVolume) :=
    (continuous_coneFirstVariationDensity A hX).integrable_of_hasCompactSupport
      (hasCompactSupport_coneFirstVariationDensity A hunit hc)
  have hIr : Integrable (coneFirstVariationDensity (Γ := Γ) l X)
      ((volume.restrict (Ioi (0 : ℝ))).prod A.riemannianVolume) :=
    hI.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hf : Integrable (fun θ : Γ => ∫ r in Ioi (0 : ℝ), coneFirstVariationDensity l X (r, θ))
      A.riemannianVolume := hIr.swap.integral_prod_left
  exact (integral_link_eq_sum_chartCells A hf).symm

/-- Changing the smooth atlas on the same unit spherical link does not
change its cone first variation. -/
theorem linkConeFirstVariation_eq_for_other_atlas (A B : LinkAtlas l Γ)
    (hunit : ∀ θ : Γ, ‖θ.val‖ = 1) {X : Vec d → Vec d}
    (hX : ContDiff ℝ 1 X) (hc : HasCompactSupport X) :
    linkConeFirstVariation A X = linkConeFirstVariation B X := by
  rw [linkConeFirstVariation_eq_integral A hunit hX hc,
    linkConeFirstVariation_eq_integral B hunit hX hc, A.riemannianVolume_eq_for_other_atlas B]

/-- The cone of an embedded minimal normal graph is stationary in the
transported angular coordinates of its original link. -/
theorem is_stationary_link_cone_deformedLinkAtlas (A : LinkAtlas l Γ)
    (v : SmoothNormalSection A) (h : isMinimalLinkGraph A v) :
    is_stationary_link_cone (deformedLinkAtlas A v h) := by
  obtain ⟨B,hB⟩ := h.2.2
  have hunit (θ : range (linkDirection v.val)) : ‖θ.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (hB.1.2.1 θ.property)
  intro X hX hc
  rw [linkConeFirstVariation_eq_for_other_atlas _ B hunit hX hc]
  exact hB.2.1 X hX hc

end

end Schauder.Analyticity
