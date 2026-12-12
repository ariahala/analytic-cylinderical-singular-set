import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkNormalRayTube

/-! # Recovering small spherical normal heights from the embedded link -/

namespace Schauder.Analyticity

open Metric Set
open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

open private inner_radial_normal from Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph

private def graphRay (v : NormalSection Γ) (θ : Γ) : LinkNormalRayCoordinates Γ :=
  let a := ‖θ.val + (v θ).val‖⁻¹
  ⟨(a, θ, (-a) • (v θ).val), (sphericalNormalFiber Γ θ).smul_mem _ (v θ).property⟩

private theorem graphRay_point (v : NormalSection Γ) (θ : Γ) :
    linkNormalRayPoint (graphRay v θ) = linkDirection v θ := by
  simp only [linkNormalRayPoint, graphRay, linkDirection, smul_add, neg_smul, sub_neg_eq_add]

private theorem one_le_norm_add_normal (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    1 ≤ ‖θ.val + (v θ).val‖ := by
  have hs := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero θ.val (v θ).val
    (inner_radial_normal θ (v θ))
  rw [hθ, one_mul] at hs
  nlinarith only [hs, norm_nonneg (θ.val + (v θ).val), sq_nonneg ‖(v θ).val‖]

private theorem graphRay_dist_center_le (v : NormalSection Γ) (θ : Γ) (hθ : ‖θ.val‖ = 1) :
    dist (graphRay v θ) (linkNormalRayCenter θ) ≤ ‖(v θ).val‖ := by
  let N := ‖θ.val + (v θ).val‖
  have hN : 1 ≤ N := one_le_norm_add_normal v θ hθ
  have hpos : 0 < N := zero_lt_one.trans_le hN
  have ha : N⁻¹ ≤ 1 := (inv_le_one₀ hpos).mpr hN
  have htriangle : N ≤ 1 + ‖(v θ).val‖ := by
    simpa only [hθ] using norm_add_le θ.val (v θ).val
  change max (dist N⁻¹ 1) (max (dist θ θ) (dist ((-N⁻¹) • (v θ).val) 0)) ≤ _
  rw [max_le_iff, max_le_iff, dist_self, dist_zero_right, Real.dist_eq,
    abs_of_nonpos (sub_nonpos.mpr ha), norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_nonneg (inv_nonneg.mpr hpos.le)]
  refine ⟨?_, norm_nonneg _, mul_le_of_le_one_left (norm_nonneg _) ha⟩
  calc -(N⁻¹ - 1) = N⁻¹ * (N - 1) := by rw [mul_sub, inv_mul_cancel₀ hpos.ne', mul_one]; ring
       _ ≤ N - 1 := mul_le_of_le_one_left (sub_nonneg.mpr hN) ha
       _ ≤ ‖(v θ).val‖ := by linarith only [htriangle]

/-- Two small spherical normal graphs with the same embedded image have the
same height section. One uniform height threshold works for all sections. -/
theorem exists_normalSection_eq_of_range_linkDirection_eq (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ (v w : NormalSection Γ),
      (∀ θ, ‖(v θ).val‖ < η) → (∀ θ, ‖(w θ).val‖ < η) →
      range (linkDirection v) = range (linkDirection w) → v = w := by
  obtain ⟨η, hη, hinj⟩ := exists_thickening_injOn_linkNormalRayPoint A hs
  refine ⟨η, hη, ?_⟩
  intro v w hv hw heq
  have hmem (u : NormalSection Γ) (θ : Γ) (hu : ‖(u θ).val‖ < η) :
      graphRay u θ ∈ thickening η (range (linkNormalRayCenter (Γ := Γ))) :=
    mem_thickening_iff.mpr ⟨_, ⟨θ, rfl⟩, (graphRay_dist_center_le u θ (hs θ)).trans_lt hu⟩
  funext θ
  have hθ : linkDirection v θ ∈ range (linkDirection w) := heq ▸ mem_range_self θ
  obtain ⟨ζ, hz⟩ := hθ
  have hcoord : graphRay w ζ = graphRay v θ := hinj (hmem w ζ (hw ζ)) (hmem v θ (hv θ)) (by
    simpa only [graphRay_point] using hz)
  have hangle : ζ = θ := congrArg (fun z : LinkNormalRayCoordinates Γ => z.val.2.1) hcoord
  subst ζ
  have hrad : ‖θ.val + (w θ).val‖⁻¹ = ‖θ.val + (v θ).val‖⁻¹ :=
    congrArg (fun z : LinkNormalRayCoordinates Γ => z.val.1) hcoord
  have hnormal : (-‖θ.val + (w θ).val‖⁻¹) • (w θ).val =
      (-‖θ.val + (v θ).val‖⁻¹) • (v θ).val :=
    congrArg (fun z : LinkNormalRayCoordinates Γ => z.val.2.2) hcoord
  rw [hrad] at hnormal
  have hpos := zero_lt_one.trans_le (one_le_norm_add_normal v θ (hs θ))
  exact Subtype.ext (smul_right_injective _ (neg_ne_zero.mpr (inv_ne_zero hpos.ne')) hnormal.symm)

end

end Schauder.Analyticity
