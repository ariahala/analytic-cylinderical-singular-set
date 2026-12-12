import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularOverlap

/-! # Normalized gauges of one horizontal graph in two annular frames -/

namespace Schauder.Analyticity

open Set Metric

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)}

/-- Changing frame scales the radial and normal errors by the dilation factor
and preserves the angular error. -/
theorem unitAnnulusSimilarityRoot_mem_modelBall
    {c η δ : ℝ} (hc : 0 < c) (hη : η ≤ δ) (hcη : c * η ≤ δ)
    {x : UnitAnnulusPhysicalBase Γ n} (Y : Vec n) {z : UnitAnnulusPhysicalRoot Γ}
    (hz : z ∈ ball (unitAnnulusPhysicalModel x) η) :
    unitAnnulusSimilarityRoot c z ∈
      ball (unitAnnulusPhysicalModel (unitAnnulusSimilarityBase Y c x)) δ := by
  change max (dist z.1 x.1) (max (dist z.2.1 x.2.1) (dist z.2.2 0)) < η at hz
  simp only [max_lt_iff,dist_zero_right] at hz
  change max (dist (c*z.1) (c*x.1)) (max (dist z.2.1 x.2.1) (dist (c • z.2.2) 0)) < δ
  simp only [max_lt_iff,dist_zero_right,norm_smul,Real.norm_of_nonneg hc.le,Real.dist_eq,
    ← mul_sub,abs_mul,abs_of_pos hc]
  exact ⟨(mul_lt_mul_of_pos_left hz.1 hc).trans_le hcη,hz.2.1.trans_le hη,
    (mul_lt_mul_of_pos_left hz.2.2 hc).trans_le hcη⟩

variable [CompactSpace Γ] {A : LinkAtlas l Γ} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {k : ℕ}
variable {Θ : ↥(linkDegreeOneSubspace A k) × Γ → Vec d}
variable {T : ↥(linkDegreeOneSubspace A k) × Γ → Vec d →L[ℝ] Vec d}
variable {h : UnitAnnulusPhysicalBase Γ n → Vec d} {R₀ η₀ δ₀ R₁ η₁ δ₁ : ℝ}
variable {e : Point n} {g₀ g₁ : Vec d × ↥(linkDegreeOneSubspace A k)} {v₀ v₁ : C(Γ, Vec d)}

set_option maxHeartbeats 800000 in
/-- The two moment solves on a horizontal graph before and after recentering
and positive dilation agree wherever the transported trial is admissible.
The similarity furnishes the required pointwise lifts. -/
theorem IsSolvedPhysicalGaugeAt.eq_similarity {a : Vec d} {Y : Vec n} {c : ℝ}
    (hc : 0 < c) (hc' : c ≤ 2) (hη : η₀ ≤ δ₁/2)
    (h₀ : IsSolvedPhysicalGaugeAt A hsphere k Θ T
      (unitAnnulusSimilarityHeight a Y c h) R₀ η₀ δ₀ e g₀ v₀)
    (h₁ : IsSolvedPhysicalGaugeAt A hsphere k Θ T h R₁ η₁ δ₁
      (c * e.1,Y + c • e.2) g₁ v₁)
    (htrial : (a + c • g₀.1,g₀.2) ∈ closedBall (0 : Vec d × ↥(linkDegreeOneSubspace A k)) R₁) :
    (a + c • g₀.1,g₀.2) = g₁ ∧ c • v₀ = v₁ := by
  refine IsSolvedPhysicalGaugeAt.eq_of_horizontal_lifts (A₀ := a) (Y := Y) (c := c) hc h₀ h₁ htrial ?_
  intro θ s ω hz _
  have hηpos := dist_nonneg.trans_lt (mem_ball.mp hz)
  have hδ : 0 ≤ δ₁ := by linarith only [hηpos,hη]
  have hcη : c * η₀ ≤ δ₁ := calc
    _ ≤ c * (δ₁/2) := mul_le_mul_of_nonneg_left hη hc.le
    _ ≤ 2 * (δ₁/2) := mul_le_mul_of_nonneg_right hc' (div_nonneg hδ (by norm_num))
    _ = δ₁ := by ring
  have hnear := unitAnnulusSimilarityRoot_mem_modelBall (x := (e.1,θ,e.2)) (z := (s,ω,v₀ θ))
    hc (hη.trans (half_le_self hδ)) hcη Y hz
  exact ⟨c*s,ω,hnear,
    (unitAnnulusHorizontalGraph_similarity a Y hc.ne' h (s,ω,e.2)).symm⟩

omit [CompactSpace Γ] in
/-- Annular recenterings of the same parent graph compose, with the outer
origin measured in the units of the parent. -/
theorem unitAnnulusSimilarityHeight_comp (h : UnitAnnulusPhysicalBase Γ n → Vec d)
    (a₀ a₁ : Vec d) (Y₀ Y₁ : Vec n) {r₀ r₁ : ℝ} (hr₁ : r₁ ≠ 0) :
    unitAnnulusSimilarityHeight a₀ Y₀ r₀ (unitAnnulusSimilarityHeight a₁ Y₁ r₁ h) =
      unitAnnulusSimilarityHeight (a₁+r₁ • a₀) (Y₁+r₁ • Y₀) (r₁*r₀) h := by
  funext x
  have hbase : unitAnnulusSimilarityBase Y₁ r₁ (unitAnnulusSimilarityBase Y₀ r₀ x) =
      unitAnnulusSimilarityBase (Y₁+r₁ • Y₀) (r₁*r₀) x := by
    rcases x with ⟨s,θ,y⟩
    simp only [unitAnnulusSimilarityBase,mul_assoc,smul_add,smul_smul,add_assoc]
  simp only [unitAnnulusSimilarityHeight,hbase,mul_inv_rev,← smul_smul]
  congr 1
  simp only [sub_add_eq_sub_sub,smul_sub,smul_smul,inv_mul_cancel₀ hr₁,one_smul]

/-- Independent moment solves in two annular rescalings of a common horizontal
height give identical center, label and normal in parent coordinates. -/
theorem IsSolvedPhysicalGaugeAt.eq_of_common_horizontal_height
    {a₀ a₁ : Vec d} {Y₀ Y₁ : Vec n} {r₀ r₁ : ℝ}
    (hr₀ : 0 < r₀) (hr₁ : 0 < r₁) (hc : r₀/r₁ ≤ 2) (hη : η₀ ≤ δ₁/2)
    (h₀ : IsSolvedPhysicalGaugeAt A hsphere k Θ T (unitAnnulusSimilarityHeight a₀ Y₀ r₀ h)
      R₀ η₀ δ₀ e g₀ v₀)
    (h₁ : IsSolvedPhysicalGaugeAt A hsphere k Θ T (unitAnnulusSimilarityHeight a₁ Y₁ r₁ h)
      R₁ η₁ δ₁ ((r₀/r₁)*e.1,r₁⁻¹ • (Y₀-Y₁)+(r₀/r₁) • e.2) g₁ v₁)
    (htrial : (r₁⁻¹ • (a₀-a₁)+(r₀/r₁) • g₀.1,g₀.2) ∈
      closedBall (0 : Vec d × ↥(linkDegreeOneSubspace A k)) R₁) :
    a₀ + r₀ • g₀.1 = a₁ + r₁ • g₁.1 ∧ g₀.2 = g₁.2 ∧ r₀ • v₀ = r₁ • v₁ := by
  have hscale : r₁ * (r₀/r₁) = r₀ := by field_simp
  have hshift {V : Type} [AddCommGroup V] [Module ℝ V] (u v : V) :
      v + r₁ • (r₁⁻¹ • (u-v)) = u := by
    rw [smul_smul,mul_inv_cancel₀ hr₁.ne',one_smul,add_comm,sub_add_cancel]
  have hcomp := unitAnnulusSimilarityHeight_comp h (r₁⁻¹ • (a₀-a₁)) a₁
    (r₁⁻¹ • (Y₀-Y₁)) Y₁ (r₀ := r₀/r₁) hr₁.ne'
  rw [hshift a₀ a₁,hshift Y₀ Y₁,hscale] at hcomp
  rw [← hcomp] at h₀
  obtain ⟨hg,hv⟩ := h₀.eq_similarity (div_pos hr₀ hr₁) hc hη h₁ htrial
  rw [← hg,← hv]
  change a₀ + r₀ • g₀.1 = a₁ + r₁ • (r₁⁻¹ • (a₀-a₁)+(r₀/r₁) • g₀.1) ∧
    g₀.2 = g₀.2 ∧ r₀ • v₀ = r₁ • ((r₀/r₁) • v₀)
  rw [smul_add,← add_assoc,hshift a₀ a₁,smul_smul,smul_smul,hscale]
  exact ⟨rfl,rfl,rfl⟩

end

end Schauder.Analyticity
