import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceTangentCylinder
import Schauder.Analyticity.GeometricParametrization.NonlinearSlice.NonlinearSliceGaugeNormalizedData

/-! # Identification of transported tangent roots on the fixed comparison atlas -/

namespace Schauder.Analyticity

open Metric Set

variable {l d n : ℕ} {Γ : Set (Vec d)} {B : Type*}

/-- Dilating a unit root by a factor at most two multiplies its distance from the
model by at most two. The angular coordinate is fixed by the dilation. -/
theorem unitAnnulusSimilarityRoot_mem_ball_of_half
    (e : Point n) (θ : Γ) (z : UnitAnnulusPhysicalRoot Γ) {η δ : ℝ}
    (hr : 0 < e.1) (hr' : e.1 ≤ 2) (hη : η ≤ δ/2)
    (hz : z ∈ ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η) :
    unitAnnulusSimilarityRoot e.1 z ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) δ := by
  change max (dist z.1 1) (max (dist z.2.1 θ) (dist z.2.2 0)) < η at hz
  simp only [max_lt_iff, dist_zero_right] at hz
  have hηpos := (norm_nonneg _).trans_lt hz.2.2
  have hscale {x : ℝ} (hx : x < η) : e.1*x < δ :=
    (mul_lt_mul_of_pos_left hx hr).trans_le
      ((mul_le_mul_of_nonneg_right hr' hηpos.le).trans (by linarith only [hη]))
  change max (dist (e.1*z.1) e.1) (max (dist z.2.1 θ) (dist (e.1 • z.2.2) 0)) < δ
  simp only [max_lt_iff, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  refine ⟨?_,hz.2.1.trans_le (by linarith only [hη,hηpos]),hscale hz.2.2⟩
  rw [Real.dist_eq, ← mul_sub_one, abs_mul, abs_of_pos hr]
  exact hscale hz.1

variable [NormedAddCommGroup B] [NormedSpace ℝ B]
variable {A : LinkAtlas l Γ} {C : AnnularChartCover A}
variable {Θ : B × Γ → Vec d} {T : B × Γ → Vec d →L[ℝ] Vec d}
variable {G : Fin C.count → Set (ℝ × Vec l × Vec n)} {H : ℕ → ℝ}

/-- A near-model tangent root at the unit base transports to the unique root
in the entire atlas ball at the moved trial, including its radius and angle. -/
theorem tangentGaugeRoot_eq_similarity
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j)
      (tangentHorizontalHeight L Q) P.threshold)
    (e : Point n) (he : e ∈ unitAnnulusNormalizedBase n) (t : Vec d × B)
    (η : ℝ) (hη : η ≤ P.tolerance/2)
    (hcenter : ‖L e.2 + e.1 • t.1‖ < P.threshold) (hlabel : ‖t.2‖ < P.threshold)
    (θ : Γ) (z w : UnitAnnulusPhysicalRoot Γ)
    (hz : z ∈ ball (unitAnnulusPhysicalModel (1,θ,(0 : Vec n))) η)
    (hroot : UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) t.1 t.2 (1,θ,0) z)
    (hw : w ∈ ball (unitAnnulusPhysicalModel (e.1,θ,e.2)) P.tolerance)
    (hroot' : UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q)
      (L e.2+e.1•t.1) t.2 (e.1,θ,e.2) w) :
    w = unitAnnulusSimilarityRoot e.1 z := by
  have hr : 0 < e.1 := lt_trans (by norm_num) he.1.1
  have hr' : e.1 ≤ 2 := le_trans he.1.2.le (by norm_num)
  let x : UnitAnnulusPhysicalBase Γ n := (e.1,θ,e.2)
  have hx : x ∈ unitAnnulusClosedPhysicalCore Γ n (1/2) 2 1 :=
    ⟨⟨le_trans (by norm_num) he.1.1.le,hr'⟩,mem_univ _,
      ball_subset_closedBall (ball_subset_ball (by norm_num : (1/2:ℝ) ≤ 1) he.2)⟩
  let u := tangentHorizontalHeight L Q
  have htransport : UnitAnnulusPhysicalIsRoot Θ T u (L e.2+e.1•t.1) t.2 x
      (unitAnnulusSimilarityRoot e.1 z) := by
    have h := unitAnnulusPhysicalIsRoot_similarity_iff Θ T (L e.2) e.2 hr.ne'
      u t.1 t.2 (1,θ,0) z
    simpa only [u,unitAnnulusSimilarityBase,mul_one,smul_zero,add_zero,
      tangentHorizontalHeight_similarity L Q e.2 hr.ne'] using
      h.mpr (by simpa only [u,tangentHorizontalHeight_similarity L Q e.2 hr.ne'] using hroot)
  have huniq := P.root u u (fun j => ⟨hsmall j,hsmall j⟩) 0 (by constructor <;> norm_num)
    x hx _ t.2 hcenter hlabel
  simp only [sub_zero,one_smul,zero_smul,add_zero] at huniq
  exact huniq.unique ⟨hw,hroot'⟩
    ⟨unitAnnulusSimilarityRoot_mem_ball_of_half e θ z hr hr' hη hz,htransport⟩

/-- For a tangent cylinder, the actual angular normal at the transported trial
is the radius times its unit-base value. Both normals are extracted from the
physical moment solve. Uniqueness in the atlas ball identifies the transported
root even when it leaves the smaller ball used by the moment solve. -/
theorem tangentGaugeNormal_similarity_of_matching
    (P : UnitAnnulusPhysicalComparisonAtlas C Θ T G H) (L : Vec n →L[ℝ] Vec d) (Q : Γ → Vec d)
    (hsmall : ∀ j, UnitAnnulusHorizontalChartSmall A (C.index j) (G j)
      (tangentHorizontalHeight L Q) P.threshold)
    (e : Point n) (he : e ∈ unitAnnulusNormalizedBase n) (t : Vec d × B)
    (η : ℝ) (hη : η ≤ P.tolerance/2)
    (hcenter : ‖L e.2 + e.1 • t.1‖ < P.threshold) (hlabel : ‖t.2‖ < P.threshold)
    (fbase fmoved : C(Γ,Vec d))
    (hbase : ∀ θ : Γ, let x : UnitAnnulusPhysicalBase Γ n := (1,θ,0)
      (∃ z ∈ ball (unitAnnulusPhysicalModel x) η,
        UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) t.1 t.2 x z) ∧
      (∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
        UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) t.1 t.2 x z → fbase θ=z.2.2))
    (hmoved : ∀ θ : Γ, let x : UnitAnnulusPhysicalBase Γ n := (e.1,θ,e.2)
      (∃ z ∈ ball (unitAnnulusPhysicalModel x) η,
        UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) (L e.2+e.1•t.1) t.2 x z) ∧
      (∀ z ∈ ball (unitAnnulusPhysicalModel x) η,
        UnitAnnulusPhysicalIsRoot Θ T (tangentHorizontalHeight L Q) (L e.2+e.1•t.1) t.2 x z →
        fmoved θ=z.2.2)) :
    fmoved = e.1 • fbase := by
  apply ContinuousMap.ext
  intro θ
  obtain ⟨z,hz,hroot⟩ := (hbase θ).1
  obtain ⟨w,hw,hroot'⟩ := (hmoved θ).1
  have hw' := ball_subset_ball (hη.trans (half_le_self P.tolerance_pos.le)) hw
  have heq := tangentGaugeRoot_eq_similarity P L Q hsmall e he t η hη hcenter hlabel
    θ z w hz hroot hw' hroot'
  change fmoved θ = e.1 • fbase θ
  rw [(hmoved θ).2 w hw hroot',(hbase θ).2 z hz hroot]
  exact congrArg (fun v : UnitAnnulusPhysicalRoot Γ => v.2.2) heq

end Schauder.Analyticity
