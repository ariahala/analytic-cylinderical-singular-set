import Schauder.Geometry.Sphere.LowModes.HmRotatedValueJetPairing
import Schauder.Geometry.Sphere.LowModes.HmRotationProjection
import Schauder.Geometry.Sphere.LowModes.HmLowJetSpanClosed

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

private theorem hmLowOrth_inner_coords (a b : Vec 3) :
    ⟪a, b⟫_ℝ = b 0 * a 0 + b 1 * a 1 + b 2 * a 2 := by
  have hreal (x y : ℝ) : ⟪x, y⟫_ℝ = y * x := by
    first
    | rfl
    | exact mul_comm x y
  simp only [PiLp.inner_apply, Fin.sum_univ_three, hreal]

private theorem hmLowOrth_sphere_inner (θ : hmSphere) :
    ⟪θ.val, θ.val⟫_ℝ = 1 := by
  have hθ : dist θ.val (0 : Vec 3) = 1 := Metric.mem_sphere.mp θ.property
  rw [dist_zero_right] at hθ
  rw [real_inner_self_eq_norm_sq, hθ, one_pow]

private theorem hmLowOrth_rotation_apply (c : Vec 3) (θ : hmSphere) (i : Fin 3) :
    hmRotationMode c θ i =
      (![c 1 * θ.val 2 - c 2 * θ.val 1, c 2 * θ.val 0 - c 0 * θ.val 2,
        c 0 * θ.val 1 - c 1 * θ.val 0] : Fin 3 → ℝ) i :=
  rfl

private theorem hmLowOrth_translation_tangent (θ : hmSphere) (c : Vec 3) :
    ⟪hmTangentProjection θ c, θ.val⟫_ℝ = 0 := by
  rw [hmTangentProjection, inner_sub_left, real_inner_smul_left,
    hmLowOrth_sphere_inner, mul_one, sub_self]

private theorem hmLowOrth_rotation_tangent (θ : hmSphere) (c : Vec 3) :
    ⟪hmRotationMode c θ, θ.val⟫_ℝ = 0 := by
  rw [hmLowOrth_inner_coords]
  simp [hmLowOrth_rotation_apply] <;> ring

private theorem hmLowOrth_rotation_twice (θ : hmSphere) (c : Vec 3) :
    hmRotationMode (hmRotationMode c θ) θ = -hmTangentProjection θ c := by
  have hunit := hmLowOrth_sphere_inner θ
  rw [hmLowOrth_inner_coords] at hunit
  have hproj (i : Fin 3) :
      (-hmTangentProjection θ c) i = -(c i - ⟪c, θ.val⟫_ℝ * θ.val i) := rfl
  apply (WithLp.equiv 2 _).injective
  funext i
  change hmRotationMode (hmRotationMode c θ) θ i = (-hmTangentProjection θ c) i
  fin_cases i
  · simp [hmLowOrth_rotation_apply, hproj, hmLowOrth_inner_coords]
    linear_combination -(c 0) * hunit
  · simp [hmLowOrth_rotation_apply, hproj, hmLowOrth_inner_coords]
    linear_combination -(c 1) * hunit
  · simp [hmLowOrth_rotation_apply, hproj, hmLowOrth_inner_coords]
    linear_combination -(c 2) * hunit

private theorem hmLowOrth_translation_continuous (c : Vec 3) :
    Continuous (fun θ : hmSphere => hmTangentProjection θ c) := by
  change Continuous (fun θ : hmSphere => c - ⟪c, θ.val⟫_ℝ • θ.val)
  have hval : Continuous (fun θ : hmSphere => θ.val) := continuous_subtype_val
  have hc : Continuous (fun _ : hmSphere => c) := continuous_const
  have hinner : Continuous (fun θ : hmSphere => ⟪c, θ.val⟫_ℝ) :=
    hc.inner hval
  exact hc.sub (hinner.smul hval)

private theorem hmLowOrth_rotation_continuous (c : Vec 3) :
    Continuous (hmRotationMode c) := by
  have hcoord (i : Fin 3) : Continuous (fun θ : hmSphere => θ.val i) := by
    have h : Continuous (fun v : Vec 3 => v i) := by
      first
      | exact PiLp.continuous_apply 2 _ i
      | exact PiLp.continuous_apply 2 i
      | exact PiLp.continuous_apply i
      | fun_prop
    exact h.comp continuous_subtype_val
  let f (θ : hmSphere) : Fin 3 → ℝ :=
    ![c 1 * θ.val 2 - c 2 * θ.val 1, c 2 * θ.val 0 - c 0 * θ.val 2,
      c 0 * θ.val 1 - c 1 * θ.val 0]
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_const.mul (hcoord 2)).sub (continuous_const.mul (hcoord 1))
    · exact (continuous_const.mul (hcoord 0)).sub (continuous_const.mul (hcoord 2))
    · exact (continuous_const.mul (hcoord 1)).sub (continuous_const.mul (hcoord 0))
  have hto : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → Vec 3) := by
    first
    | exact PiLp.continuous_toLp 2 _
    | exact PiLp.continuous_toLp 2
    | exact PiLp.continuous_toLp
    | exact (PiLp.homeomorph 2 (fun _ : Fin 3 => ℝ)).symm.continuous
    | fun_prop
  exact hto.comp hf

private theorem hmLowOrth_exists_value_jet (P : LinkAtlas 2 hmSphere)
    (f : hmSphere → Vec 3) (hf : Continuous f) :
    ∃ z : LinkJetL2 P 0, ∀ t : LinkJetIndex P 0,
      ∀ᵐ x ∂(volume : Measure (Vec 2)), (z t) x = hmWeightedJet P f t x := by
  refine ⟨WithLp.toLp 2 (fun t =>
    (P.memLp_hmWeightedJet_zero_of_continuous f hf t).toLp (hmWeightedJet P f t)), ?_⟩
  intro t
  exact (P.memLp_hmWeightedJet_zero_of_continuous f hf t).coeFn_toLp

private theorem hmLowOrth_weighted_zero (P : LinkAtlas 2 hmSphere)
    (f : hmSphere → Vec 3) (t : LinkJetIndex P 0) :
    hmWeightedJet P f t =
      (P.integrationCell t.2.1).indicator (fun x =>
        Real.sqrt (Real.sqrt (linkChartMetric (P.param t.2.1) x).det) •
          f (P.param t.2.1 x)) := by
  rcases t with ⟨j, i, a⟩
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [hmWeightedJet, hmChartJet]

/-- Pointwise rotation preserves orthogonality to translations and rotations at order zero. -/
theorem hm_mem_lowOrthogonal_of_represented_rotation
    (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : ∀ θ : hmSphere, ⟪u θ, θ.val⟫_ℝ = 0)
    (v w : LinkJetL2 P 0)
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (v t) x = hmWeightedJet P u t x)
    (hw : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
      (w t) x = hmWeightedJet P (fun θ => hmRotationMode (u θ) θ) t x)
    (hhigh : v ∈ (Submodule.span ℝ (hmLowJets P))ᗮ) :
    w ∈ (Submodule.span ℝ (hmLowJets P))ᗮ := by
  rw [Submodule.mem_orthogonal] at hhigh ⊢
  have hpair (f : hmSphere → Vec 3)
      (hf : ∀ θ : hmSphere, ⟪f θ, θ.val⟫_ℝ = 0) (z zR : LinkJetL2 P 0)
      (hz : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (z t) x = hmWeightedJet P f t x)
      (hzR : ∀ t : LinkJetIndex P 0, ∀ᵐ x ∂(volume : Measure (Vec 2)),
        (zR t) x = hmWeightedJet P (fun θ => hmRotationMode (f θ) θ) t x)
      (hzLow : z ∈ hmLowJets P) : ⟪zR, w⟫_ℝ = 0 :=
    (inner_hmRotatedValueJet_eq P hf hu hz hv hzR hw).trans
      (hhigh z (Submodule.subset_span hzLow))
  let pairing : LinkJetL2 P 0 →ₗ[ℝ] ℝ :=
    { toFun := fun z => ⟪z, w⟫_ℝ
      map_add' := by
        intro a b
        simp only [inner_add_left]
      map_smul' := by
        intro a b
        change ⟪a • b, w⟫_ℝ = a * ⟪b, w⟫_ℝ
        rw [real_inner_smul_left] }
  have hspan : Submodule.span ℝ (hmLowJets P) ≤ pairing.ker := by
    apply Submodule.span_le.mpr
    rintro z ⟨f, hf, hz⟩
    change ⟪z, w⟫_ℝ = 0
    rcases hf with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · obtain ⟨zR, hzR⟩ :=
        hmLowOrth_exists_value_jet P (hmRotationMode c) (hmLowOrth_rotation_continuous c)
      have hrot : (fun θ => hmRotationMode (hmRotationMode c θ) θ) =
          fun θ => -hmTangentProjection θ c :=
        funext fun θ => hmLowOrth_rotation_twice θ c
      have hneg (t : LinkJetIndex P 0) :
          ∀ᵐ x ∂(volume : Measure (Vec 2)),
            ((-z) t) x =
              hmWeightedJet P (fun θ => hmRotationMode (hmRotationMode c θ) θ) t x := by
        rw [hrot]
        filter_upwards [Lp.coeFn_neg (z t), hz t] with x hx hzx
        change (-(z t)) x = _
        change (-(z t)) x = -((z t) x) at hx
        rw [hx, hzx, hmLowOrth_weighted_zero, hmLowOrth_weighted_zero]
        by_cases hxCell : x ∈ P.integrationCell t.2.1
        · simp only [Set.indicator_of_mem hxCell, smul_neg]
        · simp only [Set.indicator_of_notMem hxCell, neg_zero]
      have h := hpair (hmRotationMode c) (fun θ => hmLowOrth_rotation_tangent θ c)
        zR (-z) hzR hneg ⟨hmRotationMode c, Or.inr ⟨c, rfl⟩, hzR⟩
      simpa only [inner_neg_left, neg_eq_zero] using h
    · obtain ⟨zT, hzT⟩ := hmLowOrth_exists_value_jet P
        (fun θ => hmTangentProjection θ c) (hmLowOrth_translation_continuous c)
      have hrot : (fun θ => hmRotationMode (hmTangentProjection θ c) θ) =
          hmRotationMode c :=
        funext fun θ => hmRotationMode_tangentProjection θ c
      apply hpair (fun θ => hmTangentProjection θ c)
        (fun θ => hmLowOrth_translation_tangent θ c) zT z hzT
      · rw [hrot]
        exact hz
      · exact ⟨(fun θ => hmTangentProjection θ c), Or.inl ⟨c, rfl⟩, hzT⟩
  intro z hz
  exact LinearMap.mem_ker.mp (hspan hz)

end

end Schauder
