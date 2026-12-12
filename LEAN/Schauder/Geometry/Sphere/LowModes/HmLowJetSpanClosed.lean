import Schauder.Geometry.Sphere.Sobolev.HmContinuousValueJetMemLp
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace Schauder

open MeasureTheory
open scoped BigOperators InnerProductSpace

noncomputable section

private theorem hmLowJet_weighted_zero (P : LinkAtlas 2 hmSphere)
    (u : hmSphere → Vec 3) (t : LinkJetIndex P 0) :
    hmWeightedJet P u t =
      (P.integrationCell t.2.1).indicator (fun p =>
        Real.sqrt (Real.sqrt (linkChartMetric (P.param t.2.1) p).det) •
          u (P.param t.2.1 p)) := by
  rcases t with ⟨j, i, a⟩
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp [hmWeightedJet, hmChartJet]

private def hmLowJetValue (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : Continuous u) : LinkJetL2 P 0 :=
  WithLp.toLp 2 (fun t => (P.memLp_hmWeightedJet_zero_of_continuous u hu t).toLp
    (hmWeightedJet P u t))

private theorem hmLowJetValue_ae (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : Continuous u) (t : LinkJetIndex P 0) :
    ∀ᵐ p ∂(volume : Measure (Vec 2)), (hmLowJetValue P u hu t) p =
      hmWeightedJet P u t p :=
  (P.memLp_hmWeightedJet_zero_of_continuous u hu t).coeFn_toLp

private theorem hmLowJetValue_eq (P : LinkAtlas 2 hmSphere) (u : hmSphere → Vec 3)
    (hu : Continuous u) (v : LinkJetL2 P 0)
    (hv : ∀ t : LinkJetIndex P 0, ∀ᵐ p ∂(volume : Measure (Vec 2)),
      (v t) p = hmWeightedJet P u t p) :
    v = hmLowJetValue P u hu := by
  apply (WithLp.equiv 2 _).injective
  funext t
  change v t = hmLowJetValue P u hu t
  apply Lp.ext
  filter_upwards [hv t, hmLowJetValue_ae P u hu t] with p hp hjet
  exact hp.trans hjet.symm

private def hmLowJetLinear (P : LinkAtlas 2 hmSphere)
    (F : Vec 3 →ₗ[ℝ] (hmSphere → Vec 3)) (hF : ∀ c, Continuous (F c)) :
    Vec 3 →ₗ[ℝ] LinkJetL2 P 0 where
  toFun c := hmLowJetValue P (F c) (hF c)
  map_add' c d := by
    symm
    apply hmLowJetValue_eq
    intro t
    let v := hmLowJetValue P (F c) (hF c) t
    let w := hmLowJetValue P (F d) (hF d) t
    change ∀ᵐ p ∂(volume : Measure (Vec 2)), (v + w) p =
      hmWeightedJet P (F (c + d)) t p
    filter_upwards [Lp.coeFn_add v w, hmLowJetValue_ae P (F c) (hF c) t,
      hmLowJetValue_ae P (F d) (hF d) t] with p hp hc hd
    rw [hp]
    change v p + w p = _
    rw [hc, hd]
    simp only [hmLowJet_weighted_zero, F.map_add, Pi.add_apply]
    by_cases hx : p ∈ P.integrationCell t.2.1
    · simp only [Set.indicator_of_mem hx, smul_add]
    · simp only [Set.indicator_of_notMem hx, add_zero]
  map_smul' a c := by
    symm
    apply hmLowJetValue_eq
    intro t
    let v := hmLowJetValue P (F c) (hF c) t
    change ∀ᵐ p ∂(volume : Measure (Vec 2)), (a • v) p =
      hmWeightedJet P (F (a • c)) t p
    filter_upwards [Lp.coeFn_smul a v, hmLowJetValue_ae P (F c) (hF c) t] with p hp hc
    rw [hp]
    change a • v p = _
    rw [hc]
    simp only [hmLowJet_weighted_zero, F.map_smul, Pi.smul_apply]
    by_cases hx : p ∈ P.integrationCell t.2.1
    · simp only [Set.indicator_of_mem hx, smul_smul]
      rw [mul_comm]
    · simp only [Set.indicator_of_notMem hx, smul_zero]

private def hmLowJetTranslation : Vec 3 →ₗ[ℝ] (hmSphere → Vec 3) where
  toFun c θ := hmTangentProjection θ c
  map_add' c d := by
    funext θ
    change hmTangentProjection θ (c + d) =
      hmTangentProjection θ c + hmTangentProjection θ d
    simp only [hmTangentProjection, inner_add_left, add_smul]
    abel
  map_smul' a c := by
    funext θ
    change hmTangentProjection θ (a • c) = a • hmTangentProjection θ c
    simp only [hmTangentProjection, real_inner_smul_left, smul_sub, smul_smul]

private theorem hmLowJetTranslation_continuous (c : Vec 3) :
    Continuous (hmLowJetTranslation c) := by
  change Continuous (fun θ : hmSphere => c - ⟪c, θ.val⟫_ℝ • θ.val)
  have hval : Continuous (fun θ : hmSphere => θ.val) := continuous_subtype_val
  have hc : Continuous (fun _ : hmSphere => c) := continuous_const
  have hinner : Continuous (fun θ : hmSphere => ⟪c, θ.val⟫_ℝ) :=
    hc.inner hval
  exact hc.sub (hinner.smul hval)

private theorem hmLowJet_rotation_apply (c : Vec 3) (θ : hmSphere) (i : Fin 3) :
    hmRotationMode c θ i =
      (![c 1 * θ.val 2 - c 2 * θ.val 1, c 2 * θ.val 0 - c 0 * θ.val 2,
        c 0 * θ.val 1 - c 1 * θ.val 0] : Fin 3 → ℝ) i :=
  rfl

private def hmLowJetRotation : Vec 3 →ₗ[ℝ] (hmSphere → Vec 3) where
  toFun := hmRotationMode
  map_add' c d := by
    funext θ
    apply (WithLp.equiv 2 _).injective
    funext i
    change hmRotationMode (c + d) θ i = hmRotationMode c θ i + hmRotationMode d θ i
    have h (k : Fin 3) : (c + d) k = c k + d k := rfl
    fin_cases i <;> simp [hmLowJet_rotation_apply, h] <;> ring
  map_smul' a c := by
    funext θ
    apply (WithLp.equiv 2 _).injective
    funext i
    change hmRotationMode (a • c) θ i = a * hmRotationMode c θ i
    have h (k : Fin 3) : (a • c) k = a * c k := rfl
    fin_cases i <;> simp [hmLowJet_rotation_apply, h] <;> ring

private theorem hmLowJetRotation_continuous (c : Vec 3) :
    Continuous (hmLowJetRotation c) := by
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

theorem isClosed_span_hmLowJets (P : LinkAtlas 2 hmSphere) :
    IsClosed ((Submodule.span ℝ (hmLowJets P)) : Set (LinkJetL2 P 0)) := by
  let T := hmLowJetLinear P hmLowJetTranslation hmLowJetTranslation_continuous
  let R := hmLowJetLinear P hmLowJetRotation hmLowJetRotation_continuous
  let b (i : Fin 3) : Vec 3 := EuclideanSpace.single i 1
  let gen : Fin 3 ⊕ Fin 3 → LinkJetL2 P 0 :=
    Sum.elim (fun i => T (b i)) (fun i => R (b i))
  have hcoord (c : Vec 3) : (∑ i : Fin 3, c i • b i) = c := by
    apply (WithLp.equiv 2 _).injective
    funext i
    let ev : Vec 3 →ₗ[ℝ] ℝ :=
      { toFun := fun v => v i
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    change ev (∑ k : Fin 3, c k • b k) = ev c
    rw [map_sum]
    change (∑ k : Fin 3, c k * b k i) = c i
    have hb (k : Fin 3) : b k i = if i = k then 1 else 0 := by
      by_cases h : i = k
      · subst k
        simp [b, EuclideanSpace.single]
      · simp [b, EuclideanSpace.single, h, Ne.symm h]
    simp [hb, mul_ite]
  have hmem (L : Vec 3 →ₗ[ℝ] LinkJetL2 P 0)
      (hL : ∀ i, L (b i) ∈ Submodule.span ℝ (Set.range gen)) (c : Vec 3) :
      L c ∈ Submodule.span ℝ (Set.range gen) := by
    rw [← hcoord c, map_sum]
    refine Submodule.sum_mem _ ?_
    intro i _
    rw [map_smul]
    exact Submodule.smul_mem _ (c i) (hL i)
  have hspan : Submodule.span ℝ (hmLowJets P) = Submodule.span ℝ (Set.range gen) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro v ⟨u, hu, hv⟩
      rcases hu with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · have he : v = T c :=
          hmLowJetValue_eq P (hmLowJetTranslation c)
            (hmLowJetTranslation_continuous c) v hv
        rw [he]
        exact hmem T (fun i => Submodule.subset_span ⟨Sum.inl i, rfl⟩) c
      · have he : v = R c :=
          hmLowJetValue_eq P (hmLowJetRotation c)
            (hmLowJetRotation_continuous c) v hv
        rw [he]
        exact hmem R (fun i => Submodule.subset_span ⟨Sum.inr i, rfl⟩) c
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      apply Submodule.subset_span
      cases i with
      | inl i =>
          exact ⟨hmLowJetTranslation (b i), Or.inl ⟨b i, rfl⟩,
            hmLowJetValue_ae P (hmLowJetTranslation (b i))
              (hmLowJetTranslation_continuous (b i))⟩
      | inr i =>
          exact ⟨hmLowJetRotation (b i), Or.inr ⟨b i, rfl⟩,
            hmLowJetValue_ae P (hmLowJetRotation (b i))
              (hmLowJetRotation_continuous (b i))⟩
  rw [hspan]
  letI : FiniteDimensional ℝ (Submodule.span ℝ (Set.range gen)) := by
    first
    | exact FiniteDimensional.span_of_finite ℝ (Set.finite_range gen)
    | exact FiniteDimensional.span_of_finite (Set.finite_range gen)
    | exact (Set.finite_range gen).finiteDimensional_span
  exact Submodule.closed_of_finiteDimensional _

end

end Schauder
