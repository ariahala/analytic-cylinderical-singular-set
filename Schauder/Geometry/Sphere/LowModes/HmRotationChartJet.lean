import Schauder.Geometry.Sphere.LowModes.HmRotationProjection

namespace Schauder

open scoped InnerProductSpace

private noncomputable def hmRotationCross (a b : Vec 3) : Vec 3 :=
  WithLp.toLp 2 (![a 1 * b 2 - a 2 * b 1,
    a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] : Fin 3 → ℝ)

private theorem hmRotation_inner_coords (a b : Vec 3) :
    ⟪a, b⟫_ℝ = a 0 * b 0 + a 1 * b 1 + a 2 * b 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
  <;> ring

private theorem hmRotation_unit_coords (θ : hmSphere) :
    θ.val 0 * θ.val 0 + θ.val 1 * θ.val 1 + θ.val 2 * θ.val 2 = 1 := by
  have hn : ‖θ.val‖ = 1 := by
    simpa only [dist_zero_right] using Metric.mem_sphere.mp θ.property
  rw [← hmRotation_inner_coords, real_inner_self_eq_norm_sq, hn, one_pow]

private theorem hmRotation_project_tangent_pair (θ : hmSphere) (a b : Vec 3)
    (ha : ⟪a, θ.val⟫_ℝ = 0) (hb : ⟪b, θ.val⟫_ℝ = 0) :
    hmTangentProjection θ (hmRotationCross a b) = 0 := by
  let z := θ.val
  have hn := hmRotation_unit_coords θ
  rw [hmRotation_inner_coords] at ha hb
  change z 0 * z 0 + z 1 * z 1 + z 2 * z 2 = 1 at hn
  change a 0 * z 0 + a 1 * z 1 + a 2 * z 2 = 0 at ha
  change b 0 * z 0 + b 1 * z 1 + b 2 * z 2 = 0 at hb
  change hmRotationCross a b - ⟪hmRotationCross a b, z⟫_ℝ • z = 0
  ext i
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul,
    hmRotation_inner_coords]
  fin_cases i <;> simp [hmRotationCross]
  · linear_combination -(a 1 * b 2 - a 2 * b 1) * hn +
      (z 1 * b 2 - z 2 * b 1) * ha - (z 1 * a 2 - z 2 * a 1) * hb
  · linear_combination -(a 2 * b 0 - a 0 * b 2) * hn +
      (z 2 * b 0 - z 0 * b 2) * ha - (z 2 * a 0 - z 0 * a 2) * hb
  · linear_combination -(a 0 * b 1 - a 1 * b 0) * hn +
      (z 0 * b 1 - z 1 * b 0) * ha - (z 0 * a 1 - z 1 * a 0) * hb

private theorem hmRotation_proj_apply (v : Vec 3) (i : Fin 3) :
    EuclideanSpace.proj i v = v i := rfl

private theorem hmRotation_coord_hasFDerivAt {v : Vec 2 → Vec 3} {p : Vec 2}
    (hv : DifferentiableAt ℝ v p) (i : Fin 3) :
    HasFDerivAt (fun q => v q i) ((EuclideanSpace.proj i).comp (fderiv ℝ v p)) p := by
  let L : Vec 3 →L[ℝ] ℝ := EuclideanSpace.proj i
  change HasFDerivAt (L ∘ v) (L.comp (fderiv ℝ v p)) p
  exact L.hasFDerivAt.comp p hv.hasFDerivAt

private theorem hmRotation_partial_coord {v : Vec 2 → Vec 3} {p : Vec 2}
    (k : Fin 2) (hv : DifferentiableAt ℝ v p) (i : Fin 3) :
    chartPartial k v p i = chartPartial k (fun q => v q i) p :=
  (congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
    (hmRotation_coord_hasFDerivAt hv i).fderiv).symm

private theorem hmRotation_partial_cross {f g : Vec 2 → Vec 3} {p : Vec 2}
    (k : Fin 2) (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    chartPartial k (fun q => hmRotationCross (f q) (g q)) p =
      hmRotationCross (chartPartial k f p) (g p) +
        hmRotationCross (f p) (chartPartial k g p) := by
  let c (i j : Fin 3) (q : Vec 2) := f q i * g q j - f q j * g q i
  have hc (i j : Fin 3) :=
    ((hmRotation_coord_hasFDerivAt hf i).mul (hmRotation_coord_hasFDerivAt hg j)).sub
      ((hmRotation_coord_hasFDerivAt hf j).mul (hmRotation_coord_hasFDerivAt hg i))
  have hpartial (i j : Fin 3) :
      chartPartial k (c i j) p =
        (chartPartial k f p i * g p j + f p i * chartPartial k g p j) -
          (chartPartial k f p j * g p i + f p j * chartPartial k g p i) := by
    have h := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
      (hc i j).fderiv
    change fderiv ℝ (c i j) p (EuclideanSpace.single k 1) = _ at h
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      hmRotation_proj_apply, smul_eq_mul] at h
    unfold chartPartial
    rw [h]
    ring
  have hdiff : DifferentiableAt ℝ (fun q => hmRotationCross (f q) (g q)) p := by
    let e₀ : Vec 3 := WithLp.toLp 2 (![1, 0, 0] : Fin 3 → ℝ)
    let e₁ : Vec 3 := WithLp.toLp 2 (![0, 1, 0] : Fin 3 → ℝ)
    let e₂ : Vec 3 := WithLp.toLp 2 (![0, 0, 1] : Fin 3 → ℝ)
    have he : (fun q => hmRotationCross (f q) (g q)) =
        fun q => c 1 2 q • e₀ + c 2 0 q • e₁ + c 0 1 q • e₂ := by
      funext q
      ext i
      fin_cases i <;> simp [hmRotationCross, c, e₀, e₁, e₂]
    rw [he]
    exact (((hc 1 2).differentiableAt.smul (differentiableAt_const e₀)).add
      ((hc 2 0).differentiableAt.smul (differentiableAt_const e₁))).add
      ((hc 0 1).differentiableAt.smul (differentiableAt_const e₂))
  ext i
  rw [hmRotation_partial_coord k hdiff i]
  fin_cases i
  · change chartPartial k (c 1 2) p =
      (chartPartial k f p 1 * g p 2 - chartPartial k f p 2 * g p 1) +
        (f p 1 * chartPartial k g p 2 - f p 2 * chartPartial k g p 1)
    rw [hpartial]
    ring
  · change chartPartial k (c 2 0) p =
      (chartPartial k f p 2 * g p 0 - chartPartial k f p 0 * g p 2) +
        (f p 2 * chartPartial k g p 0 - f p 0 * chartPartial k g p 2)
    rw [hpartial]
    ring
  · change chartPartial k (c 0 1) p =
      (chartPartial k f p 0 * g p 1 - chartPartial k f p 1 * g p 0) +
        (f p 0 * chartPartial k g p 1 - f p 1 * chartPartial k g p 0)
    rw [hpartial]
    ring

private theorem hmRotation_partial_position_tangent (x : Vec 2 → hmSphere)
    (p : Vec 2) (k : Fin 2) (hx : DifferentiableAt ℝ (fun q => (x q).val) p) :
    ⟪chartPartial k (fun q => (x q).val) p, (x p).val⟫_ℝ = 0 := by
  let z (q : Vec 2) := (x q).val
  have hconst : (fun q => z q 0 * z q 0 + z q 1 * z q 1 + z q 2 * z q 2) =
      fun _ => (1 : ℝ) :=
    funext fun q => hmRotation_unit_coords (x q)
  have hd (i : Fin 3) :=
    (hmRotation_coord_hasFDerivAt hx i).mul (hmRotation_coord_hasFDerivAt hx i)
  have h := congrArg (fun L : Vec 2 →L[ℝ] ℝ => L (EuclideanSpace.single k 1))
    (((hd 0).add (hd 1)).add (hd 2)).fderiv
  change fderiv ℝ (fun q => z q 0 * z q 0 + z q 1 * z q 1 + z q 2 * z q 2)
    p (EuclideanSpace.single k 1) = _ at h
  have hOne : HasFDerivAt (fun _ : Vec 2 => (1 : ℝ)) (0 : Vec 2 →L[ℝ] ℝ) p :=
    hasFDerivAt_const _ _
  rw [hconst, hOne.fderiv] at h
  simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
    hmRotation_proj_apply, smul_eq_mul] at h
  rw [hmRotation_inner_coords]
  unfold chartPartial
  linear_combination -(1 / 2 : ℝ) * h

theorem hmChartJet_one_rotation (x : Vec 2 → hmSphere) (u : hmSphere → Vec 3)
    (p : Vec 2) (I : Fin 1 → Fin 2)
    (hx : DifferentiableAt ℝ (fun q => (x q).val) p)
    (hu : DifferentiableAt ℝ (fun q => u (x q)) p)
    (htan : ⟪u (x p), (x p).val⟫_ℝ = 0) :
    hmChartJet x (fun θ => hmRotationMode (u θ) θ) 1 p I =
      hmRotationMode (hmChartJet x u 1 p I) (x p) := by
  simp only [hmChartJet, Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
  rw [hmRotationMode_tangentProjection]
  let f (q : Vec 2) := u (x q)
  let g (q : Vec 2) := (x q).val
  let a := hmRotationCross (chartPartial (I 0) f p) (g p)
  let b := hmRotationCross (f p) (chartPartial (I 0) g p)
  change hmTangentProjection (x p)
    (chartPartial (I 0) (fun q => hmRotationCross (f q) (g q)) p) = a
  rw [hmRotation_partial_cross (I 0) hu hx]
  change hmTangentProjection (x p) (a + b) = a
  have ha : ⟪a, g p⟫_ℝ = 0 := by
    rw [hmRotation_inner_coords]
    dsimp [a, hmRotationCross]
    ring
  have hb : hmTangentProjection (x p) b = 0 :=
    hmRotation_project_tangent_pair (x p) (f p) (chartPartial (I 0) g p)
      htan (hmRotation_partial_position_tangent x p (I 0) hx)
  change a + b - ⟪a + b, g p⟫_ℝ • g p = a
  rw [inner_add_left, ha, zero_add, add_sub_assoc]
  change a + hmTangentProjection (x p) b = a
  rw [hb, add_zero]

end Schauder
