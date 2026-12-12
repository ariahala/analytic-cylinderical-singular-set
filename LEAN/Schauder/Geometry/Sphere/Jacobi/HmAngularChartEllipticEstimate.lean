import Schauder.Geometry.Sphere.Jacobi.HmAngularChartCoefficients

/-! The tangent angular operator satisfies the same localized interior
estimate as the normal Jacobi operator. -/

namespace Schauder

open Filter Metric Set TauCeti TopologicalSpace
open scoped ContDiff InnerProductSpace SchwartzMap Topology LineDeriv BesselPotentialSpace

open private JacobiChartTerm jacobiChartDirections jacobiChartCoefficient
  from Schauder.Geometry.Link.Jacobi.LinkJacobiChartSymbol

noncomputable section

private theorem hmShiftedAngular_schwartz_sum_eq (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (shift : ℝ) (u : hmSphere → Vec 3)
    (htan : ∀ θ, ⟪u θ, θ.val⟫_ℝ = 0)
    (hsmooth : ∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
      (fun p => u ((A.param i) p)) (A.param i).source)
    (v : 𝓢(Vec 2, ComplexVec 3)) (p : (A.param i).source)
    (heq : (⇑v : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p.val] fun q => euclideanOfReal (u (A.param i q))) :
    let b (j : Option (Fin 2)) (y : Vec 2) := euclideanEndomorphismComplexification 3
      (hmShiftedAngularChartLowerCoefficient A i shift j y)
    (∑ j : JacobiChartTerm 2, jacobiChartCoefficient A i b j p (∂^{jacobiChartDirections j} v p)) =
      euclideanOfReal (shift • u (A.param i p.val) - (∑ I : Fin 2 → Fin 2,
        (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) • hmChartJet (A.param i) u 2 p.val I)) := by
  intro b
  let f (q : Vec 2) := u (A.param i q)
  let L := euclideanOfRealCLM 3
  change (⇑v : Vec 2 → ComplexVec 3) =ᶠ[𝓝 p.val] L ∘ f at heq
  have hsource := (A.param i).open_source.mem_nhds p.property
  have hf {q : Vec 2} (hq : q ∈ (A.param i).source) : ContDiffAt ℝ 2 f q :=
    (hsmooth i 2).contDiffAt ((A.param i).open_source.mem_nhds hq)
  have hD (a : Fin 2) : chartPartial a ⇑v =ᶠ[𝓝 p.val] L ∘ chartPartial a f := by
    filter_upwards [heq.fderiv (𝕜 := ℝ), hsource] with q hq hqs
    simp only [chartPartial, Function.comp_apply]
    rw [hq, L.fderiv_comp_left ((hf hqs).differentiableAt (by norm_num))]
    rfl
  have hD₂ (a b : Fin 2) : chartPartial a (chartPartial b ⇑v) p = L (chartPartial a (chartPartial b f) p) := by
    have hd : DifferentiableAt ℝ (chartPartial b f) p.val :=
      (((hf p.property).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    simp only [chartPartial, (hD b).fderiv_eq, L.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  have hTop (I : Fin 2 → Fin 2) : jacobiChartCoefficient A i b (.inl I) p
        (∂^{jacobiChartDirections (.inl I)} v p) =
      L (-(linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
        chartPartial (I 0) (chartPartial (I 1) f) p) := by
    change (-( (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) : ℂ)) •
      chartPartial (I 0) (chartPartial (I 1) ⇑v) p = _
    rw [hD₂]
    simp only [neg_smul, map_neg, map_smul] <;> rfl
  have hFirst (a : Fin 2) : jacobiChartCoefficient A i b (.inr (.some a)) p
        (∂^{jacobiChartDirections (.inr (.some a))} v p) =
      L (hmShiftedAngularChartLowerCoefficient A i shift (.some a) p (chartPartial a f p)) := by
    change euclideanEndomorphismComplexification 3
      (hmShiftedAngularChartLowerCoefficient A i shift (.some a) p) (chartPartial a ⇑v p) = _
    rw [(hD a).self_of_nhds]
    simp only [Function.comp_apply, L, euclideanOfRealCLM_apply,
      euclideanEndomorphismComplexification_apply_ofReal]
  have hZero : jacobiChartCoefficient A i b (.inr .none) p
        (∂^{jacobiChartDirections (l := 2) (.inr .none)} v p) =
      L (hmShiftedAngularChartLowerCoefficient A i shift .none p (f p)) := by
    change euclideanEndomorphismComplexification 3
      (hmShiftedAngularChartLowerCoefficient A i shift .none p) (v p) = _
    rw [heq.self_of_nhds]
    simp only [Function.comp_apply, L, euclideanOfRealCLM_apply,
      euclideanEndomorphismComplexification_apply_ofReal]
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [hTop, hFirst, hZero, ← map_sum]
  rw [add_comm (L (hmShiftedAngularChartLowerCoefficient A i shift .none p (f p))),
    ← add_assoc, ← map_add, ← map_add]
  exact congrArg L (A.hmShiftedAngular_eq_chart_differential_operator u htan hsmooth i p.property shift).symm

/-- Local shifted tangent elliptic estimate with nested supports in a
regular sphere chart. -/
theorem LinkAtlas.exists_hmShiftedAngular_chart_interior_estimate (A : LinkAtlas 2 hmSphere)
    (i : Fin A.count) (shift : ℝ) {x : Vec 2} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsource : closedBall x R ⊆ (A.param i).source)
    (φ ψ : 𝓢(Vec 2, ℂ)) (hφ : HasCompactSupport φ) (hψ : tsupport ψ ⊆ closedBall x r)
    (hnear : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x r)
    (s : ℝ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : hmSphere → Vec 3), (∀ θ, ⟪u θ, θ.val⟫_ℝ = 0) →
      (∀ (i : Fin A.count) (m : ℕ), ContDiffOn ℝ m
        (fun p => u ((A.param i) p)) (A.param i).source) →
      ∀ v : 𝓢(Vec 2, ComplexVec 3),
        (∀ y ∈ tsupport ψ, (⇑v : Vec 2 → ComplexVec 3) =ᶠ[𝓝 y]
          fun q => euclideanOfReal (u (A.param i q))) →
        ∃ w : 𝓢(Vec 2, ComplexVec 3),
          (∀ y ∈ (A.param i).source, w y = ψ y • euclideanOfReal
            (shift • u (A.param i y) - (∑ I : Fin 2 → Fin 2,
              (linkChartMetric (A.param i) y)⁻¹ (I 0) (I 1) • hmChartJet (A.param i) u 2 y I))) ∧
          (∀ y ∉ tsupport ψ, w y = 0) ∧
          ‖BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)‖ ≤
            C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (2 : ℝ)) 2 w‖ +
              ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖) := by
  let b (j : Option (Fin 2)) (y : Vec 2) := euclideanEndomorphismComplexification 3
    (hmShiftedAngularChartLowerCoefficient A i shift j y)
  have hb (j : Option (Fin 2)) : ContDiffOn ℝ ∞ (b j) (A.param i).source :=
    (A.contDiffOn_hmShiftedAngularChartLowerCoefficient i shift j).euclideanEndomorphismComplexification
  obtain ⟨C, hC⟩ := A.exists_jacobi_chart_schwartz_interior_estimate i hr hrR hsource
    b hb φ ψ hφ hψ hnear s hs
  refine ⟨max 0 C, le_max_left _ _, fun u htan hsmooth v heq => ?_⟩
  obtain ⟨w, hw, hbound⟩ := hC v
  have hzero (y : Vec 2) (hy : y ∉ tsupport ψ) : w y = 0 := by
    rw [hw y, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  refine ⟨w, ?_, hzero, hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  intro y hy
  by_cases hmem : y ∈ tsupport ψ
  · rw [hw y, hmShiftedAngular_schwartz_sum_eq A i shift u htan hsmooth v ⟨y, hy⟩ (heq y hmem)]
  · rw [hzero y hmem, image_eq_zero_of_notMem_tsupport hmem, zero_smul]

end

end Schauder
