import Schauder.Geometry.Link.Jacobi.LinkJacobiChartCoefficients
import Schauder.Analysis.Calculus.EuclideanEndomorphismComplexification
import TauCeti.Analysis.Pseudodifferential.InteriorEstimate
import Schauder.Geometry.Link.Jacobi.LinkJacobiEllipticChart
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth
import TauCeti.Analysis.Pseudodifferential.Symbol.Differential

/-! Local ellipticity for the ambient-coordinate Jacobi operator. -/

namespace Schauder

open TauCeti Set Metric Filter TopologicalSpace
open scoped ContDiff InnerProductSpace BigOperators Topology SchwartzMap LineDeriv BesselPotentialSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private abbrev JacobiChartTerm (l : ℕ) :=
  (Fin 2 → Fin l) ⊕ Option (Fin l)

private def jacobiChartOrder : JacobiChartTerm l → ℕ :=
  Sum.elim (fun _ => 2) (fun j => j.elim 0 fun _ => 1)

private def jacobiChartDirections :
    (j : JacobiChartTerm l) → Fin (jacobiChartOrder j) → Vec l
  | .inl I => fun a => EuclideanSpace.single (I a) 1
  | .inr (.some a) => fun _ => EuclideanSpace.single a 1
  | .inr .none => Fin.elim0

private def jacobiChartCoefficient {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : LinkAtlas l Γ) (i : Fin A.count) (b : Option (Fin l) → Vec l → F →L[ℂ] F) :
    JacobiChartTerm l → Vec l → F →L[ℂ] F
  | .inl I => fun x =>
      (-((linkChartMetric (A.param i) x)⁻¹ (I 0) (I 1) : ℂ)) • ContinuousLinearMap.id ℂ F
  | .inr j => b j

private theorem contDiffOn_jacobiChartCoefficient {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : LinkAtlas l Γ) (i : Fin A.count) (b : Option (Fin l) → Vec l → F →L[ℂ] F)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (A.param i).source) (j : JacobiChartTerm l) :
    ContDiffOn ℝ ∞ (jacobiChartCoefficient A i b j) (A.param i).source := by
  cases j with
  | inl I =>
    have h : ContDiffOn ℝ ∞ (fun y => (linkChartMetric (A.param i) y)⁻¹ (I 0) (I 1))
        (A.param i).source := by
      rw [contDiffOn_infty]
      intro m y hy
      exact (A.contDiffAt_chartMetric_inv hy m (I 0) (I 1)).contDiffWithinAt
    exact (Complex.ofRealCLM.contDiff.comp_contDiffOn h).neg.smul contDiffOn_const
  | inr j => exact hb j

private theorem jacobiChartOrder_le_two (j : JacobiChartTerm l) : jacobiChartOrder j ≤ 2 := by
  cases j with
  | inl I => exact le_rfl
  | inr j => cases j <;> simp [jacobiChartOrder]

private theorem chart_principal_symbol_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (A : LinkAtlas l Γ) (i : Fin A.count) (b : Option (Fin l) → Vec l → F →L[ℂ] F)
    (ρ : Vec l → Vec l) (x ξ : Vec l) :
    differentialSymbol {j ∈ (Finset.univ : Finset (JacobiChartTerm l)) | jacobiChartOrder j = 2}
      jacobiChartDirections (fun j y => jacobiChartCoefficient A i b j (ρ y)) (x, ξ) =
      ((∑ a : Fin l, ∑ b : Fin l,
        ξ a * (linkChartMetric (A.param i) (ρ x))⁻¹ a b * ξ b : ℝ) : ℂ) •
        ContinuousLinearMap.id ℂ F := by
  let embed : (Fin 2 → Fin l) ↪ JacobiChartTerm l := ⟨Sum.inl, Sum.inl_injective⟩
  have hfilter :
      {j ∈ (Finset.univ : Finset (JacobiChartTerm l)) | jacobiChartOrder j = 2} =
        Finset.univ.map embed := by
    ext j
    rw [Finset.mem_filter, Finset.mem_map]
    simp only [Finset.mem_univ, true_and]
    cases j with
    | inl I => simp [jacobiChartOrder, embed]
    | inr j => cases j <;> simp [jacobiChartOrder, embed]
  have hprod (I : Fin 2 → Fin l) :
      (∏ j : Fin (jacobiChartOrder (.inl I)),
        Complex.I * (⟪ξ, jacobiChartDirections (.inl I) j⟫_ℝ : ℂ)) =
          Complex.I * (ξ (I 0) : ℂ) * (Complex.I * (ξ (I 1) : ℂ)) := by
    change (∏ j : Fin 2, Complex.I * (⟪ξ, EuclideanSpace.single (I j) 1⟫_ℝ : ℂ)) = _
    rw [Fin.prod_univ_two]
    simp [EuclideanSpace.inner_single_right]
  rw [hfilter, differentialSymbol_def, Finset.sum_map]
  simp only [embed, Function.Embedding.coeFn_mk, hprod, jacobiChartCoefficient, smul_smul]
  rw [← Finset.sum_smul]
  congr 1
  let G (a b : Fin l) := (linkChartMetric (A.param i) (ρ x))⁻¹ a b
  calc
    _ = ∑ I : Fin 2 → Fin l, ((ξ (I 0) * G (I 0) (I 1) * ξ (I 1) : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun I _ => ?_
      push_cast
      rw [show Complex.I * (ξ (I 0) : ℂ) * (Complex.I * (ξ (I 1) : ℂ)) =
          -(ξ (I 0) : ℂ) * (ξ (I 1) : ℂ) by
            calc
              _ = Complex.I ^ 2 * (ξ (I 0) : ℂ) * (ξ (I 1) : ℂ) := by ring
              _ = _ := by rw [Complex.I_sq]; ring]
      dsimp only [G]
      ring
    _ = _ := by
      rw [← Complex.ofReal_sum]
      congr 1
      calc
        _ = ∑ p : Fin l × Fin l, ξ p.1 * G p.1 p.2 * ξ p.2 :=
          Fintype.sum_equiv (finTwoArrowEquiv (Fin l)) _ _ fun _ => rfl
        _ = _ := Fintype.sum_prod_type _

/-- The ambient Jacobi principal coefficients on a precompact chart ball
admit an elliptic differential extension with any smooth lower-order
coefficients. The extension has the original full symbol on the smaller
closed ball. -/
theorem LinkAtlas.exists_elliptic_jacobi_chart_symbol {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    (A : LinkAtlas l Γ) (i : Fin A.count) {x : Vec l} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hsource : closedBall x R ⊆ (A.param i).source)
    (b : Option (Fin l) → Vec l → F →L[ℂ] F)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (A.param i).source) :
    ∃ (p : ClassicalSymbol l F F 2) (radius : ℝ),
      p.toSymbol.IsEllipticAbove radius ∧
      ∀ y ∈ closedBall x r, ∀ ξ,
        p.toSymbol.coefficient (y, ξ) =
          differentialSymbol Finset.univ jacobiChartDirections (jacobiChartCoefficient A i b) (y, ξ) := by
  obtain ⟨ρ, c, hρ, hc, hρR, hρeq, hconst, hmetric⟩ :=
    A.exists_smooth_elliptic_chart_compression i hr hrR hsource
  have hmap (y : Vec l) : ρ y ∈ (A.param i).source :=
    hsource (hρR (Set.mem_univ y))
  let B (j : JacobiChartTerm l) (y : Vec l) := jacobiChartCoefficient A i b j (ρ y)
  have hB (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (B j) :=
    (contDiffOn_jacobiChartCoefficient A i b hb j).comp_contDiff hρ hmap
  have horder (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : jacobiChartOrder j ≤ 2 :=
    jacobiChartOrder_le_two j
  let p := ClassicalSymbol.ofDifferentialSymbol 2 Finset.univ jacobiChartDirections B hB horder
  have hp : p.IsElliptic := by
    apply (ClassicalSymbol.isElliptic_ofDifferentialSymbol_iff 2 _ _ _ hB horder).2
    intro y ξ hξ
    rw [chart_principal_symbol_eq A i b ρ y ξ]
    have hpos : 0 < ∑ a : Fin l, ∑ b : Fin l,
        ξ a * (linkChartMetric (A.param i) (ρ y))⁻¹ a b * ξ b :=
      (mul_pos hc (pow_pos (norm_pos_iff.mpr hξ) _)).trans_le (hmetric y ξ)
    rw [ContinuousLinearMap.isInvertible_smul_iff (Complex.ofReal_ne_zero.mpr hpos.ne')]
    exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℂ F)
  obtain ⟨radius, hrad⟩ := hp.exists_isEllipticAbove (isCompact_closedBall x R) (by
    intro y hy
    refine ⟨x, mem_closedBall_self (hr.trans hrR).le, fun ξ => ?_⟩
    have hy' : y ∉ ball x R := fun hy' => hy (ball_subset_closedBall hy')
    have hx : x ∈ closedBall x r := mem_closedBall_self hr.le
    simp only [p, ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol]
    simp only [differentialSymbol_def, B, hconst y hy', hρeq hx, id_eq])
  refine ⟨p, radius, hrad, fun y hy ξ => ?_⟩
  simp only [p, ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol]
  simp only [differentialSymbol_def, B, hρeq hy, id_eq]

/-- The higher-order interior estimate on a precompact Jacobi chart.
The outer cutoff is one near the support of the inner cutoff. The
operator term is the cutoff times the actual differential expression. -/
theorem LinkAtlas.exists_jacobi_chart_schwartz_interior_estimate {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (A : LinkAtlas l Γ) (i : Fin A.count) {x : Vec l} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hsource : closedBall x R ⊆ (A.param i).source)
    (b : Option (Fin l) → Vec l → F →L[ℂ] F)
    (hb : ∀ j, ContDiffOn ℝ ∞ (b j) (A.param i).source)
    (φ ψ : 𝓢(Vec l, ℂ)) (hφ : HasCompactSupport φ)
    (hψ : tsupport ψ ⊆ closedBall x r)
    (hnear : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x r)
    (s : ℝ) (hs : 2 ≤ s) :
    ∃ C : ℝ, ∀ u : 𝓢(Vec l, F), ∃ f : 𝓢(Vec l, F),
      (∀ y, f y = ψ y • ∑ j,
        jacobiChartCoefficient A i b j y (∂^{jacobiChartDirections j} u y)) ∧
      ‖BesselPotentialSpace.smulLeftCLM s φ
        (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (2 : ℝ)) 2 f‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 u‖) := by
  obtain ⟨p, radius, hp, hpcoeff⟩ := A.exists_elliptic_jacobi_chart_symbol i hr hrR hsource b hb
  let B (j : JacobiChartTerm l) (y : Vec l) := ψ y • jacobiChartCoefficient A i b j y
  have hB (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : ContDiff ℝ ∞ (B j) := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (A.param i).source
    · exact (ψ.smooth ⊤).contDiffAt.smul ((contDiffOn_jacobiChartCoefficient A i b hb j).contDiffAt ((A.param i).open_source.mem_nhds hy))
    · have hys : y ∉ tsupport ψ := fun h => hy (hsource (closedBall_subset_closedBall hrR.le (hψ h)))
      have hz : (⇑ψ : Vec l → ℂ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
      have hzero : ContDiffAt ℝ ∞ (fun _ : Vec l => (0 : F →L[ℂ] F)) y := contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      change ψ z • jacobiChartCoefficient A i b j z = 0
      rw [show ψ z = 0 from hz, zero_smul]
  have hcompact : ∀ j ∈ Finset.univ, HasCompactSupport (B j) := by
    intro j _
    have hts : tsupport (B j) ⊆ tsupport ψ := by
      apply closure_minimal _ isClosed_closure
      intro y hy
      exact subset_tsupport ψ (fun hyψ => hy (by simp [B, hyψ]))
    exact (isCompact_closedBall x r).of_isClosed_subset isClosed_closure (hts.trans hψ)
  have horder (j : JacobiChartTerm l) (_ : j ∈ Finset.univ) : jacobiChartOrder j ≤ 2 :=
    jacobiChartOrder_le_two j
  let a := ClassicalSymbol.ofDifferentialSymbol 2 Finset.univ jacobiChartDirections B hB horder
  have ha := ClassicalSymbol.hasCompactSpatialSupport_toSymbol_ofDifferentialSymbol
    2 Finset.univ jacobiChartDirections B hB horder hcompact
  have hap : ∀ᶠ y in 𝓝ˢ (tsupport φ), ∀ ξ, a.toSymbol.coefficient (y, ξ) = p.toSymbol.coefficient (y, ξ) := by
    filter_upwards [hnear] with y hy ξ
    rw [hpcoeff y hy.2, ClassicalSymbol.coefficient_toSymbol_ofDifferentialSymbol]
    simp only [differentialSymbol_def, B, hy.1, one_smul]
  have hs' : 0 ≤ s := zero_le_two.trans hs
  obtain ⟨C, hC⟩ := hp.exists_norm_smulLeftCLM_le ha hφ hap hs'
  refine ⟨C, fun u => ?_⟩
  let f := (ha.hasCompactSupport_quantizeSchwartzValue u).toSchwartzMap
    (a.toSymbol.contDiff_quantizeSchwartzValue u)
  refine ⟨f, fun y => ?_, ?_⟩
  · change quantizeSchwartzValue a.toSymbol.coefficient u y = _
    rw [ClassicalSymbol.quantizeSchwartzValue_ofDifferentialSymbol, Finset.smul_sum]
    simp only [B, smul_apply]
  · have h := hC (SchwartzMap.toBesselPotentialSpaceCLM s 2 u)
    rw [ha.quantizeSobolev_toBesselPotentialSpaceCLM,
      BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM] at h
    exact h

private def shiftedJacobiChartLowerCoefficient (A : LinkAtlas l Γ) (i : Fin A.count)
    (shift : ℝ) : Option (Fin l) → Vec l → ComplexVec d →L[ℂ] ComplexVec d
  | some a => fun p => -euclideanEndomorphismComplexification d (linkJacobiChartFirstCoefficient A i a p)
  | none => fun p => (shift : ℂ) • ContinuousLinearMap.id ℂ (ComplexVec d) -
      euclideanEndomorphismComplexification d (linkJacobiChartZeroCoefficient A i p)

private theorem contDiffOn_shiftedJacobiChartLowerCoefficient (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ) (j : Option (Fin l)) :
    ContDiffOn ℝ ∞ (shiftedJacobiChartLowerCoefficient A i shift j) (A.param i).source := by
  cases j with
  | none =>
    exact contDiffOn_const.sub
      (A.contDiffOn_linkJacobiChartZeroCoefficient hsphere i).euclideanEndomorphismComplexification
  | some a =>
    exact ((A.contDiffOn_linkJacobiChartFirstCoefficient hsphere i a).euclideanEndomorphismComplexification).neg

private theorem shiftedJacobiChart_schwartz_sum_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ)
    (u : SmoothNormalSection A) (v : 𝓢(Vec l, ComplexVec d)) (p : (A.param i).source)
    (heq : (⇑v : Vec l → ComplexVec d) =ᶠ[𝓝 (p : Vec l)]
      fun q => euclideanOfReal (u.val (A.param i q)).val) :
    (∑ j : JacobiChartTerm l, jacobiChartCoefficient A i
      (shiftedJacobiChartLowerCoefficient A i shift) j p
      (∂^{jacobiChartDirections j} v p)) =
      euclideanOfReal (shift • (u.val (A.param i p)).val - linkJacobiAt A u i p) := by
  let f (q : Vec l) := (u.val (A.param i q)).val
  let ι := euclideanOfRealCLM d
  change (⇑v : Vec l → ComplexVec d) =ᶠ[𝓝 (p : Vec l)] ι ∘ f at heq
  have hsource := (A.param i).open_source.mem_nhds p.property
  have hf {q : Vec l} (hq : q ∈ (A.param i).source) : ContDiffAt ℝ 2 f q :=
    (u.property i 2).contDiffAt ((A.param i).open_source.mem_nhds hq)
  have hD (a : Fin l) : chartPartial a ⇑v =ᶠ[𝓝 (p : Vec l)] ι ∘ chartPartial a f := by
    filter_upwards [heq.fderiv (𝕜 := ℝ), hsource] with q hq hqs
    simp only [chartPartial, Function.comp_apply]
    rw [hq, ι.fderiv_comp_left ((hf hqs).differentiableAt (by norm_num))]
    rfl
  have hD₂ (a b : Fin l) :
      chartPartial a (chartPartial b ⇑v) p = ι (chartPartial a (chartPartial b f) p) := by
    have hd : DifferentiableAt ℝ (chartPartial b f) (p : Vec l) :=
      (((hf p.property).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
        (by norm_num)
    simp only [chartPartial, (hD b).fderiv_eq, ι.fderiv_comp_left hd, ContinuousLinearMap.comp_apply]
  have hTop (I : Fin 2 → Fin l) :
      jacobiChartCoefficient A i (shiftedJacobiChartLowerCoefficient A i shift) (.inl I) p
        (∂^{jacobiChartDirections (.inl I)} v p) =
      -ι ((linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
        chartPartial (I 0) (chartPartial (I 1) f) p) := by
    change (-((linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) : ℂ)) •
      chartPartial (I 0) (chartPartial (I 1) ⇑v) p = _
    rw [hD₂]
    simp only [neg_smul, map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    rfl
  have hFirst (a : Fin l) :
      jacobiChartCoefficient A i (shiftedJacobiChartLowerCoefficient A i shift) (.inr (.some a)) p
        (∂^{jacobiChartDirections (.inr (.some a))} v p) =
      -ι (linkJacobiChartFirstCoefficient A i a p (chartPartial a f p)) := by
    change (-euclideanEndomorphismComplexification d (linkJacobiChartFirstCoefficient A i a p))
      (chartPartial a ⇑v p) = _
    rw [(hD a).self_of_nhds]
    simp only [neg_apply, Function.comp_apply, ι, euclideanOfRealCLM_apply,
      euclideanEndomorphismComplexification_apply_ofReal]
  have hZero :
      jacobiChartCoefficient A i (shiftedJacobiChartLowerCoefficient A i shift) (.inr .none) p
        (∂^{jacobiChartDirections (l := l) (.inr .none)} v p) =
      ι (shift • f p) - ι (linkJacobiChartZeroCoefficient A i p (f p)) := by
    change ((shift : ℂ) • ContinuousLinearMap.id ℂ (ComplexVec d) -
      euclideanEndomorphismComplexification d (linkJacobiChartZeroCoefficient A i p)) (v p) = _
    rw [heq.self_of_nhds]
    simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, Function.comp_apply,
      map_smul, RCLike.real_smul_eq_coe_smul (K := ℂ), ι, euclideanOfRealCLM_apply,
      euclideanEndomorphismComplexification_apply_ofReal]; rfl
  have hJ := A.linkJacobiAt_eq_chart_differential_operator hsphere u i p
  change linkJacobiAt A u i p =
    (∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p.val)⁻¹ (I 0) (I 1) •
      chartPartial (I 0) (chartPartial (I 1) f) p) +
    (∑ c, linkJacobiChartFirstCoefficient A i c p (chartPartial c f p)) +
    linkJacobiChartZeroCoefficient A i p (f p) at hJ
  rw [Fintype.sum_sum_type, Fintype.sum_option]
  simp only [hTop, hFirst, hZero, Finset.sum_neg_distrib, ← map_sum]
  change _ = ι (shift • f p - linkJacobiAt A u i p)
  rw [hJ, map_sub, map_add, map_add]
  abel

/-- Localized Schwartz form of the higher-order interior estimate for the
shifted geometric Jacobi operator. The input agrees with the ambient section
near the support of the outer cutoff. -/
theorem LinkAtlas.exists_shiftedJacobi_chart_interior_estimate (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ)
    {x : Vec l} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsource : closedBall x R ⊆ (A.param i).source)
    (φ ψ : 𝓢(Vec l, ℂ)) (hφ : HasCompactSupport φ)
    (hψ : tsupport ψ ⊆ closedBall x r)
    (hnear : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x r)
    (s : ℝ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (v : 𝓢(Vec l, ComplexVec d)),
      (∀ y ∈ tsupport ψ, (⇑v : Vec l → ComplexVec d) =ᶠ[𝓝 y]
        fun q => euclideanOfReal (u.val (A.param i q)).val) →
      ∃ w : 𝓢(Vec l, ComplexVec d),
        (∀ y (hy : y ∈ (A.param i).source), w y = ψ y •
          euclideanOfReal (shift • (u.val (A.param i y)).val - linkJacobiAt A u i ⟨y, hy⟩)) ∧
        (∀ y ∉ tsupport ψ, w y = 0) ∧
        ‖BesselPotentialSpace.smulLeftCLM s φ
          (SchwartzMap.toBesselPotentialSpaceCLM s 2 v)‖ ≤
          C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (2 : ℝ)) 2 w‖ +
            ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖) := by
  let b := shiftedJacobiChartLowerCoefficient A i shift
  obtain ⟨C, hC⟩ := A.exists_jacobi_chart_schwartz_interior_estimate i hr hrR hsource
    b (contDiffOn_shiftedJacobiChartLowerCoefficient A hsphere i shift) φ ψ hφ hψ hnear s hs
  refine ⟨max 0 C, le_max_left _ _, fun u v heq => ?_⟩
  obtain ⟨w, hw, hbound⟩ := hC v
  have hzero (y : Vec l) (hy : y ∉ tsupport ψ) : w y = 0 := by
    rw [hw y, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  refine ⟨w, ?_, hzero, hbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩
  intro y hy
  by_cases hmem : y ∈ tsupport ψ
  · rw [hw y, shiftedJacobiChart_schwartz_sum_eq A hsphere i shift u v ⟨y, hy⟩ (heq y hmem)]
  · rw [hzero y hmem, image_eq_zero_of_notMem_tsupport hmem, zero_smul]

/-- A compactly supported smooth cutoff within a link chart turns the
complexified ambient section into a Schwartz function. -/
theorem LinkAtlas.exists_schwartz_normalSection_chart_cutoff (A : LinkAtlas l Γ)
    (i : Fin A.count) (u : SmoothNormalSection A) (χ : 𝓢(Vec l, ℂ))
    (hχ : HasCompactSupport χ) (hχsource : tsupport χ ⊆ (A.param i).source) :
    ∃ v : 𝓢(Vec l, ComplexVec d), ∀ y,
      v y = χ y • euclideanOfReal (u.val (A.param i y)).val := by
  let f (y : Vec l) := euclideanOfReal (u.val (A.param i y)).val
  let g (y : Vec l) := χ y • f y
  have hf : ContDiffOn ℝ ∞ f (A.param i).source := by
    have h : ContDiffOn ℝ ∞ (fun y : Vec l => (u.val (A.param i y)).val) (A.param i).source :=
      contDiffOn_infty.mpr (u.property i)
    exact (euclideanOfRealCLM d).contDiff.comp_contDiffOn h
  have hg : ContDiff ℝ ∞ g := by
    apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y ∈ (A.param i).source
    · exact (χ.smooth ⊤).contDiffAt.smul (hf.contDiffAt ((A.param i).open_source.mem_nhds hy))
    · have hys : y ∉ tsupport χ := fun h => hy (hχsource h)
      have hz : (⇑χ : Vec l → ℂ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.mp hys
      have hzero : ContDiffAt ℝ ∞ (fun _ : Vec l => (0 : ComplexVec d)) y := contDiffAt_const
      apply hzero.congr_of_eventuallyEq
      filter_upwards [hz] with z hz
      change χ z • f z = 0
      rw [show χ z = 0 from hz, zero_smul]
  have hcompact : HasCompactSupport g :=
    hχ.of_isClosed_subset isClosed_closure (tsupport_smul_subset_left _ _)
  exact ⟨hcompact.toSchwartzMap hg, fun _ => rfl⟩

/-- The input and the right-hand side are localized with nested cutoffs
before applying the chart estimate. In particular the outer cutoff
multiplies the shifted Jacobi image of the original section. -/
theorem LinkAtlas.exists_shiftedJacobi_chart_cutoff_estimate (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count) (shift : ℝ)
    {x : Vec l} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hsource : closedBall x R ⊆ (A.param i).source)
    (φ ψ χ : 𝓢(Vec l, ℂ)) (hφ : HasCompactSupport φ)
    (hψ : tsupport ψ ⊆ closedBall x r)
    (hnear : ∀ᶠ y in 𝓝ˢ (tsupport φ), ψ y = 1 ∧ y ∈ closedBall x r)
    (hχ : HasCompactSupport χ) (hχsource : tsupport χ ⊆ (A.param i).source)
    (hχone : ∀ᶠ y in 𝓝ˢ (tsupport ψ), χ y = 1)
    (s : ℝ) (hs : 2 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A), ∃ v w z : 𝓢(Vec l, ComplexVec d),
      (∀ y, v y = χ y • euclideanOfReal (u.val (A.param i y)).val) ∧
      (∀ y, z y = φ y • euclideanOfReal (u.val (A.param i y)).val) ∧
      (∀ y (hy : y ∈ (A.param i).source), w y = ψ y •
        euclideanOfReal (shift • (u.val (A.param i y)).val - linkJacobiAt A u i ⟨y, hy⟩)) ∧
      (∀ y ∉ tsupport ψ, w y = 0) ∧
      ‖SchwartzMap.toBesselPotentialSpaceCLM s 2 z‖ ≤
        C * (‖SchwartzMap.toBesselPotentialSpaceCLM (s - (2 : ℝ)) 2 w‖ +
          ‖SchwartzMap.toBesselPotentialSpaceCLM 0 2 v‖) := by
  obtain ⟨C, hC0, hC⟩ :=
    A.exists_shiftedJacobi_chart_interior_estimate hsphere i shift hr hrR hsource
      φ ψ hφ hψ hnear s hs
  refine ⟨C, hC0, fun u => ?_⟩
  obtain ⟨v, hv⟩ := A.exists_schwartz_normalSection_chart_cutoff i u χ hχ hχsource
  have hEq (y : Vec l) (hy : y ∈ tsupport ψ) :
      (⇑v : Vec l → ComplexVec d) =ᶠ[𝓝 y] fun q =>
        euclideanOfReal (u.val (A.param i q)).val := by
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hy)] with q hq
    rw [hv q, hq, one_smul]
  obtain ⟨w, hw, hw0, hbound⟩ := hC u v hEq
  let z := SchwartzMap.smulLeftCLM (ComplexVec d) (φ : Vec l → ℂ) v
  have hz : BesselPotentialSpace.smulLeftCLM s φ (SchwartzMap.toBesselPotentialSpaceCLM s 2 v) =
      SchwartzMap.toBesselPotentialSpaceCLM s 2 z :=
    BesselPotentialSpace.ext (by simp [z, TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq])
  rw [hz] at hbound
  refine ⟨v, w, z, hv, fun y => ?_, hw, hw0, hbound⟩
  rw [show z y = φ y • v y from SchwartzMap.smulLeftCLM_apply_apply
    φ.hasTemperateGrowth v y, hv y]
  by_cases hy : y ∈ tsupport φ
  · have hψy := (hnear.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
    have hψsupp : y ∈ tsupport ψ := subset_tsupport ψ (by
      change ψ y ≠ 0
      rw [hψy.1]
      exact one_ne_zero)
    rw [(hχone.filter_mono (nhds_le_nhdsSet hψsupp)).self_of_nhds, one_smul]
  · rw [image_eq_zero_of_notMem_tsupport hy, zero_smul, zero_smul]

end

end Schauder
