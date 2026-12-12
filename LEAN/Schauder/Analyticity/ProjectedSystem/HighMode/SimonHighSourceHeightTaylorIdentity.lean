import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighHeightValueEstimate
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerRepresentation
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighAngularTaylorFlux

/-! # The value and angular terms of the normalized physical high test -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ} {K : Set (Point n)}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option cleanup.letToHave false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 1800

/-- The two independent angular slots of a smooth high-height test, before
the factor `r⁻¹` from dividing the height is applied. -/
def simonCovariantHeightTestJet (A : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin A.count) (x : Vec l) : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
  simonAreaDividedHeightSlot (u.val (A.param i x)).val +
    simonAreaAngularGradientSlot ((sphericalNormalFiber Γ (A.param i x)).starProjection.comp
      (fderiv ℝ (fun y => (u.val (A.param i y)).val) x))

private theorem simonTranslationChartShear_covariantHeightTestJet
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (u : SmoothNormalSection A)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
      (simonCovariantHeightTestJet (k := k) (n := n) A u i x) =
      (0,0,0,(u.val (A.param i x)).val,0,fderiv ℝ (fun y => (u.val (A.param i y)).val) x) := by
  let g (y : Vec l) := (u.val (A.param i y)).val
  let N (y : Vec l) := (sphericalNormalFiber Γ (A.param i y)).starProjection
  have hN := (A.contDiffAt_sphericalNormalProjection hs hx 1).differentiableAt (by simp)
  have hg := ((u.property i 1).contDiffAt ((A.param i).open_source.mem_nhds hx)).differentiableAt (by simp)
  have he : (fderiv ℝ N x).flip (g x) + (N x).comp (fderiv ℝ g x) = fderiv ℝ g x := by
    ext z : 1
    exact (fderiv_fixed_projection hN hg
      (fun y => Submodule.starProjection_eq_self_iff.mpr (u.val (A.param i y)).property) z).symm
  change simonTranslationChartShear A i x
    ((0,0,0,g x,0,0) + (0,0,0,0,0,(N x).comp (fderiv ℝ g x)) : 𝒥) = _
  simp only [Prod.mk_add_mk, zero_add, add_zero]
  change (0,0,0,g x,0,(fderiv ℝ N x).flip (g x) + (N x).comp (fderiv ℝ g x)) = _
  rw [he]

private theorem simonTranslationCovariantTrialJet_smul
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (t : ℝ) (p : Point n) (i : Fin A.count) (x : Vec l) :
    simonTranslationCovariantTrialJet A (t • a) (t • b) (t • H) p i x =
      t • simonTranslationCovariantTrialJet A a b H p i x := by
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  change T.symm (simonPhysicalFieldJet A (t • a) (t • b) (t • H) p i x) =
    t • T.symm (simonPhysicalFieldJet A a b H p i x)
  exact (congrArg T.symm (simonPhysicalFieldJet_smul a b H t p i x)).trans (T.symm.map_smul _ _)

set_option backward.isDefEq.respectTransparency false in
/-- The zero physical height column contracts the two covariant height slots
with the area covector. Positive-radius normalization removes the polar power. -/
theorem simonPhysicalAmplitudeChartCoefficient_height_zero_eq_covariant
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (hp : 0 < p.1)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) (u : SmoothNormalSection A) :
    simonPhysicalAmplitudeChartCoefficient A v hk a b H 0 0 (simonJacobiFixedField A u) 0 i p x /
        p.1 ^ (k - 2) =
      Real.sqrt (linkChartMetric (A.param i) x).det *
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
          (simonTranslationCovariantTrialJet A a b H p i x) (simonCovariantHeightTestJet A u i x) := by
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  let z := simonTranslationCovariantTrialJet A a b H p i x
  let w := simonCovariantHeightTestJet (k := k) (n := n) A u i x
  let Q := fderiv ℝ (simonAreaFirstJetDensity (n := n) A v hk i x) (T z)
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x) z
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  have hz : T z = simonPhysicalFieldJet A a b H p i x := T.apply_symm_apply _
  have hw : simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) (simonJacobiFixedField A u) p i x =
      p.1⁻¹ • T w := by
    rw [simonTranslationChartShear_covariantHeightTestJet hs u i hx]
    let η (y : Vec l) := (u.val (A.param i y)).val
    change (0,0,0,p.1⁻¹ • η x,0,p.1⁻¹ • fderiv ℝ η x) =
      (p.1⁻¹ • (0 : linkDegreeOneSubspace A k), p.1⁻¹ • (0 : Point n →L[ℝ] Vec d),
        p.1⁻¹ • (0 : Point n →L[ℝ] linkDegreeOneSubspace A k), p.1⁻¹ • η x,
        p.1⁻¹ • (0 : Point n →L[ℝ] Vec d), p.1⁻¹ • fderiv ℝ η x)
    have hV : (0 : Point n →L[ℝ] Vec d) = p.1⁻¹ • 0 := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, smul_zero]
    have hB : (0 : Point n →L[ℝ] linkDegreeOneSubspace A k) = p.1⁻¹ • 0 := by
      apply ContinuousLinearMap.ext
      intro y
      simp only [ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, smul_zero]
    have hL : (0 : linkDegreeOneSubspace A k) = p.1⁻¹ • 0 := (smul_zero (p.1⁻¹)).symm
    exact Prod.ext hL (Prod.ext hV (Prod.ext hB (Prod.ext rfl (Prod.ext hV rfl))))
  have hJ : Q (T w) = J w := by
    have h := T.comp_right_fderiv (f := simonAreaFirstJetDensity A v hk i x) (x := z)
    exact (congrArg (fun L : 𝒥 →L[ℝ] ℝ => L w) h).symm
  have hr : p.1 ^ (k - 1) = p.1 * p.1 ^ (k - 2) := by
    rw [← pow_succ']
    congr 1
    omega
  change (p.1 ^ (k - 1) * μ) *
      fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x)
        (simonAmplitudeValueJet A 0 (simonJacobiFixedField A u) p i x) / p.1 ^ (k - 2) = μ * J w
  let wRaw := simonAmplitudeValueJet A (0 : linkDegreeOneSubspace A k) (simonJacobiFixedField A u) p i x
  have hq : fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonPhysicalFieldJet A a b H p i x) wRaw =
      p.1⁻¹ * J w := by
    calc
      _ = Q wRaw := congrArg (fun q : 𝒥 => fderiv ℝ (simonAreaFirstJetDensity A v hk i x) q wRaw) hz.symm
      _ = Q (p.1⁻¹ • T w) := congrArg Q hw
      _ = _ := (Q.map_smul _ _).trans (congrArg (p.1⁻¹ * ·) hJ)
  change (p.1 ^ (k - 1) * μ) * _ / p.1 ^ (k - 2) = _
  calc
    _ = (p.1 ^ (k - 1) * μ) * (p.1⁻¹ * J w) / p.1 ^ (k - 2) :=
      congrArg (fun u' : ℝ => (p.1 ^ (k - 1) * μ) * u' / p.1 ^ (k - 2)) hq
    _ = _ := by
      rw [hr]
      field_simp [hp.ne']

private theorem simonCovariantHeightTaylor_testJet_eq_value_add_angular
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k = l + 1)
    (i : Fin A.count) (x : Vec l) (u : SmoothNormalSection A) (z : 𝒥) :
    let η (y : Vec l) := (u.val (A.param i y)).val
    let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
    Real.sqrt (linkChartMetric (A.param i) x).det * (J z - J 0 - fderiv ℝ J 0 z)
        (simonCovariantHeightTestJet A u i x) =
      simonHighHeightValueRemainder v hk i x z (η x) +
        ∑ a, ∑ b, (fderiv ℝ η x (EuclideanSpace.single a 1)) b *
          simonHighAngularFluxRemainder v hk i x z a b := by
  intro η J
  let Q := J z - J 0 - fderiv ℝ J 0 z
  let μ := Real.sqrt (linkChartMetric (A.param i) x).det
  let N := (sphericalNormalFiber Γ (A.param i x)).starProjection
  change μ * Q (simonAreaDividedHeightSlot (η x) + simonAreaAngularGradientSlot (N.comp (fderiv ℝ η x))) = _
  rw [map_add, mul_add, simonAngularFluxComponent_pairing]
  rfl

private theorem hasDerivAt_simonHeightIntegralCell (D : AnnularChartCover A) (i : Fin D.count)
    (f : ℝ × Vec l → ℝ)
    (hf : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ 1 f (0,x)) :
    HasDerivAt (fun t => ∫ x in simonPrecompactAngularCell D i, f (t,x))
      (∫ x in simonPrecompactAngularCell D i, deriv (fun t => f (t,x)) 0) 0 := by
  let C := simonPrecompactAngularCell D i
  let L := closedBall (D.center i) (D.radius i)
  have hc : IsCompact L := isCompact_closedBall _ _
  have hCL : C ⊆ L := simonPrecompactAngularCell_subset_closedBall D i
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ L, ContDiffAt ℝ 1 f (t,x) :=
    hc.eventually_forall_of_forall_eventually fun x hx => (hf x hx).eventually (by simp)
  obtain ⟨O,⟨hO,hq⟩,hsub⟩ := (nhds_basis_opens 0).mem_iff.mp hn
  have h := hasFDerivAt_integral_of_contDiffOn (𝕜 := ℝ) (μ := volume) (f := fun t x => f (t,x))
    (hq.mem_nhds hO) hc ((measure_mono hCL).trans_lt hc.measure_lt_top).ne hCL
    (fun z hz => (hsub hz.1 z.2 hz.2).contDiffWithinAt)
  let T (x : Vec l) := fderiv ℝ (fun t : ℝ => f (t,x)) 0
  have he : (∫ x in C, T x) 1 = ∫ x in C, T x 1 :=
    ((ContinuousLinearMap.toSpanSingletonLIE ℝ ℝ).symm.toLinearIsometry.integral_comp_comm T).symm
  exact h.hasDerivAt.congr_deriv he

private theorem continuousOn_deriv_simonHeightCell (D : AnnularChartCover A) (i : Fin D.count)
    (f : ℝ × Vec l → ℝ)
    (hf : ∀ x ∈ closedBall (D.center i) (D.radius i), ContDiffAt ℝ 1 f (0,x)) :
    ContinuousOn (fun x => deriv (fun t : ℝ => f (t,x)) 0) (closedBall (D.center i) (D.radius i)) := by
  let j (x : Vec l) : ℝ × Vec l := (0,x)
  let e (L : (ℝ × Vec l) →L[ℝ] ℝ) := L (1,0)
  have hcont : ContinuousOn (fun x => e (fderiv ℝ f (j x))) (closedBall (D.center i) (D.radius i)) := by
    intro x hx
    exact (((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ),(0 : Vec l))).continuous.continuousAt.comp
      (((hf x hx).continuousAt_fderiv (by simp)).comp (continuousAt_const.prodMk continuousAt_id)))).continuousWithinAt
  apply hcont.congr
  intro x hx
  have hl : HasFDerivAt (fun t : ℝ => (t,x)) (ContinuousLinearMap.inl ℝ ℝ (Vec l)) 0 :=
    hasFDerivAt_prodMk_left (0 : ℝ) x
  have h := ((hf x hx).differentiableAt (by simp)).hasFDerivAt.comp (0 : ℝ) hl
  exact (h.hasDerivAt.deriv).trans rfl

private theorem hasDerivAt_heightCovectorRay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] ℝ) (hJ : DifferentiableAt ℝ J 0) (z w : E) (μ : ℝ) :
    HasDerivAt (fun t : ℝ => μ * (J (t • z)) w) (μ * (fderiv ℝ J 0 z) w) (0 : ℝ) := by
  have hz : HasDerivAt (fun t : ℝ => t • z) z (0 : ℝ) := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const z
  have h0 : HasFDerivAt J (fderiv ℝ J 0) ((0 : ℝ) • z) := by
    rw [zero_smul]
    exact hJ.hasFDerivAt
  exact (((ContinuousLinearMap.apply ℝ ℝ w).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (h0.comp_hasDerivAt (0 : ℝ) hz)).const_mul μ)

/-- The Taylor subtraction of the normalized zero physical column is the
integral of the exact divided-height value and angular-flux remainders. -/
theorem highEulerHeightValueAmplitude_taylor_eq_sum_cells
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (hk₂ : 2 ≤ k) (D : AnnularChartCover A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ, Vec d))
    (p : Point n) (hp : 0 < p.1) (u : SmoothNormalSection A)
    (hC : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      ContDiffAt ℝ 1 (fun z : ℝ × Vec l => simonPhysicalAmplitudeChartCoefficient A v hk
        (z.1 • a) (z.1 • b) (z.1 • H) 0 0 (simonJacobiFixedField A u) 0 (D.index i) p z.2) (0,x))
    (h1 : ∀ i, ContinuousOn (fun x => simonPhysicalAmplitudeChartCoefficient A v hk
        a b H 0 0 (simonJacobiFixedField A u) 0 (D.index i) p x) (closedBall (D.center i) (D.radius i)))
    (hJ : ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
      DifferentiableAt ℝ (fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)) 0) :
    let C (t : ℝ) := simonPhysicalAmplitudeCoefficient A D v hk (t • a) (t • b) (t • H)
      0 0 (simonJacobiFixedField A u) 0 p / p.1 ^ (k - 2)
    C 1 - C 0 - deriv C 0 = ∑ i, ∫ x in simonPrecompactAngularCell D i,
      let η (y : Vec l) := (u.val (A.param (D.index i) y)).val
      let z := simonTranslationCovariantTrialJet A a b H p (D.index i) x
      simonHighHeightValueRemainder v hk (D.index i) x z (η x) +
        ∑ a, ∑ b, (fderiv ℝ η x (EuclideanSpace.single a 1)) b *
          simonHighAngularFluxRemainder v hk (D.index i) x z a b := by
  intro C
  let F (i : Fin D.count) (z : ℝ × Vec l) := simonPhysicalAmplitudeChartCoefficient A v hk
    (z.1 • a) (z.1 • b) (z.1 • H) 0 0 (simonJacobiFixedField A u) 0 (D.index i) p z.2 / p.1 ^ (k-2)
  let S := simonPrecompactAngularCell D
  let Q (i : Fin D.count) (x : Vec l) := deriv (fun t => F i (t,x)) 0
  have hF i x (hx : x ∈ closedBall (D.center i) (D.radius i)) : ContDiffAt ℝ 1 (F i) (0,x) :=
    (hC i x hx).div_const _
  have hEq : C = fun t => ∑ i, ∫ x in S i, F i (t,x) := by
    funext t
    simp only [C, F, S, simonPhysicalAmplitudeCoefficient, div_eq_mul_inv, Finset.sum_mul, integral_mul_const]
  have hDer : deriv C 0 = ∑ i, ∫ x in S i, Q i x := by
    rw [hEq]
    exact (HasDerivAt.fun_sum fun i _ => hasDerivAt_simonHeightIntegralCell D i (F i) (hF i)).deriv
  have hI₀ (i : Fin D.count) : IntegrableOn (fun x => F i (0,x)) (S i) := by
    have hc : ContinuousOn (fun x => F i (0,x)) (closedBall (D.center i) (D.radius i)) :=
      fun x hx => ((hF i x hx).continuousAt.comp (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (simonPrecompactAngularCell_subset_closedBall D i)
  have hI₁ (i : Fin D.count) : IntegrableOn (fun x => F i (1,x)) (S i) := by
    have h := (h1 i).div_const (p.1 ^ (k-2))
    exact ((by simpa only [F,one_smul] using h : ContinuousOn (fun x => F i (1,x))
      (closedBall (D.center i) (D.radius i))).integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (simonPrecompactAngularCell_subset_closedBall D i)
  have hIQ (i : Fin D.count) : IntegrableOn (Q i) (S i) := by
    have hc := continuousOn_deriv_simonHeightCell D i (F i) (hF i)
    exact (hc.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (simonPrecompactAngularCell_subset_closedBall D i)
  rw [hDer, congrFun hEq 1, congrFun hEq 0, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hInt : (∫ x in S i, F i (1,x)) - (∫ x in S i, F i (0,x)) - (∫ x in S i, Q i x) =
      ∫ x in S i, F i (1,x) - F i (0,x) - Q i x :=
    (congrArg (· - ∫ x in S i, Q i x) (integral_sub (hI₁ i) (hI₀ i)).symm).trans
      (integral_sub ((hI₁ i).sub (hI₀ i)) (hIQ i)).symm
  refine hInt.trans ?_
  apply setIntegral_congr_fun (measurableSet_simonPrecompactAngularCell D i)
  intro x hx
  have hx' := simonPrecompactAngularCell_subset_closedBall D i hx
  have hsrc := closedBall_subset_simonAngularSource D i hx'
  let z := simonTranslationCovariantTrialJet A a b H p (D.index i) x
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
  let μ := Real.sqrt (linkChartMetric (A.param (D.index i)) x).det
  let w := simonCovariantHeightTestJet (k := k) (n := n) A u (D.index i) x
  have he (t : ℝ) : F i (t,x) = μ * J (t • z) w := by
    exact (simonPhysicalAmplitudeChartCoefficient_height_zero_eq_covariant hs v hk hk₂
      (t • a) (t • b) (t • H) p hp (D.index i) hsrc u).trans
      (congrArg (fun z' : 𝒥 => μ * J z' w) (simonTranslationCovariantTrialJet_smul a b H t p (D.index i) x))
  have hd : Q i x = μ * fderiv ℝ J 0 z w := by
    have h := (hasDerivAt_heightCovectorRay J (hJ i x hx') z w μ).deriv
    exact (congrArg (fun f : ℝ → ℝ => deriv f 0) (funext he)).trans h
  have ht := simonCovariantHeightTaylor_testJet_eq_value_add_angular v hk (D.index i) x u z
  have hOne : F i (1,x) = μ * J z w := (he 1).trans (congrArg (fun z' : 𝒥 => μ * J z' w) (one_smul ℝ z))
  have hZero : F i (0,x) = μ * J 0 w := (he 0).trans (congrArg (fun z' : 𝒥 => μ * J z' w) (zero_smul ℝ z))
  calc
    F i (1,x) - F i (0,x) - Q i x = μ * J z w - μ * J 0 w - μ * fderiv ℝ J 0 z w :=
      congrArg₂ (· - ·) (congrArg₂ (· - ·) hOne hZero) hd
    _ = μ * (J z - J 0 - fderiv ℝ J 0 z) w := by
      change _ = μ * (J z w - J 0 w - fderiv ℝ J 0 z w)
      ring
    _ = _ := ht

end
end Schauder.Analyticity
