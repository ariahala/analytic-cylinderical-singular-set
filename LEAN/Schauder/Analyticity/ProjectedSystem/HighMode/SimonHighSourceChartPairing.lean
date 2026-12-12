import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceSobolevAssembly
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients

/-! # Evaluating the combined chart remainder on a smooth high test -/

namespace Schauder.Analyticity

open scoped ContDiff InnerProductSpace

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

private theorem inner_chartCovector_coordinates (C : Vec d →L[ℝ] ℝ) (w : Vec d) :
    ⟪WithLp.toLp 2 (fun c : Fin d => C (EuclideanSpace.single c 1)), w⟫_ℝ = C w := by
  have h := congrArg C ((EuclideanSpace.basisFun (Fin d) ℝ).sum_repr w)
  simpa only [map_sum, map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply,
    PiLp.inner_apply, Real.inner_apply, smul_eq_mul, mul_comm] using h

/-- The model-subtracted base coefficient is a covector in the test value. -/
def simonHighBaseCurrentRemainderCovector (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (j : Fin (n+1)) (i : Fin A.count) (x : Vec l)
    (z : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l) : Vec d →L[ℝ] ℝ :=
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  let slot : Vec d →L[ℝ] SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l :=
    simonAreaBaseHeightGradientSlot.toContinuousLinearMap.comp
      (ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j))
  Real.sqrt (linkChartMetric (A.param i) x).det •
    (J z - J 0 - fderiv ℝ J 0 z).comp slot

open private contDiffAt_simonPhysicalFieldJet_of_smooth from
  Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighEulerTrialCoefficients

private theorem differentiableAt_postcomposeFixedReal
    {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : X → F →L[ℝ] ℝ} {p : X} (hf : DifferentiableAt ℝ f p) (L : E →L[ℝ] F) :
    DifferentiableAt ℝ (fun q => (f q).comp L) p := by
  let P : (F →L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) := (ContinuousLinearMap.compL ℝ E F ℝ).flip L
  change DifferentiableAt ℝ (P ∘ f) p
  exact P.differentiableAt.comp p hf

private theorem differentiableAt_covectorTaylor_compositionReal
    {X E : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (J : E → E →L[ℝ] ℝ) {z : X → E} {p : X}
    (hJ : DifferentiableAt ℝ (fun q => J (z q)) p) (hz : DifferentiableAt ℝ z p) :
    DifferentiableAt ℝ (fun q => J (z q) - J 0 - (fderiv ℝ J 0) (z q)) p := by
  have h₀ : DifferentiableAt ℝ (fun _ : X => J 0) p := differentiableAt_const (J 0)
  have h₁ : DifferentiableAt ℝ ((fderiv ℝ J 0) ∘ z) p := (fderiv ℝ J 0).differentiableAt.comp p hz
  exact (hJ.sub h₀).sub h₁

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 150000 in
set_option backward.isDefEq.respectTransparency false in
theorem HasSimonGaugeModelGeometry.differentiableAt_highBaseCurrentRemainderCovector
    {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
    {v : linkDegreeOneSubspace A k → NormalSection Γ}
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (hU : IsOpen U) (hk : k = l + 1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ, Vec d)) (p : Point n) (j : Fin (n + 1)) (i : Fin A.count) {x : Vec l}
    (hp : 0 < p.1) (hx : x ∈ (A.param i).source) (hbU : b p ∈ U)
    (ha : ContDiffAt ℝ ∞ a p) (hb : ContDiffAt ℝ ∞ b p)
    (hH : ContDiffAt ℝ ∞ (fun z : Point n × Vec l => H z.1 (A.param i z.2)) (p,x))
    (hpos : 0 < simonAreaFirstJetDensity A v hk i x (simonPhysicalFieldJet A a b H p i x)) :
    DifferentiableAt ℝ (fun q => simonHighBaseCurrentRemainderCovector v hk j i x
      (simonTranslationCovariantTrialJet A a b H q i x)) p := by
  let S : 𝒥 ≃L[ℝ] 𝒥 := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  let raw := simonAreaFirstJetDensity (n := n) A v hk i x
  let cov := simonCovariantAreaFirstJetDensity (n := n) A v hk i x
  let z (q : Point n) := simonTranslationCovariantTrialJet A a b H q i x
  let G (q : Point n) := simonPhysicalFieldJet A a b H q i x
  have hraw := hg.contDiffAt_simonPhysicalCovector_of_smooth hU hk a b H p i hp hx hbU ha hb hH hpos
  have hG : ContDiffAt ℝ ∞ G p :=
    (contDiffAt_simonPhysicalFieldJet_of_smooth a b H p i x hp ha hb hH).comp p
    (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
  have hz : ContDiffAt ℝ ∞ z p :=
    S.symm.toContinuousLinearMap.contDiff.contDiffAt.comp p hG
  let F (q : Point n) : 𝒥 →L[ℝ] ℝ := fderiv ℝ raw (G q)
  have hF : ContDiffAt ℝ ∞ F p := by
    change ContDiffAt ℝ ∞ ((fun y : Point n × Vec l =>
      fderiv ℝ (simonAreaFirstJetDensity A v hk i y.2)
        (simonPhysicalFieldJet A a b H y.1 i y.2)) ∘ (fun q => (q,x))) p
    exact hraw.comp p (contDiffAt_id.prodMk (contDiffAt_const (c := x)))
  have hc : DifferentiableAt ℝ (fun q => fderiv ℝ cov (z q)) p := by
    let S₀ : 𝒥 →L[ℝ] 𝒥 := S.toContinuousLinearMap
    have hcomp : (fun q => fderiv ℝ cov (z q)) = (fun q => (F q).comp S₀) := by
      funext q
      change fderiv ℝ (raw ∘ S) (S.symm (G q)) = _
      rw [S.comp_right_fderiv, S.apply_symm_apply]
    have hDiff : DifferentiableAt ℝ (fun q => (F q).comp S₀) p :=
      differentiableAt_postcomposeFixedReal (hF.differentiableAt (by simp)) S₀
    exact (congrArg (fun f : Point n → 𝒥 →L[ℝ] ℝ => DifferentiableAt ℝ f p) hcomp).mpr hDiff
  let J : 𝒥 → 𝒥 →L[ℝ] ℝ := fderiv ℝ cov
  have hrem : DifferentiableAt ℝ (fun q => J (z q) - J 0 - fderiv ℝ J 0 (z q)) p :=
    differentiableAt_covectorTaylor_compositionReal J hc (hz.differentiableAt (by simp))
  let slot : Vec d →L[ℝ] 𝒥 := simonAreaBaseHeightGradientSlot.toContinuousLinearMap.comp
    (ContinuousLinearMap.smulRightL ℝ (Point n) (Vec d) (simonBaseCoordinate n j))
  have hRestrict : DifferentiableAt ℝ (fun q => (J (z q) - J 0 - fderiv ℝ J 0 (z q)).comp slot) p :=
    differentiableAt_postcomposeFixedReal hrem slot
  exact hRestrict.const_smul (Real.sqrt (linkChartMetric (A.param i) x).det)

set_option maxHeartbeats 1300000 in
set_option synthInstance.maxHeartbeats 150000 in
/-- The coordinate assembly pairs with a test by the sum of the two
divergences minus the height-value remainder. The base derivative is taken
on the covector before evaluating the fixed angular test value. -/
theorem inner_simonHighCombinedChartRemainder (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l + 1) (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l)
    (w : Vec d)
    (hC : ∀ j, DifferentiableAt ℝ (fun q =>
      simonHighBaseCurrentRemainderCovector v hk j i x (simonTranslationCovariantTrialJet A a b H q i x)) p) :
    ⟪simonHighCombinedChartRemainder v hk a b H p i x, w⟫_ℝ =
      simonHighBaseDivergenceRemainder v hk a b H p i x w +
        ⟪WithLp.toLp 2 (fun c : Fin d => simonHighAngularDivergenceRemainder v hk a b H p i c x), w⟫_ℝ -
      simonHighHeightValueRemainder v hk i x (simonTranslationCovariantTrialJet A a b H p i x) w := by
  let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk i x)
  let z (q : Point n) := simonTranslationCovariantTrialJet A a b H q i x
  let C (j : Fin (n+1)) (q : Point n) := simonHighBaseCurrentRemainderCovector v hk j i x (z q)
  let B : Vec d →L[ℝ] ℝ := ((k - 1 : ℕ) : ℝ) • C 0 p +
    p.1 • ∑ j, dirDeriv (coordDir n j) (C j) p
  let V : Vec d →L[ℝ] ℝ := Real.sqrt (linkChartMetric (A.param i) x).det •
    (J (z p) - J 0 - fderiv ℝ J 0 (z p)).comp simonAreaDividedHeightSlot.toContinuousLinearMap
  have hV (w : Vec d) :
      simonHighHeightValueRemainder v hk i x (z p) w = V w := rfl
  have hB (w : Vec d) : simonHighBaseDivergenceRemainder v hk a b H p i x w = B w := by
    let ev : (Vec d →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ w
    have he (j : Fin (n+1)) : dirDeriv (coordDir n j) (ev ∘ C j) p =
        ev (dirDeriv (coordDir n j) (C j) p) := by
      rw [dirDeriv, dirDeriv, ev.fderiv_comp_left (hC j), ContinuousLinearMap.comp_apply]
    change ((k - 1 : ℕ) : ℝ) * (C 0 p) w + p.1 * ∑ j, dirDeriv (coordDir n j) (ev ∘ C j) p = _
    simp only [B, he, add_apply, smul_apply, sum_apply, smul_eq_mul]
    rfl
  let F : Vec d := WithLp.toLp 2 (fun c : Fin d => simonHighAngularDivergenceRemainder v hk a b H p i c x)
  have hEq : simonHighCombinedChartRemainder v hk a b H p i x =
      WithLp.toLp 2 (fun c : Fin d => B (EuclideanSpace.single c 1)) + F -
        WithLp.toLp 2 (fun c : Fin d => V (EuclideanSpace.single c 1)) := by
    ext c
    change simonHighBaseDivergenceRemainder v hk a b H p i x _ +
      simonHighAngularDivergenceRemainder v hk a b H p i c x -
      simonHighHeightValueRemainder v hk i x (z p) _ = _
    rw [hB, hV]
    rfl
  rw [hEq, inner_sub_left, inner_add_left, inner_chartCovector_coordinates,
    inner_chartCovector_coordinates, hB, hV]

end
end Schauder.Analyticity
