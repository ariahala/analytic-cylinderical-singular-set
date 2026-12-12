import Schauder.Analysis.Holder.CylinderHolderContraction
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.ChartSobolevCovectorRemainder
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.CompactAreaCovectorHolderTaylor
import Schauder.Analyticity.SpineLocalization.RescalingAndCover.TangentialLocalizationBlockNorms

/-! # Hölder estimates for the projected nonlinear source remainder -/

namespace Schauder.Analyticity

open BesselPotentialSpace Metric Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

section Taylor

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Subtracting the model value and the derivative of a `C²` map gives a
quadratic two-point estimate on Hölder fields in a uniform jet ball. -/
theorem exists_taylorRemainder_cylHolder_le_of_contDiffAt {Q : E → F}
    (hQ : ContDiffAt ℝ 2 Q 0) :
    let rem := fun u => Q u - Q 0 - fderiv ℝ Q 0 u
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B D : ℝ) (u v : Point n → E),
      0 ≤ B → B < ρ → 0 ≤ D →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
      cylHolder α R (fun x => u x - v x) ≤ ENNReal.ofReal D →
      cylHolder α R (fun x => rem (u x) - rem (v x)) ≤ ENNReal.ofReal (3*C*B*D) := by
  intro rem
  let e (z : ℝ × E) := Q z.2
  have he (p : ℝ) : ContDiffAt ℝ 2 e (p,0) :=
    hQ.comp (p,0) (ContinuousLinearMap.snd ℝ ℝ E).contDiff.contDiffAt
  obtain ⟨C,hC,ρ,hρ,der,hder⟩ :=
    exists_uniform_taylorRemainder_hasFDerivAt_bound (isCompact_singleton (x := (0 : ℝ))) e
      (fun p _ => he p)
  obtain ⟨hDer,hBound,hLip⟩ := hder 0 (mem_singleton 0)
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro n α R B D u v hB hBρ hD hu hv huv
  let S := closedBall (0 : E) B
  have hS : S ⊆ ball 0 ρ := closedBall_subset_ball hBρ
  have hField (f : Point n → E) (hf : cylHolder α R f ≤ ENNReal.ofReal B)
      (x : Point n) (hx : x ∈ cylinder n R) : f x ∈ S := by
    have hsup : cylSup R f ≤ ENNReal.ofReal B := (le_self_add : cylSup R f ≤ cylHolder α R f).trans hf
    apply mem_closedBall_zero_iff.mpr
    calc
      ‖f x‖ ≤ (cylSup R f).toReal := norm_le_toReal_cylSup (hsup.trans_lt ENNReal.ofReal_lt_top) hx
      _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      _ = B := ENNReal.toReal_ofReal hB
  have h := cylHolder_comp_sub_comp_le_of_lipschitz_fderiv (convex_closedBall (0 : E) B)
    (Q := rem) (DQ := der 0) (mul_nonneg hC hB) hC hB hD (hField u hu) (hField v hv)
    (fun x hx => hDer x (hS hx))
    (fun x hx => (hBound x (hS hx)).trans
      (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp hx) hC))
    (fun x hx y hy => hLip x (hS hx) y (hS hy)) hu hv huv
  rw [show (2*(C*B) + C*B)*D = 3*C*B*D by ring] at h
  exact h

/-- The derivative of the first-order remainder evaluated on a weighted
jet direction. The second slot is linear and its coefficient vanishes at
the model jet. -/
noncomputable def simonDifferentiatedJetRemainder (J : E → F) (z : E × E) : F :=
  (fderiv ℝ J z.1 - fderiv ℝ J 0) z.2

@[simp] theorem simonDifferentiatedJetRemainder_zero (J : E → F) :
    simonDifferentiatedJetRemainder J 0 = 0 := by
  simp [simonDifferentiatedJetRemainder]

/-- In the weighted jet direction, the derivative of the composed Taylor
remainder is the contraction used for a differentiated area covector. -/
theorem smul_fderiv_comp_simonTaylorRemainder (J : E → F) {n : ℕ} (u : Point n → E)
    {p : Point n} (hu : DifferentiableAt ℝ u p) (hJ : DifferentiableAt ℝ J (u p))
    (a : ℝ) (v : Point n) :
    a • fderiv ℝ (fun x => J (u x) - J 0 - fderiv ℝ J 0 (u x)) p v =
      simonDifferentiatedJetRemainder J (u p, a • fderiv ℝ u p v) := by
  have hDer := (((hJ.hasFDerivAt.sub_const (J 0)).sub (fderiv ℝ J 0).hasFDerivAt).comp p hu.hasFDerivAt)
  change a • fderiv ℝ (((fun x => J x - J 0) - ⇑(fderiv ℝ J 0)) ∘ u) p v = _
  rw [hDer.fderiv]
  simp only [simonDifferentiatedJetRemainder, ContinuousLinearMap.comp_apply, map_smul]

/-- The differentiated remainder obeys the same quadratic cylinder Hölder
bound, using the joint norm of the jet and its weighted direction. This
controls the weighted base derivatives of the covector remainder. -/
theorem exists_differentiatedJetRemainder_cylHolder_le {J : E → F}
    (hJ : ContDiffAt ℝ 3 J 0) :
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B D : ℝ) (u v : Point n → E × E),
      0 ≤ B → B < ρ → 0 ≤ D →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
      cylHolder α R (fun x => u x - v x) ≤ ENNReal.ofReal D →
      cylHolder α R (fun x => simonDifferentiatedJetRemainder J (u x) -
        simonDifferentiatedJetRemainder J (v x)) ≤ ENNReal.ofReal (3*C*B*D) := by
  let fst := ContinuousLinearMap.fst ℝ E E
  let snd := ContinuousLinearMap.snd ℝ E E
  let coeff (z : E × E) := fderiv ℝ J z.1 - fderiv ℝ J 0
  have hDiff : ContDiffAt ℝ 2 (fderiv ℝ J) 0 := hJ.fderiv_right_succ (n := 2)
  have hCoeff : ContDiffAt ℝ 2 coeff 0 := by
    have h := hDiff.comp (0 : E × E) fst.contDiff.contDiffAt
    exact h.sub contDiffAt_const
  have hRem : ContDiffAt ℝ 2 (simonDifferentiatedJetRemainder J) 0 :=
    hCoeff.clm_apply snd.contDiff.contDiffAt
  have hDer₀ : fderiv ℝ (simonDifferentiatedJetRemainder J) 0 = 0 := by
    have h := (hCoeff.differentiableAt (by simp)).hasFDerivAt.clm_apply
      (snd.hasFDerivAt (x := (0 : E × E)))
    change HasFDerivAt (simonDifferentiatedJetRemainder J)
      ((coeff 0).comp snd + (fderiv ℝ coeff 0).flip (snd 0)) 0 at h
    have hCoeff₀ : coeff 0 = 0 := by simp [coeff]
    rw [h.fderiv]
    simp [hCoeff₀]
  simpa only [simonDifferentiatedJetRemainder_zero, hDer₀, sub_zero, zero_apply] using
    exists_taylorRemainder_cylHolder_le_of_contDiffAt hRem

variable {V : Type*} [MeasurableSpace V] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [BorelSpace V] {s : ℝ}

/-- The angular Sobolev covector remainder has a quadratic two-point
estimate after taking one weighted base derivative. The input norm controls
the jet together with its weighted derivative in the selected direction. -/
theorem exists_chartSobolevCovectorRemainder_weighted_derivative_cylHolder_le
    {r : ℝ} (hr : 0 < r) {J : E → E →L[ℝ] H^{s}(V)} (hJ : AnalyticOnNhd ℝ J (ball 0 r)) :
    let rem := chartSobolevCovectorRemainder J
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B D : ℝ) (u v : Point n → E) (e : Point n),
      let jet (w : Point n → E) p := (w p, p.1 • dirDeriv e w p)
      0 ≤ B → B < ρ → 0 ≤ D →
      (∀ p ∈ cylinder n R, DifferentiableAt ℝ u p) →
      (∀ p ∈ cylinder n R, DifferentiableAt ℝ v p) →
      cylHolder α R (jet u) ≤ ENNReal.ofReal B → cylHolder α R (jet v) ≤ ENNReal.ofReal B →
      cylHolder α R (fun p => jet u p - jet v p) ≤ ENNReal.ofReal D →
      cylHolder α R (fun p => p.1 • (dirDeriv e (rem ∘ u) p - dirDeriv e (rem ∘ v) p)) ≤
        ENNReal.ofReal (3*C*B*D) := by
  intro rem
  obtain ⟨C,hC,ρ,hρ,h⟩ := exists_differentiatedJetRemainder_cylHolder_le
    (hJ 0 (mem_ball_self hr)).contDiffAt
  refine ⟨C,hC,min ρ r,lt_min hρ hr,?_⟩
  intro n α R B D u v e jet hB hSmall hD hu hv hju hjv hd
  have hField (w : Point n → E) (hw : cylHolder α R (jet w) ≤ ENNReal.ofReal B)
      (p : Point n) (hp : p ∈ cylinder n R) : w p ∈ ball 0 r := by
    have hsup : cylSup R (jet w) ≤ ENNReal.ofReal B :=
      (le_self_add : cylSup R (jet w) ≤ cylHolder α R (jet w)).trans hw
    have hJetNorm : ‖jet w p‖ ≤ B := calc
      _ ≤ (cylSup R (jet w)).toReal := norm_le_toReal_cylSup (hsup.trans_lt ENNReal.ofReal_lt_top) hp
      _ ≤ (ENNReal.ofReal B).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hsup
      _ = B := ENNReal.toReal_ofReal hB
    exact mem_ball_zero_iff.mpr ((norm_fst_le (jet w p)).trans hJetNorm |>.trans_lt
      (hSmall.trans_le (min_le_right _ _)))
  have hEstimate := h α R B D (jet u) (jet v) hB (hSmall.trans_le (min_le_left _ _)) hD hju hjv hd
  rw [cylHolder_congr α R (v := fun p => simonDifferentiatedJetRemainder J (jet u p) -
    simonDifferentiatedJetRemainder J (jet v p))]
  · exact hEstimate
  · intro p hp
    change p.1 • (dirDeriv e (rem ∘ u) p - dirDeriv e (rem ∘ v) p) = _
    rw [smul_sub]
    exact congrArg₂ (· - ·)
      (smul_fderiv_comp_simonTaylorRemainder J u (hu p hp) (hJ _ (hField u hju p hp)).differentiableAt p.1 e)
      (smul_fderiv_comp_simonTaylorRemainder J v (hv p hp) (hJ _ (hField v hjv p hp)).differentiableAt p.1 e)

end Taylor

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l d k n s : ℕ} {Γ : Set (Vec d)}

/-- Taking a pair of fields in the product norm costs at most the sum
of their cylinder Hölder norms. -/
theorem cylHolder_prod_le {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (α : ℝ≥0) (R : ℝ) (u : Point n → X) (v : Point n → Y) :
    cylHolder α R (fun p => (u p,v p)) ≤ cylHolder α R u + cylHolder α R v := by
  let D := cylinder n R
  let T {W : Type} [NormedAddCommGroup W] (w : Point n → W) (p q : D) :=
    ENNReal.ofReal (‖w p - w q‖ / jointDist p.val q.val ^ (α : ℝ))
  let S {W : Type} [NormedAddCommGroup W] (w : Point n → W) :=
    ⨆ p : D, ⨆ q : D, ⨆ (_ : p ≠ q), T w p q
  have hnorm (x : X) (y : Y) : ‖(x,y)‖ ≤ ‖x‖ + ‖y‖ := by
    rw [Prod.norm_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hsup : cylSup R (fun p => (u p,v p)) ≤ cylSup R u + cylSup R v := by
    refine iSup_le fun p => ?_
    exact (ENNReal.ofReal_le_ofReal (hnorm (u p) (v p))).trans (ENNReal.ofReal_add_le.trans
      (add_le_add (le_iSup (fun p : D => ENNReal.ofReal ‖u p‖) p)
        (le_iSup (fun p : D => ENNReal.ofReal ‖v p‖) p)))
  have hsem : S (fun p => (u p,v p)) ≤ S u + S v := by
    refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
    let b := jointDist p.val q.val ^ (α : ℝ)
    have hb : 0 ≤ b := Real.rpow_nonneg (add_nonneg (abs_nonneg _) (norm_nonneg _)) _
    change ENNReal.ofReal (‖(u p-u q,v p-v q)‖ / b) ≤ S u + S v
    calc
      _ ≤ ENNReal.ofReal ((‖u p-u q‖ + ‖v p-v q‖) / b) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hnorm _ _) hb)
      _ ≤ T u p q + T v p q := by rw [add_div]; exact ENNReal.ofReal_add_le
      _ ≤ S u + S v := add_le_add
        (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl)))
        (le_iSup_of_le p (le_iSup_of_le q (le_iSup_of_le hpq le_rfl)))
  change cylSup R (fun p => (u p,v p)) + S (fun p => (u p,v p)) ≤
    (cylSup R u + S u) + (cylSup R v + S v)
  exact (add_le_add hsup hsem).trans_eq (by ac_rfl)

/-- The eight fields measured in the weighted solution seminorm form one
Hölder jet, with `h/r`, the conical derivative blocks, and exactly the
radial weights of the translation and degree-one derivatives. -/
theorem cylHolder_mixedSolutionJet_le (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (zH : Point n → LinkSobolev A s) (z0 : Point n → Vec d)
    (z1 : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s) :
    let jet := fun p : Point n =>
      (((p.1⁻¹ • zH p, WithLp.toLp 2 (cylGradient zH p,U p)),
        (WithLp.toLp 2 (weightedHessian zH p, WithLp.toLp 2 (M p,WithLp.toLp 2 (M p,H p))),
          cylGradient z0 p)),
        ((weightedHessian z0 p,z1 p),(rCylGradient z1 p,rSqCylHessian z1 p)))
    cylHolder α R jet ≤ cylMinimalXOn A k α 1 (cylinder n R) zH z0 z1 U M H := by
  let a := fun p : Point n => p.1⁻¹ • zH p
  let b := fun p : Point n => WithLp.toLp 2 (cylGradient zH p,U p)
  let c := fun p : Point n =>
    WithLp.toLp 2 (weightedHessian zH p, WithLp.toLp 2 (M p,WithLp.toLp 2 (M p,H p)))
  let d := cylGradient z0
  let e := weightedHessian z0
  let f := z1
  let g := rCylGradient z1
  let h := rSqCylHessian z1
  let ab := fun p : Point n => (a p,b p)
  let cd := fun p : Point n => (c p,d p)
  let ef := fun p : Point n => (e p,f p)
  let gh := fun p : Point n => (g p,h p)
  let abcd := fun p : Point n => (ab p,cd p)
  let efgh := fun p : Point n => (ef p,gh p)
  change cylHolder α R (fun p => (abcd p,efgh p)) ≤ _
  simp only [cylMinimalXOn, cylScaledHolderOn_one_cylinder]
  have h₁ := (cylHolder_prod_le α R ab cd).trans
    (add_le_add (cylHolder_prod_le α R a b) (cylHolder_prod_le α R c d))
  have h₂ := (cylHolder_prod_le α R ef gh).trans
    (add_le_add (cylHolder_prod_le α R e f) (cylHolder_prod_le α R g h))
  refine (cylHolder_prod_le α R abcd efgh).trans ((add_le_add h₁ h₂).trans_eq ?_)
  dsimp only [a,b,c,d,e,f,g,h]
  ac_rfl

/-- The projected source takes values in the high, translation, and
degree-one targets of the minimal-submanifold system. -/
abbrev SimonProjectedSource (A : LinkAtlas l Γ) (k s : ℕ) :=
  LinkSobolev A s × Vec d × ↥(linkDegreeOneSubspace A k)

/-- The sum of the three source norms is bounded by the joint cylinder
Hölder norm. These are the normalized source fields, before the factors
`r⁻¹`, `r⁻¹`, and `r⁻²` in the three equations. -/
theorem cylMinimalYOn_le_joint_cylHolder (A : LinkAtlas l Γ) (k : ℕ) (α : ℝ≥0) (R : ℝ)
    (f : Point n → SimonProjectedSource A k s) :
    cylMinimalYOn A k α 1 (cylinder n R) (fun p => (f p).1) (fun p => (f p).2.1)
      (fun p => (f p).2.2) ≤ cylHolder α R f + cylHolder α R f + cylHolder α R f := by
  let HF := LinkSobolev A s
  let TF := Vec d
  let LF := ↥(linkDegreeOneSubspace A k)
  let H := ContinuousLinearMap.fst ℝ HF (TF × LF)
  let low := ContinuousLinearMap.snd ℝ HF (TF × LF)
  let T := ContinuousLinearMap.fst ℝ TF LF
  let L := ContinuousLinearMap.snd ℝ TF LF
  have hH := cylHolder_comp_contraction_le H (ContinuousLinearMap.norm_fst_le ℝ HF (TF × LF)) α R f
  have hLow := cylHolder_comp_contraction_le low (ContinuousLinearMap.norm_snd_le ℝ HF (TF × LF)) α R f
  have hT := cylHolder_comp_contraction_le T (ContinuousLinearMap.norm_fst_le ℝ TF LF) α R (low ∘ f)
  have hL := cylHolder_comp_contraction_le L (ContinuousLinearMap.norm_snd_le ℝ TF LF) α R (low ∘ f)
  simp only [cylMinimalYOn, cylScaledHolderOn_one_cylinder]
  exact add_le_add (add_le_add hH (hT.trans hLow)) (hL.trans hLow)

/-- The normalized source has the quadratic mixed difference estimate once
its full projected Euler map is realized in the fixed jet variables. The
linear map removed in this formula is the derivative at the model jet. -/
theorem exists_projectedSource_taylorRemainder_mixed_le (A : LinkAtlas l Γ) (k s : ℕ)
    {Q : E → SimonProjectedSource A k s} (hQ : ContDiffAt ℝ 2 Q 0) :
    let rem := fun u => Q u - Q 0 - fderiv ℝ Q 0 u
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B D : ℝ) (u v : Point n → E),
      0 ≤ B → B < ρ → 0 ≤ D →
      cylHolder α R u ≤ ENNReal.ofReal B → cylHolder α R v ≤ ENNReal.ofReal B →
      cylHolder α R (fun x => u x - v x) ≤ ENNReal.ofReal D →
      let f := fun x => rem (u x) - rem (v x)
      cylMinimalYOn A k α 1 (cylinder n R) (fun p => (f p).1) (fun p => (f p).2.1)
        (fun p => (f p).2.2) ≤ ENNReal.ofReal (C*B*D) := by
  intro rem
  obtain ⟨C,hC,ρ,hρ,h⟩ := exists_taylorRemainder_cylHolder_le_of_contDiffAt hQ
  refine ⟨9*C,by positivity,ρ,hρ,?_⟩
  intro n α R B D u v hB hBρ hD hu hv huv f
  have hJet := h α R B D u v hB hBρ hD hu hv huv
  have hMix := cylMinimalYOn_le_joint_cylHolder A k α R f
  refine hMix.trans ((add_le_add (add_le_add hJet hJet) hJet).trans_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The same projected Taylor remainder has a quadratic size estimate,
obtained by taking the second jet to be the model jet. -/
theorem exists_projectedSource_taylorRemainder_mixed_size_le (A : LinkAtlas l Γ) (k s : ℕ)
    {Q : E → SimonProjectedSource A k s} (hQ : ContDiffAt ℝ 2 Q 0) :
    let rem := fun u => Q u - Q 0 - fderiv ℝ Q 0 u
    ∃ C ≥ 0, ∃ ρ > 0, ∀ {n : ℕ} (α : ℝ≥0) (R B : ℝ) (u : Point n → E),
      0 ≤ B → B < ρ → cylHolder α R u ≤ ENNReal.ofReal B →
      let f := fun x => rem (u x)
      cylMinimalYOn A k α 1 (cylinder n R) (fun p => (f p).1) (fun p => (f p).2.1)
        (fun p => (f p).2.2) ≤ ENNReal.ofReal (C*B^2) := by
  intro rem
  obtain ⟨C,hC,ρ,hρ,h⟩ := exists_projectedSource_taylorRemainder_mixed_le A k s hQ
  refine ⟨C,hC,ρ,hρ,?_⟩
  intro n α R B u hB hSmall hu f
  have hzero : cylHolder α R (fun _ : Point n => (0 : E)) ≤ ENNReal.ofReal B :=
    (cylHolder_le_of_pointwise α R _ 0 0 (by simp) (by simp)).trans (by simp)
  have hdiff : cylHolder α R (fun p => u p - (0 : E)) ≤ ENNReal.ofReal B := by simpa only [sub_zero] using hu
  simpa only [sub_self, ContinuousLinearMap.map_zero, sub_zero, pow_two, mul_assoc] using
    h α R B B u (fun _ => 0) hB hSmall hB hu hzero hdiff

end Schauder.Analyticity
