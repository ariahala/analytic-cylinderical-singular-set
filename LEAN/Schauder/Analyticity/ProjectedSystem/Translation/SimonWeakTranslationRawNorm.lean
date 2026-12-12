import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationRawTrial
import Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

/-! # The eight-term seminorm of the raw weak derivative arrays -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

set_option synthInstance.maxSize 768
set_option maxSynthPendingDepth 5

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {R : ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace WeakBaseDerivativeData

/-- The array of the weighted first weak base derivatives. -/
def gradientArray (W : WeakBaseDerivativeData E n R) (a : ℕ) (p : Point n) :
    PiLp 2 (fun _ : Fin (n+1) => E) :=
  WithLp.toLp 2 (fun i => p.1 ^ a • W.first p (coordDir n i))

/-- The array of the weighted second weak base derivatives. -/
def hessianArray (W : WeakBaseDerivativeData E n R) (b : ℕ) (p : Point n) :
    PiLp 2 (fun _ : Fin (n+1) => PiLp 2 (fun _ : Fin (n+1) => E)) :=
  WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j =>
    p.1 ^ b • W.second p (coordDir n i) (coordDir n j)))

/-- All four base arrays in the mixed seminorm agree everywhere on the cylinder
with the scaled arrays of raw weak derivatives. -/
theorem Represents.weighted_arrays {W : WeakBaseDerivativeData E n R}
    {u : Point n → E} (he : W.Represents u) (hu : ContDiffOn ℝ 2 u (cylinder n R))
    {p : Point n} (hp : p ∈ cylinder n R) :
    cylGradient u p = W.gradientArray 0 p ∧ weightedHessian u p = W.hessianArray 1 p ∧
    rCylGradient u p = W.gradientArray 1 p ∧ rSqCylHessian u p = W.hessianArray 2 p := by
  have h₂ := hu.contDiffAt ((cylinderOpens n R).isOpen.mem_nhds hp)
  have hg i : dirDeriv (coordDir n i) u p = W.first p (coordDir n i) := by
    rw [dirDeriv,(he.2 p hp).1]
  have hh i j : dirDeriv (coordDir n i) (dirDeriv (coordDir n j) u) p =
      W.second p (coordDir n i) (coordDir n j) := by
    let L := ContinuousLinearMap.apply ℝ E (coordDir n j)
    have hd := L.hasFDerivAt.comp p
      ((h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    exact (congrArg (fun P : Point n →L[ℝ] E => P (coordDir n i)) hd.fderiv).trans
      (congrArg (fun P : Point n →L[ℝ] Point n →L[ℝ] E => P (coordDir n i) (coordDir n j)) (he.2 p hp).2)
  refine ⟨?_,?_,?_,?_⟩
  · ext i
    change dirDeriv _ u p = p.1^0 • _
    simpa only [pow_zero,one_smul] using hg i
  · ext i j
    change p.1 • dirDeriv _ (dirDeriv _ u) p = p.1^1 • _
    rw [pow_one,hh]
  · ext i
    change p.1 • dirDeriv _ u p = p.1^1 • _
    rw [pow_one,hg]
  · ext i j
    change p.1 • p.1 • dirDeriv _ (dirDeriv _ u) p = p.1^2 • _
    rw [hh,smul_smul,pow_two]

/-- The raw difference retains its two distributional derivatives. -/
def sub (W V : WeakBaseDerivativeData E n R) : WeakBaseDerivativeData E n R :=
  ⟨W.value - V.value, W.first - V.first, W.second - V.second,
    W.weakFirst.sub V.weakFirst, W.weakSecond.sub V.weakSecond⟩

theorem Represents.sub {W V : WeakBaseDerivativeData E n R} {u v : Point n → E}
    (hW : W.Represents u) (hV : V.Represents v)
    (hu : ContDiffOn ℝ 2 u (cylinder n R)) (hv : ContDiffOn ℝ 2 v (cylinder n R)) :
    (W.sub V).Represents (u-v) := by
  refine ⟨hW.1.sub hV.1,?_⟩
  intro p hp
  have hop := (cylinderOpens n R).isOpen
  have h₁ x (hx : x ∈ cylinder n R) : fderiv ℝ (u-v) x = fderiv ℝ u x - fderiv ℝ v x :=
    fderiv_sub ((hu.contDiffAt (hop.mem_nhds hx)).differentiableAt (by norm_num))
      ((hv.contDiffAt (hop.mem_nhds hx)).differentiableAt (by norm_num))
  have hnear : fderiv ℝ (u-v) =ᶠ[𝓝 p] (fderiv ℝ u - fderiv ℝ v) :=
    Filter.mem_of_superset (hop.mem_nhds hp) h₁
  have h₂ (f : Point n → E) (hf : ContDiffOn ℝ 2 f (cylinder n R)) :
      DifferentiableAt ℝ (fderiv ℝ f) p :=
    (((hf.contDiffAt (hop.mem_nhds hp)).fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  constructor
  · rw [h₁ p hp,(hW.2 p hp).1,(hV.2 p hp).1]
    rfl
  · rw [hnear.fderiv_eq,fderiv_sub (h₂ u hu) (h₂ v hv),(hW.2 p hp).2,(hV.2 p hp).2]
    rfl

end WeakBaseDerivativeData

/-- The unscaled joint Hölder seminorm sum in the manuscript, evaluated on
the supplied weak jets and the chosen angular tensor representatives. -/
def rawTranslationMixedSeminorm (α : ℝ≥0)
    (z : WeakBaseDerivativeData (LinkSobolev A s) n R)
    (a : WeakBaseDerivativeData (Vec d) n R)
    (b : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R)
    (q : Point n → LinkSobolev A s) (B : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s) : ℝ≥0∞ :=
  cylHolder α R q +
    cylHolder α R (fun p => WithLp.toLp 2 (z.gradientArray 0 p,U p)) +
    cylHolder α R (fun p => WithLp.toLp 2 (z.hessianArray 1 p,
      WithLp.toLp 2 (M p,WithLp.toLp 2 (M p,H p)))) +
    cylHolder α R (a.gradientArray 0) + cylHolder α R (a.hessianArray 1) +
    cylHolder α R B + cylHolder α R (b.gradientArray 1) + cylHolder α R (b.hessianArray 2)

set_option maxHeartbeats 1200000 in
private theorem mixed_eq_raw (α : ℝ≥0)
    {u : Point n → LinkSobolev A s} {v : Point n → Vec d} {w : Point n → ↥(linkDegreeOneSubspace A k)}
    (hu : ContDiffOn ℝ 2 u (cylinder n R)) (hv : ContDiffOn ℝ 2 v (cylinder n R))
    (hw : ContDiffOn ℝ 2 w (cylinder n R))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    {z : WeakBaseDerivativeData (LinkSobolev A s) n R}
    {a : WeakBaseDerivativeData (Vec d) n R}
    {b : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R}
    {q : Point n → LinkSobolev A s} {B : Point n → ↥(linkDegreeOneSubspace A k)}
    (hz : z.Represents u) (ha : a.Represents v) (hb : b.Represents w)
    (hq : EqOn (fun p : Point n => p.1⁻¹ • u p) q (cylinder n R))
    (hB : EqOn w B (cylinder n R)) :
    cylMinimalXOn A k α 1 (cylinder n R) u v w U M H = rawTranslationMixedSeminorm α z a b q B U M H := by
  unfold cylMinimalXOn rawTranslationMixedSeminorm
  simp only [cylScaledHolderOn_one_cylinder]
  have hG p (hp : p ∈ cylinder n R) := hz.weighted_arrays hu hp
  have hA p (hp : p ∈ cylinder n R) := ha.weighted_arrays hv hp
  have hL p (hp : p ∈ cylinder n R) := hb.weighted_arrays hw hp
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_) ?_) ?_)
      ?_) ?_) ?_
  · exact cylHolder_congr α R (fun p hp => hq hp)
  · apply cylHolder_congr
    intro p hp
    exact congrArg (fun x => WithLp.toLp 2 (x,U p)) (hG p hp).1
  · apply cylHolder_congr
    intro p hp
    exact congrArg (fun x => WithLp.toLp 2 (x,WithLp.toLp 2 (M p,WithLp.toLp 2 (M p,H p)))) (hG p hp).2.1
  · exact cylHolder_congr α R (fun p hp => (hA p hp).1)
  · exact cylHolder_congr α R (fun p hp => (hA p hp).2.1)
  · exact cylHolder_congr α R (fun p hp => hB hp)
  · exact cylHolder_congr α R (fun p hp => (hL p hp).2.2.1)
  · exact cylHolder_congr α R (fun p hp => (hL p hp).2.2.2)

/-- The actual mixed seminorm is independent of changes on null sets in
the raw values when evaluated using their Hölder representatives. -/
theorem SimonWeakTranslationTrial.mixedSeminorm_eq_raw (T : SimonWeakTranslationTrial A k n s R) (α : ℝ≥0)
    (z : WeakBaseDerivativeData (LinkSobolev A s) n R)
    (a : WeakBaseDerivativeData (Vec d) n R)
    (b : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R)
    {q : Point n → LinkSobolev A s} {B : Point n → ↥(linkDegreeOneSubspace A k)}
    (hz : z.Represents T.height) (ha : a.Represents T.center) (hb : b.Represents T.label)
    (hq : EqOn T.divided q (cylinder n R)) (hB : EqOn T.label B (cylinder n R)) :
    T.mixedSeminorm α = rawTranslationMixedSeminorm α z a b q B T.angularGradient T.mixedHessian T.angularHessian :=
  mixed_eq_raw α T.contDiffOn_height T.contDiffOn_center T.contDiffOn_label _ _ _ hz ha hb hq hB

/-- The difference seminorm is the same eight-term expression on the
differences of the raw weak jets and angular tensors. -/
theorem SimonWeakTranslationTrial.mixedDifference_eq_raw (T S : SimonWeakTranslationTrial A k n s R) (α : ℝ≥0)
    {z z' : WeakBaseDerivativeData (LinkSobolev A s) n R} {a a' : WeakBaseDerivativeData (Vec d) n R}
    {b b' : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R}
    {q q' : Point n → LinkSobolev A s} {B B' : Point n → ↥(linkDegreeOneSubspace A k)}
    (hz : z.Represents T.height) (ha : a.Represents T.center) (hb : b.Represents T.label)
    (hz' : z'.Represents S.height) (ha' : a'.Represents S.center) (hb' : b'.Represents S.label)
    (hq : EqOn T.divided q (cylinder n R)) (hB : EqOn T.label B (cylinder n R))
    (hq' : EqOn S.divided q' (cylinder n R)) (hB' : EqOn S.label B' (cylinder n R)) :
    T.mixedDifference S α = rawTranslationMixedSeminorm α (z.sub z') (a.sub a') (b.sub b')
      (q-q') (B-B') (T.angularGradient-S.angularGradient) (T.mixedHessian-S.mixedHessian)
      (T.angularHessian-S.angularHessian) := by
  apply mixed_eq_raw α (T.contDiffOn_height.sub S.contDiffOn_height)
    (T.contDiffOn_center.sub S.contDiffOn_center) (T.contDiffOn_label.sub S.contDiffOn_label)
    _ _ _ (hz.sub hz' T.contDiffOn_height S.contDiffOn_height)
    (ha.sub ha' T.contDiffOn_center S.contDiffOn_center) (hb.sub hb' T.contDiffOn_label S.contDiffOn_label)
  · intro p hp
    simp only [Pi.sub_apply,smul_sub]
    exact congrArg₂ (· - ·) (hq hp) (hq' hp)
  · exact fun p hp => congrArg₂ (· - ·) (hB hp) (hB' hp)

open private fstL2 sndL2 from Schauder.Analyticity.SpineLocalization.MollificationAndDifferences.TangentialLocalizationSmoothedMixed

private theorem cylHolder_comp_lt_top {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ≥0} {f : Point n → E} (h : cylHolder α R f < ⊤) (L : E →L[ℝ] F) :
    cylHolder α R (fun p => L (f p)) < ⊤ :=
  (cylHolder_comp_clm_le L (B := ‖L‖₊) le_rfl α R f).trans_lt
    (ENNReal.mul_lt_top ENNReal.coe_lt_top h)

private theorem finiteWeightedDerivatives_of_arrays {α : ℝ≥0}
    {W : WeakBaseDerivativeData E n R} {a b : ℕ}
    (hg : cylHolder α R (W.gradientArray a) < ⊤)
    (hh : cylHolder α R (W.hessianArray b) < ⊤) : W.FiniteWeightedDerivatives α a b :=
  ⟨fun i => cylHolder_comp_lt_top hg (PiLp.proj (𝕜 := ℝ) 2 _ i),
    fun i j => cylHolder_comp_lt_top (cylHolder_comp_lt_top hh (PiLp.proj (𝕜 := ℝ) 2 _ i))
      (PiLp.proj (𝕜 := ℝ) 2 _ j)⟩

/-- Finite mixed norm of the supplied distributional jets suffices to select
a representative preserving all eight terms of the joint Hölder norm. -/
theorem exists_weakTranslationTrial_of_rawMixedSeminorm {α : ℝ≥0} (hα : 0 < α)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s)
    (z : WeakBaseDerivativeData (LinkSobolev A s) n R)
    (a : WeakBaseDerivativeData (Vec d) n R)
    (b : WeakBaseDerivativeData ↥(linkDegreeOneSubspace A k) n R)
    (q : Point n → LinkSobolev A s) (B : Point n → ↥(linkDegreeOneSubspace A k))
    (U : Point n → LinkTensorSobolev A 1 s)
    (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
    (H : Point n → LinkTensorSobolev A 2 s)
    (hX : rawTranslationMixedSeminorm α z a b q B U M H < ⊤)
    (hqe : (fun p : Point n => p.1⁻¹ • z.value p) =ᵐ[volume.restrict (cylinder n R)] q)
    (hbe : b.value =ᵐ[volume.restrict (cylinder n R)] B)
    (hhigh : ∀ᵐ p ∂volume.restrict (cylinder n R), is_high_link_section A k (z.value p))
    (hblocks : ∀ᵐ p ∂volume.restrict (cylinder n R), HasWeakConeAngularFiber A hs hs₂
      (q p) (z.first p) (U p) (M p) (H p)) :
    ∃ T : SimonWeakTranslationTrial A k n s R,
      z.Represents T.height ∧ a.Represents T.center ∧ b.Represents T.label ∧
      EqOn T.divided q (cylinder n R) ∧ EqOn T.label B (cylinder n R) ∧
      T.angularGradient = U ∧ T.mixedHessian = M ∧ T.angularHessian = H ∧
      T.mixedSeminorm α = rawTranslationMixedSeminorm α z a b q B U M H := by
  simp only [rawTranslationMixedSeminorm, ENNReal.add_lt_top] at hX
  obtain ⟨⟨⟨⟨⟨⟨⟨hq,hG⟩,hJ⟩,ha₁⟩,ha₂⟩,hB⟩,hb₁⟩,hb₂⟩ := hX
  have hz := finiteWeightedDerivatives_of_arrays (W := z) (a := 0) (b := 1)
    (cylHolder_comp_lt_top hG fstL2) (cylHolder_comp_lt_top hJ fstL2)
  obtain ⟨T,hz',ha',hb',hq',hB',rfl,rfl,rfl⟩ := exists_weakTranslationTrial_of_raw
    hα hs hs₂ z a b hz (finiteWeightedDerivatives_of_arrays ha₁ ha₂)
    (finiteWeightedDerivatives_of_arrays hb₁ hb₂) q B U M H hq hB (cylHolder_comp_lt_top hG sndL2)
    (cylHolder_comp_lt_top (cylHolder_comp_lt_top hJ sndL2) fstL2)
    (cylHolder_comp_lt_top (cylHolder_comp_lt_top (cylHolder_comp_lt_top hJ sndL2) sndL2) sndL2)
    hqe hbe hhigh hblocks
  exact ⟨T,hz',ha',hb',hq',hB',rfl,rfl,rfl,T.mixedSeminorm_eq_raw α z a b hz' ha' hb' hq' hB'⟩

end
end Schauder.Analyticity
