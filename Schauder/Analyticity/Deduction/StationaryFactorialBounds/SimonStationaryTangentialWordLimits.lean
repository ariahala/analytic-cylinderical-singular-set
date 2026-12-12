import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSystemDerivativeLimit
import Schauder.Analyticity.Deduction.SpineTraces.LowModeTangentialTraceBounds
import Schauder.Analyticity.SpineLocalization.PatchingAndLimits.TangentialLocalizationHolderLimitBound

/-! # Axial differentiation of coordinate words and closure of the source norm -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal NNReal Topology

noncomputable section
set_option maxRecDepth 2000
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 200000
set_option cleanup.letToHave false

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {b R S : ℝ}
variable {α : ℝ≥0} {m : ℕ} {j : Fin m → Fin n}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasAxialDerivativeOn_coordinateWord {u : Point n → E} (hu : ContDiffOn ℝ ∞ u (cylinder n S))
    (i : Fin n) (j : Fin m → Fin n) : HasAxialDerivativeOn (EuclideanSpace.single i 1) S
      (cylinderTangentialCoordinateDeriv m j u) (cylinderTangentialCoordinateDeriv (m+1) (Fin.cons i j) u) := by
  intro p hp
  let g := cylinderTangentialCoordinateDeriv m j u
  let e : Vec n := EuclideanSpace.single i 1
  have hp₀ : spineRescale ((0:ℝ) • e) 1 p = p := by simp [spineRescale]
  have hp' : HasDerivAt (fun a : ℝ => spineRescale (a • e) 1 p) (tangentDir i) 0 := by
    have hy : HasDerivAt (fun a : ℝ => a • e + p.2) e 0 := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id (0:ℝ)).smul_const e).add_const p.2)
    simpa only [spineRescale,one_mul,one_smul,tangentDir,e] using (hasDerivAt_const (0:ℝ) p.1).prodMk hy
  have hO : IsOpen (cylinder n S) := isOpen_Ioo.prod isOpen_ball
  have hd := ((contDiffOn_cylinderTangentialCoordinateDeriv hO hu m j).contDiffAt
    (hO.mem_nhds hp)).differentiableAt (by simp)
  have hh := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hp' hp₀.symm
  simpa only [e,g,Function.comp_def,cylinderTangentialCoordinateDeriv,Fin.cons_zero,Fin.tail_cons,
    dirDeriv] using hh

theorem HasAxialDerivativeOn.comp_clm {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] (L : E →L[ℝ] E') {v : Vec n} {u u' : Point n → E}
    (h : HasAxialDerivativeOn v R u u') : HasAxialDerivativeOn v R (L ∘ u) (L ∘ u') :=
  fun p hp => L.hasFDerivAt.comp_hasDerivAt 0 (h p hp)

private theorem cylHolder_axialDerivative_lt_top {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {e : Vec n} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) {Y : ℝ≥0∞} (yfin : Y < ⊤)
    {z w : Point n → X} (hz : HasAxialDerivativeOn e R z w)
    (hB : ∀ a, cylHolder α R (tangentialDiffQuot (t a) e z) ≤ Y) :
    cylHolder α R w < ⊤ := by
  let u (a : ℕ) := tangentialDiffQuot (t a) e z
  have hlim (p : Point n) (hp : p ∈ cylinder n R) : Tendsto (fun a => u a p) atTop (𝓝 (w p)) :=
    hz.tendsto_diffQuot ht hp
  have hU : ∀ᶠ a in atTop, cylHolder α R (u a) ≤ Y := Eventually.of_forall hB
  exact (cylHolder_le_of_eventually_le_of_pointwise_tendsto atTop α R hlim hU).trans_lt yfin

private theorem threeENNReal_summands {a b c B : ℝ≥0∞} (h : a+b+c ≤ B) : a ≤ B ∧ b ≤ B ∧ c ≤ B :=
  ⟨le_self_add.trans (le_self_add.trans h),le_add_self.trans (le_self_add.trans h),le_add_self.trans h⟩

private theorem finite_holderSum_of_diffQuot_bound
    {X₁ X₂ X₃ : Type*} [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]
    [NormedAddCommGroup X₂] [NormedSpace ℝ X₂] [NormedAddCommGroup X₃] [NormedSpace ℝ X₃]
    {e : Vec n} {t : ℕ → ℝ} (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    {Y : ℝ≥0∞} (yfin : Y < ⊤) {fH gH : Point n → X₁}
    {f₀ g₀ : Point n → X₂} {f₁ g₁ : Point n → X₃}
    (hH : HasAxialDerivativeOn e R fH gH) (h₀ : HasAxialDerivativeOn e R f₀ g₀)
    (h₁ : HasAxialDerivativeOn e R f₁ g₁)
    (hy : ∀ a, cylHolder α R (tangentialDiffQuot (t a) e fH) +
      cylHolder α R (tangentialDiffQuot (t a) e f₀) + cylHolder α R (tangentialDiffQuot (t a) e f₁) ≤ Y) :
    cylHolder α R gH + cylHolder α R g₀ + cylHolder α R g₁ < ⊤ := by
  have h₁Bound := cylHolder_axialDerivative_lt_top ht yfin hH (fun a => (threeENNReal_summands (hy a)).1)
  have h₂Bound := cylHolder_axialDerivative_lt_top ht yfin h₀ (fun a => (threeENNReal_summands (hy a)).2.1)
  have h₃Bound := cylHolder_axialDerivative_lt_top ht yfin h₁ (fun a => (threeENNReal_summands (hy a)).2.2)
  exact ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨h₁Bound,h₂Bound⟩,h₃Bound⟩

/-- A uniform bound for signed source quotients gives a finite mixed source
norm for their pointwise axial derivative on the same cylinder. -/
theorem cylMinimalYOn_axialDerivative_lt_top {e : Vec n} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝[≠] (0 : ℝ))) {Y : ℝ≥0∞} (yfin : Y < ⊤)
    {fH gH : Point n → LinkSobolev A s} {f₀ g₀ : Point n → Vec d}
    {f₁ g₁ : Point n → ↥(linkDegreeOneSubspace A k)}
    (hH : HasAxialDerivativeOn e R fH gH) (h₀ : HasAxialDerivativeOn e R f₀ g₀)
    (h₁ : HasAxialDerivativeOn e R f₁ g₁)
    (hY : ∀ a, cylMinimalYOn A k α 1 (cylinder n R) (tangentialDiffQuot (t a) e fH)
      (tangentialDiffQuot (t a) e f₀) (tangentialDiffQuot (t a) e f₁) ≤ Y) :
    cylMinimalYOn A k α 1 (cylinder n R) gH g₀ g₁ < ⊤ := by
  simp only [cylMinimalYOn,cylScaledHolderOn_one_cylinder] at hY ⊢
  exact finite_holderSum_of_diffQuot_bound ht yfin hH h₀ h₁ hY

end
end Schauder.Analyticity
