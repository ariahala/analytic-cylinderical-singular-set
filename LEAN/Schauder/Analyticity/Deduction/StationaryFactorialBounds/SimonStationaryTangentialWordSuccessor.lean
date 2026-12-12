import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordData
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialRecurrence
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialSystemDerivative
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialTrialCanonical
import Schauder.Analyticity.Deduction.StationaryFactorialBounds.SimonStationaryTangentialWordLimits

/-! # From the absorbed signed differences to the next stationary word -/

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

local instance stationarySuccessorWordMixedArgumentsNormedAddCommGroup (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedAddCommGroup (SimonMixedArguments A k n s) := inferInstance
local instance stationarySuccessorWordMixedArgumentsNormedSpace (A : LinkAtlas l Γ) (k n s : ℕ) :
    NormedSpace ℝ (SimonMixedArguments A k n s) := inferInstance

local instance stationarySuccessorWordSourceNormedAddCommGroup (A : LinkAtlas l Γ) (k s : ℕ) :
    NormedAddCommGroup (SimonMixedSourceRange A k s) := inferInstance
local instance stationarySuccessorWordSourceNormedSpace (A : LinkAtlas l Γ) (k s : ℕ) :
    NormedSpace ℝ (SimonMixedSourceRange A k s) := inferInstance

/-- An absorbed word produces the next physical derivative on every smaller
cylinder. Its mixed norm retains the single inverse radius gap from the
signed recurrence. -/
theorem StationaryTangentialWord.exists_succ {T : SimonWeakTranslationTrial A k n s b}
    {f : Point n → SimonMixedSourceRange A k s} (W : StationaryTangentialWord T f α m j S)
    (sphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs₂ : 2 ≤ s) (hk : 2 ≤ k)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hR : 1/2 ≤ R) (hRS : R < S) (hS : S ≤ 1)
    (hu : ContDiffOn ℝ ∞ T.mixedArguments (cylinder n S)) (hf : ContDiffOn ℝ ∞ f (cylinder n S))
    {q P μ L : ℝ} (hNested : W.trial.HasNestedDifferenceBound α q P)
    (hSrc : HasWordSourceDifferenceBound W μ L) (i : Fin n) :
    ∃ V : StationaryTangentialWord T f α (m+1) (Fin.cons i j) R,
      V.trial.mixedSeminorm α ≤ 8 * ENNReal.ofReal (32*(P/(S-R))) := by
  let e : Vec n := EuclideanSpace.single i 1
  let t (a : ℕ) := (S-R)/64 * (1 / ((a:ℝ)+1))
  have hgap := sub_pos.mpr hRS
  have htpos (a : ℕ) : 0 < t a := by dsimp [t]; positivity
  have ht : Tendsto t atTop (𝓝[≠] (0:ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun a => (htpos a).ne'⟩
    simpa only [t,mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ((S-R)/64)
  have ht₁ (a : ℕ) : |t a| < (S-R)/32 := by
    rw [abs_of_pos (htpos a)]
    have hinv : 1/((a:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by
      simpa only [one_mul] using (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) a) : 1 ≤ (a:ℝ)+1))
    exact (mul_le_of_le_one_right (by positivity) hinv).trans_lt (by linarith only [hgap])
  have fit (a : ℕ) : ‖t a • e‖ + R ≤ S := by
    rw [norm_smul, EuclideanSpace.orthonormal_single.norm_eq_one i, mul_one, Real.norm_eq_abs]
    linarith only [ht₁ a,hgap]
  let B := ENNReal.ofReal (32*(P/(S-R)))
  have Bfin : B < ⊤ := ENNReal.ofReal_lt_top
  have hx (a : ℕ) : W.trial.differenceNorm α (t a) e R ≤ B :=
    hNested.2 hR hgap (by linarith) (by linarith) i (t a) (abs_pos.mpr (htpos a).ne') (ht₁ a)
  let F := cylinderTangentialCoordinateDeriv m j f
  let G := cylinderTangentialCoordinateDeriv (m+1) (Fin.cons i j) f
  let H : SimonMixedSourceRange A k s →L[ℝ] LinkSobolev A s :=
    (simonPhysicalHighSobolevSpace A k s).subtypeL.comp (ContinuousLinearMap.fst ℝ ↥(simonPhysicalHighSobolevSpace A k s) (Vec d × ↥(linkDegreeOneSubspace A k)))
  let low := ContinuousLinearMap.snd ℝ ↥(simonPhysicalHighSobolevSpace A k s) (Vec d × ↥(linkDegreeOneSubspace A k))
  let A₀ := (ContinuousLinearMap.fst ℝ (Vec d) ↥(linkDegreeOneSubspace A k)).comp low
  let A₁ := (ContinuousLinearMap.snd ℝ (Vec d) ↥(linkDegreeOneSubspace A k)).comp low
  have sub : cylinder n R ⊆ cylinder n S :=
    prod_mono (Ioo_subset_Ioo le_rfl hRS.le) (ball_subset_ball hRS.le)
  have hg : HasAxialDerivativeOn e R F G := fun p hp => hasAxialDerivativeOn_coordinateWord hf i j p (sub hp)
  have hH := HasAxialDerivativeOn.comp_clm H hg
  have h₀ := HasAxialDerivativeOn.comp_clm A₀ hg
  have h₁ := HasAxialDerivativeOn.comp_clm A₁ hg
  let Y := ENNReal.ofReal μ * B + ENNReal.ofReal L
  have yfin : Y < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top Bfin,ENNReal.ofReal_lt_top⟩
  have hy (a : ℕ) : cylMinimalYOn A k α 1 (cylinder n R) (tangentialDiffQuot (t a) e (H ∘ F))
      (tangentialDiffQuot (t a) e (A₀ ∘ F)) (tangentialDiffQuot (t a) e (A₁ ∘ F)) ≤ Y :=
    (hSrc i (t a) (abs_pos.mpr (htpos a).ne') R (fit a)).trans
      (add_le_add (mul_le_mul_right (hx a) _) le_rfl)
  have hY := cylMinimalYOn_axialDerivative_lt_top ht yfin hH h₀ h₁ hy
  obtain ⟨D,hD,hC,hL,hX,hFields,hSys⟩ :=
    MinimalLinearSystemOn.exists_axialDerivativeTrial sphere hs₂ hk (by linarith only [hR])
      W.trial W.equation i t ht α B.toNNReal hα hα₁ W.finite_X fit
      (fun a => (hx a).trans_eq (ENNReal.coe_toNNReal Bfin.ne).symm) hH h₀ h₁ hY
  rw [ENNReal.coe_toNNReal Bfin.ne] at hX
  have eqDer {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {u z : Point n → X}
      (h : z = cylinderTangentialCoordinateDeriv m j u) :
      dirDeriv ((0,e) : Point n) z = cylinderTangentialCoordinateDeriv (m+1) (Fin.cons i j) u := by
    simp only [h,cylinderTangentialCoordinateDeriv,Fin.cons_zero,Fin.tail_cons,tangentDir,e]
  refine ⟨⟨D, W.canonical.axialDerivative sphere e ht fit hFields, hD.trans (eqDer W.height_eq),
    hC.trans (eqDer W.center_eq), hL.trans (eqDer W.label_eq), ?_, hSys,
    hX.trans_lt (ENNReal.mul_lt_top (by norm_num) Bfin), hY⟩, hX⟩
  intro p hp
  have hword := (hasAxialDerivativeOn_coordinateWord hu i j).tendsto_diffQuot ht (sub hp)
  have htrial := hFields.tendsto_diffQuot ht hp
  have he (a : ℕ) : tangentialDiffQuot (t a) e W.trial.mixedArguments p =
      tangentialDiffQuot (t a) e (cylinderTangentialCoordinateDeriv m j T.mixedArguments) p := by
    have hmap := mapsTo_spineRescale_cylinder (t a • e) zero_lt_one (by simpa only [one_mul] using fit a)
    simp only [tangentialDiffQuot,W.arguments_eq (sub hp),W.arguments_eq (hmap hp)]
  exact tendsto_nhds_unique (htrial.congr he) hword

end
end Schauder.Analyticity
