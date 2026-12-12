import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationSourceMoment
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiFluxCoefficient
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxForTriples

/-! # Translation covectors in Euclidean and normal-connection jet coordinates -/

namespace Schauder.Analyticity

open Set
noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Restores the tangential part of the angular derivative from the value of
the normal section. The change of jet coordinates fixes every center test. -/
def simonTranslationJetShear (L : Vec d →L[ℝ] (Vec l →L[ℝ] Vec d)) :
    SimonAreaFirstJet E n d l ≃L[ℝ] SimonAreaFirstJet E n d l where
  toFun z := (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,L z.2.2.2.1 + z.2.2.2.2.2)
  invFun z := (z.1,z.2.1,z.2.2.1,z.2.2.2.1,z.2.2.2.2.1,z.2.2.2.2.2 - L z.2.2.2.1)
  left_inv z := by simp
  right_inv z := by simp
  map_add' z y := by simp [add_add_add_comm]
  map_smul' t z := by simp [smul_add]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def simonTranslationChartShear (A : LinkAtlas l Γ) (i : Fin A.count) (x : Vec l) :
    SimonAreaFirstJet E n d l ≃L[ℝ] SimonAreaFirstJet E n d l :=
  simonTranslationJetShear (fderiv ℝ (fun y => (sphericalNormalFiber Γ (A.param i y)).starProjection) x).flip

/-- The Euclidean trial jet expressed using the independent covariant slots. -/
def simonTranslationCovariantTrialJet (A : LinkAtlas l Γ) (a : Point n → Vec d) (b : Point n → E)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l) : SimonAreaFirstJet E n d l :=
  (simonTranslationChartShear A i x).symm (simonPhysicalFieldJet A a b H p i x)

set_option maxHeartbeats 850000 in
theorem simonTranslationCovector_chart (v : E → NormalSection Γ) (hk : k = l+1)
    (i : Fin A.count) (x : Vec l) (z : SimonAreaFirstJet E n d l) (W : Point n →L[ℝ] Vec d) :
    fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (simonTranslationChartShear A i x z)
        (0,W,0,0,0,0) =
      fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x) z (0,W,0,0,0,0) := by
  let T := simonTranslationChartShear (E := E) (n := n) A i x
  let I : SimonAreaFirstJet E n d l := (0,W,0,0,0,0)
  have h : T I = I := by simp [I,T,simonTranslationChartShear,simonTranslationJetShear]
  change _ = fderiv ℝ (simonAreaFirstJetDensity A v hk i x ∘ T) z I
  rw [T.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  exact congrArg (fderiv ℝ (simonAreaFirstJetDensity A v hk i x) (T z)) h.symm

private theorem smul_fderiv_at {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (g : X → Y) (t : ℝ) (x : X) :
    fderiv ℝ (fun y => t • g y) x = t • fderiv ℝ g x := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := g) t) x

theorem simonPhysicalFieldJet_smul (a : Point n → Vec d) (b : Point n → E)
    (H : Point n → C(Γ,Vec d)) (t : ℝ) (p : Point n) (i : Fin A.count) (x : Vec l) :
    simonPhysicalFieldJet A (t • a) (t • b) (t • H) p i x = t • simonPhysicalFieldJet A a b H p i x := by
  simp only [simonPhysicalFieldJet,Pi.smul_apply,ContinuousMap.smul_apply,smul_fderiv_at,
    fderiv_const_smul_field,Prod.smul_mk,smul_comm p.1 t,smul_comm p.1⁻¹ t]

set_option synthInstance.maxHeartbeats 160000 in
set_option maxSynthPendingDepth 5 in
set_option maxHeartbeats 1200000 in
/-- The physical translation-flux coefficient at every amplitude is its
covariant center partial, multiplied by the polar and link volume factors. -/
theorem simonPhysicalAmplitudeChartCoefficient_translation_smul
    (v : linkDegreeOneSubspace A k → NormalSection Γ) (hk : k=l+1)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k) (H : Point n → C(Γ,Vec d))
    (p : Point n) (i : Fin A.count) (x : Vec l) (j : Fin (n+1)) (w : Vec d) (t : ℝ) :
    simonPhysicalAmplitudeChartCoefficient A v hk (t • a) (t • b) (t • H) w 0 0 j.succ i p x =
      (p.1^(k-1) * Real.sqrt (linkChartMetric (A.param i) x).det) *
        fderiv ℝ (simonCovariantAreaFirstJetDensity A v hk i x)
          (t • simonTranslationCovariantTrialJet A a b H p i x)
          (0,(simonBaseCoordinate n j).smulRight w,0,0,0,0) := by
  let T := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A i x
  let z := simonTranslationCovariantTrialJet A a b H p i x
  have he : T (t • z) = t • simonPhysicalFieldJet A a b H p i x := by
    rw [map_smul]; exact congrArg (fun y : SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l => t • y) (T.apply_symm_apply _)
  have hz {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (c : ℝ) : c • (0 : X →L[ℝ] Y) = 0 := by ext y; simp
  simp only [simonPhysicalAmplitudeChartCoefficient,Fin.cases_succ,simonAmplitudeGradientJet,
    ContinuousMap.zero_apply,ContinuousLinearMap.smulRight_zero,hz,simonPhysicalFieldJet_smul]
  rw [← he]
  exact congrArg (_ * ·) (simonTranslationCovector_chart v hk i x (t • z) _)

end
end Schauder.Analyticity
