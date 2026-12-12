import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiJetSlots
import Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest

/-! # Source and flux of a scalar-amplitude physical test -/

namespace Schauder.Analyticity
open Set Filter
open scoped Topology ContDiff
noncomputable section
set_option cleanup.letToHave false
set_option maxHeartbeats 1000000

open private smulRight_comp_eq_sum_baseCoordinate from Schauder.Analyticity.ProjectedSystem.Translation.SimonTranslationTest

variable {l d n k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Value jets of a constant translation, constant degree-one label, and
a fixed angular section when their common scalar amplitude is one. -/
def simonAmplitudeValueJet (A : LinkAtlas l Γ) (u : E) (η : C(Γ,Vec d))
    (p : Point n) (i : Fin A.count) (x : Vec l) : SimonAreaFirstJet E n d l :=
  (u,0,0,p.1⁻¹ • η (A.param i x),0,p.1⁻¹ • fderiv ℝ (fun y => η (A.param i y)) x)

/-- Gradient jets produced by the base differential of the scalar amplitude. -/
def simonAmplitudeGradientJet (A : LinkAtlas l Γ) (w : Vec d) (u : E) (η : C(Γ,Vec d))
    (p : Point n) (i : Fin A.count) (x : Vec l) (L : Point n →L[ℝ] ℝ) : SimonAreaFirstJet E n d l :=
  (0,L.smulRight w,p.1 • L.smulRight u,0,L.smulRight (η (A.param i x)),0)

/-- Product rule for the physical trial jet in a scalar base amplitude. -/
theorem simonPhysicalFieldJet_amplitude
    (φ : Point n → ℝ) (w : Vec d) (u : E) (η : C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l)
    (hφ : DifferentiableAt ℝ φ p) (hη : DifferentiableAt ℝ (fun y => η (A.param i y)) x) :
    simonPhysicalFieldJet A (fun q => φ q • w) (fun q => φ q • u) (fun q => φ q • η) p i x =
      φ p • simonAmplitudeValueJet A u η p i x + simonAmplitudeGradientJet A w u η p i x (fderiv ℝ φ p) := by
  have ha := (hφ.hasFDerivAt.smul_const w).fderiv
  have hb := (hφ.hasFDerivAt.smul_const u).fderiv
  have hh := (hφ.hasFDerivAt.smul_const (η (A.param i x))).fderiv
  have hx : fderiv ℝ (fun y => φ p • η (A.param i y)) x =
      φ p • fderiv ℝ (fun y => η (A.param i y)) x := (hη.hasFDerivAt.const_smul (φ p)).fderiv
  have hz : φ p • (0 : Point n →L[ℝ] Vec d) = 0 := by
    apply ContinuousLinearMap.ext
    intro y
    simp only [smul_apply,zero_apply,smul_zero]
  simp only [simonPhysicalFieldJet,simonAmplitudeValueJet,simonAmplitudeGradientJet,ContinuousMap.smul_apply,
    ha,hb,hh,hx,hz,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add,add_zero,smul_comm p.1⁻¹ (φ p)]

private theorem gradientJet_eq_sum (w : Vec d) (u : E) (η : C(Γ,Vec d)) (p : Point n)
    (i : Fin A.count) (x : Vec l) (L : Point n →L[ℝ] ℝ) :
    simonAmplitudeGradientJet A w u η p i x L =
      ∑ j, L (coordDir n j) • simonAmplitudeGradientJet A w u η p i x (simonBaseCoordinate n j) := by
  have hsum {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (v : F) :
      L.smulRight v = ∑ j, L (coordDir n j) • (simonBaseCoordinate n j).smulRight v := by
    simpa only [ContinuousLinearMap.comp_id] using
      smulRight_comp_eq_sum_baseCoordinate (ContinuousLinearMap.id ℝ (Point n)) v L
  have hz (j : Fin (n+1)) : L (coordDir n j) • (0 : Vec l →L[ℝ] Vec d) = 0 := by
    ext a : 1
    simp only [smul_apply,zero_apply,smul_zero]
  simp only [simonAmplitudeGradientJet,Prod.smul_mk,smul_zero,hz]
  apply Prod.ext
  · simp only [Prod.fst_sum, Finset.sum_const_zero]
  · apply Prod.ext
    · simpa only [Prod.fst_sum,Prod.snd_sum] using hsum w
    · apply Prod.ext
      · simp only [Prod.snd_sum,Prod.fst_sum]
        rw [hsum u,Finset.smul_sum]
        exact Finset.sum_congr rfl fun j _ => smul_comm _ _ _
      · apply Prod.ext
        · simp only [Prod.fst_sum,Prod.snd_sum,Finset.sum_const_zero]
        · apply Prod.ext
          · simpa only [Prod.fst_sum,Prod.snd_sum] using hsum (η (A.param i x))
          · simp only [Prod.snd_sum,Finset.sum_const_zero]

/-- A general independent-slot covector acts on a scalar-amplitude triple by
one source and one flux per base direction, with all physical radius factors. -/
theorem simonPhysicalFieldJet_amplitude_contraction
    (Q : SimonAreaFirstJet E n d l →L[ℝ] ℝ) (φ : Point n → ℝ) (w : Vec d) (u : E)
    (η : C(Γ,Vec d)) (p : Point n) (i : Fin A.count) (x : Vec l)
    (hφ : DifferentiableAt ℝ φ p) (hη : DifferentiableAt ℝ (fun y => η (A.param i y)) x) :
    Q (simonPhysicalFieldJet A (fun q => φ q • w) (fun q => φ q • u) (fun q => φ q • η) p i x) =
      φ p * Q (simonAmplitudeValueJet A u η p i x) + ∑ j, dirDeriv (coordDir n j) φ p *
        Q (simonAmplitudeGradientJet A w u η p i x (simonBaseCoordinate n j)) := by
  rw [simonPhysicalFieldJet_amplitude φ w u η p i x hφ hη,map_add, map_smul,gradientJet_eq_sum, map_sum]
  simp only [dirDeriv,map_smul,smul_eq_mul]

end
end Schauder.Analyticity
