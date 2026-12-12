import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluingJets

/-! # Weighted jets of the physical center and label about a frozen tangent cylinder -/

namespace Schauder.Analyticity

open Set Metric
open scoped ContDiff ENNReal

variable {n d : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]

/-- The affine center of the frozen cylinder in the original coordinates. -/
noncomputable def annularFrozenCenter (c : Point n) (a₀ : Vec d) (L : Vec n →L[ℝ] Vec d)
    (a : Vec d) (p : Point n) : Vec d := a₀ + L (p.2-c.2) + p.1 • a

theorem annularFrozenCenter_spineRescale (c : Point n) (a₀ : Vec d) (L : Vec n →L[ℝ] Vec d)
    (a : Vec d) (e : Point n) :
    annularFrozenCenter c a₀ L a (spineRescale c.2 c.1 e) = a₀ + c.1 • (L e.2 + e.1 • a) := by
  simp only [annularFrozenCenter,spineRescale,add_sub_cancel_left,map_smul,smul_add,smul_smul,add_assoc]

theorem contDiff_annularFrozenCenter (c : Point n) (a₀ : Vec d) (L : Vec n →L[ℝ] Vec d) (a : Vec d) :
    ContDiff ℝ ∞ (annularFrozenCenter c a₀ L a) :=
  (contDiff_const.add (L.contDiff.comp (contDiff_snd.sub contDiff_const))).add
    (contDiff_fst.smul contDiff_const)

/-- The five physical center and label estimates in the annular jet bound.
The center orders are one and two, while the label orders run from zero through two. -/
def PhysicalAnnularGaugeBounds (c : Point n) (g : Point n → Vec d × B) (a₀ : Vec d)
    (L : Vec n →L[ℝ] Vec d) (a : Vec d) (b : B) (α M : ℝ) : Prop :=
  (∀ j ≤ 1, physicalAnnularHolderNorm c.2 c.1 α (fun p : Point n =>
    p.1 ^ j • iteratedFDeriv ℝ (j+1) (fun x => (g x).1 - annularFrozenCenter c a₀ L a x) p) ≤
      ENNReal.ofReal M) ∧
  ∀ j ≤ 2, physicalAnnularHolderNorm c.2 c.1 α (fun p : Point n =>
    p.1 ^ j • iteratedFDeriv ℝ j (fun x => (g x).2-b) p) ≤ ENNReal.ofReal M

set_option cleanup.letToHave false in
/-- Decoding a normalized gauge on its physical annulus preserves all five
weighted estimates for the difference from the same affine tangent center and label. -/
theorem WeightedNormalizedSliceBounds.physicalGaugeBounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Point n} (hc : 0 < c.1)
    {g G : Point n → Vec d × B} {a₀ a : Vec d} {b : B} {L : Vec n →L[ℝ] Vec d}
    {w wK : Point n → E} {α M : ℝ}
    (h : WeightedNormalizedSliceBounds (fun e => (L e.2+e.1 • a,b)) g wK w α M)
    (hG : EqOn G (physicalAnnularGauge c a₀ g) (physicalAnnularBaseBall c))
    (hs : ContDiffOn ℝ ∞ G (physicalAnnularBaseBall c)) :
    PhysicalAnnularGaugeBounds c G a₀ L a b α (2*M) := by
  have hval (e : Point n) (he : e ∈ ball ((1,0) : Point n) (1/8)) :
      G (spineRescale c.2 c.1 e) = (a₀+c.1 • (g e).1,(g e).2) := by
    apply (hG ?_).trans (physicalAnnularGauge_spineRescale hc.ne' a₀ g e)
    rw [← image_spineRescale_unitBaseBall hc]
    exact mem_image_of_mem _ he
  constructor
  · intro j hj
    apply AnnularBaseHolderBound.physicalAnnularCenter_jet (a₀ := 0)
      (a := fun e => (g e).1-(L e.2 + e.1 • a)) hc
    · intro e he
      change _ = c.1⁻¹ • (((G (spineRescale c.2 c.1 e)).1 -
        annularFrozenCenter c a₀ L a (spineRescale c.2 c.1 e)) - 0)
      rw [hval e he,annularFrozenCenter_spineRescale,sub_zero]
      simp only [add_sub_add_left_eq_sub, ← smul_sub,smul_smul,inv_mul_cancel₀ hc.ne',one_smul]
    · exact hs.fst.sub (contDiff_annularFrozenCenter c a₀ L a).contDiffOn
    · simpa only [Nat.add_sub_cancel] using (h.2.2 (j+1) (by omega) (by omega))
  · intro j hj
    apply AnnularBaseHolderBound.physicalAnnularLabel_jet (b := fun e => (g e).2-b) hc
    · intro e he
      change _ = (G (spineRescale c.2 c.1 e)).2-b
      rw [hval e he]
    · exact hs.snd.sub contDiffOn_const
    · exact h.2.1 j hj

end Schauder.Analyticity
