import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonAtlas

/-! # Angular derivatives at two different solved trials -/

namespace Schauder.Analyticity

open Metric Set ContinuousLinearMap
open scoped ContDiff
open private affine_restriction_jet from Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.NonlinearSliceGaugeComparisonAtlas

variable {B Y : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] {d l n : ℕ}

private def angularInclusion : Vec l →L[ℝ] UnitAnnulusSliceParameters B l d n :=
  (0 : Vec l →L[ℝ] Vec d).prod (((0 : Vec l →L[ℝ] B).prod (.id ℝ (Vec l))).prod 0)

private theorem angular_jet_at_trial (f : UnitAnnulusSliceParameters B l d n → Y)
    (t : Vec d × B) (p : Vec l) (e : Point n) (m : ℕ)
    (hf : ContDiffAt ℝ ∞ f (t.1, (t.2,p), e)) :
    iteratedFDeriv ℝ m (fun q => f (t.1, (t.2,q), e)) p =
      (iteratedFDeriv ℝ m f (t.1, (t.2,p), e)).compContinuousLinearMap
        (fun _ => angularInclusion) := by
  let b : UnitAnnulusSliceParameters B l d n := (t.1,(t.2,0),e)
  have h (q : Vec l) : b + angularInclusion q = (t.1,(t.2,q),e) := by
    simp [b, angularInclusion]
  simpa only [h] using affine_restriction_jet angularInclusion f b p m ((h p).symm ▸ hf)

/-- For a fixed physical base point, angular differentiation restricts the
full jet to angular directions. Changing the trial costs its displacement
times a single higher derivative of the reference field. -/
theorem norm_angularJet_sub_at_trials_le
    (f₀ f₁ : UnitAnnulusSliceParameters B l d n → Y) (p : Vec l) (e : Point n)
    (t₀ t₁ : Vec d × B) (m : ℕ) (R M D : ℝ) (ht₀ : ‖t₀‖ ≤ R) (ht₁ : ‖t₁‖ ≤ R)
    (hs₀ : ∀ t : Vec d × B, ‖t‖ ≤ R → ContDiffAt ℝ ∞ f₀ (t.1,(t.2,p),e))
    (hs₁ : ContDiffAt ℝ ∞ f₁ (t₁.1,(t₁.2,p),e))
    (h₀ : ∀ t : Vec d × B, ‖t‖ ≤ R → ‖iteratedFDeriv ℝ (m+1) f₀ (t.1,(t.2,p),e)‖ ≤ M)
    (hδ : ‖iteratedFDeriv ℝ m (f₁-f₀) (t₁.1,(t₁.2,p),e)‖ ≤ D) :
    ‖iteratedFDeriv ℝ m (fun q => f₁ (t₁.1,(t₁.2,q),e) - f₀ (t₀.1,(t₀.2,q),e)) p‖
      ≤ D + M * ‖t₁-t₀‖ := by
  let x (t : Vec d × B) : UnitAnnulusSliceParameters B l d n := (t.1,(t.2,p),e)
  let S : Set (UnitAnnulusSliceParameters B l d n) :=
    closedBall 0 R ×ˢ ((closedBall 0 R ×ˢ {p}) ×ˢ {e})
  have hS : Convex ℝ S :=
    (convex_closedBall _ _).prod (((convex_closedBall _ _).prod (convex_singleton _)).prod (convex_singleton _))
  have hmem (t : Vec d × B) (ht : ‖t‖ ≤ R) : x t ∈ S :=
    ⟨mem_closedBall_zero_iff.mpr ((norm_fst_le t).trans ht),
     ⟨mem_closedBall_zero_iff.mpr ((norm_snd_le t).trans ht), rfl⟩, rfl⟩
  have hpiece (z : UnitAnnulusSliceParameters B l d n) (hz : z ∈ S) :
      ContDiffAt ℝ ∞ f₀ z ∧ ‖iteratedFDeriv ℝ (m+1) f₀ z‖ ≤ M := by
    rcases z with ⟨a, ⟨b, q⟩, y⟩
    rcases hz with ⟨ha, ⟨hb, hq⟩, hy⟩
    change q = p at hq
    change y = e at hy
    subst q
    subst y
    have ht : ‖(a,b)‖ ≤ R := max_le (mem_closedBall_zero_iff.mp ha) (mem_closedBall_zero_iff.mp hb)
    exact ⟨hs₀ (a,b) ht, h₀ (a,b) ht⟩
  let J := iteratedFDeriv ℝ m f₀
  have hdiff := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := J)
    (fun z hz => ((hpiece z hz).1.of_le (show ((m+1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
      (Nat.cast_lt.mpr (Nat.lt_succ_self m)))
    (fun z hz => by rw [show fderiv ℝ J z = fderiv ℝ (iteratedFDeriv ℝ m f₀) z from rfl,
                           norm_fderiv_iteratedFDeriv]; exact (hpiece z hz).2)
    hS (hmem t₀ ht₀) (hmem t₁ ht₁)
  have hdist : ‖x t₁ - x t₀‖ = ‖t₁-t₀‖ := by
    simp [x, Prod.norm_def]
  rw [hdist] at hdiff
  let J₁ := iteratedFDeriv ℝ m f₁ (x t₁)
  have hsame : ‖J₁ - J (x t₁)‖ ≤ D := by
    rwa [iteratedFDeriv_sub_apply (hs₁.of_le (by simp)) ((hs₀ t₁ ht₁).of_le (by simp))] at hδ
  have hjet : ‖J₁ - J (x t₀)‖ ≤ D + M * ‖t₁-t₀‖ :=
    (norm_sub_le_norm_sub_add_norm_sub J₁ (J (x t₁)) (J (x t₀))).trans (add_le_add hsame hdiff)
  have hs (t : Vec d × B) : ContDiff ℝ ∞ (fun q : Vec l => (t.1,(t.2,q),e)) :=
    contDiff_const.prodMk ((contDiff_const.prodMk contDiff_id).prodMk contDiff_const)
  have hf₁ : ContDiffAt ℝ m (fun q => f₁ (t₁.1,(t₁.2,q),e)) p :=
    (hs₁.comp p (hs t₁).contDiffAt).of_le (by simp)
  have hf₀ : ContDiffAt ℝ m (fun q => f₀ (t₀.1,(t₀.2,q),e)) p :=
    ((hs₀ t₀ ht₀).comp p (hs t₀).contDiffAt).of_le (by simp)
  rw [fun_iteratedFDeriv_sub_apply hf₁ hf₀,
    angular_jet_at_trial f₁ t₁ p e m hs₁, angular_jet_at_trial f₀ t₀ p e m (hs₀ t₀ ht₀)]
  let I : Vec l →L[ℝ] UnitAnnulusSliceParameters B l d n := angularInclusion
  have hI : ‖I‖ ≤ 1 := by
    apply opNorm_le_bound _ zero_le_one
    intro q
    change ‖((0 : Vec d),((0 : B),q),(0 : Point n))‖ ≤ 1 * ‖q‖
    simp [Prod.norm_def]
  have hsub : J₁.compContinuousLinearMap (fun _ => I) - (J (x t₀)).compContinuousLinearMap (fun _ => I) =
      (J₁-J (x t₀)).compContinuousLinearMap (fun _ => I) := by ext1 v; rfl
  change ‖J₁.compContinuousLinearMap _ - (J (x t₀)).compContinuousLinearMap _‖ ≤ _
  rw [hsub]
  apply ((J₁-J (x t₀)).norm_compContinuousLinearMap_le (fun _ => I)).trans
  apply (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hjet
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using pow_le_one₀ (norm_nonneg I) hI (n := m)

end Schauder.Analyticity
