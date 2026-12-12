import Mathlib.Analysis.Normed.Module.HahnBanach
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceEquation
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseVelocityEnergy

/-! # Representation of bounded smooth-section functionals in the geometric high space -/

namespace Schauder.Analyticity

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

open private jet_addScaledSection from Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonModelAngularIndex

variable {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
  (hs : ∀ θ : Γ, ‖θ.val‖ = 1) [CompactSpace Γ]

/-- A scalar functional on smooth normal sections that is linear and bounded
in the order-zero norm has a geometric high representative on smooth high tests. -/
theorem exists_geometricHighL2Representative_of_bound (k : ℕ)
    (F : SmoothNormalSection A → ℝ)
    (hlin : ∀ η ξ c, F (simonTestHeightCombination A η ξ c) = F η + c * F ξ)
    (C : ℝ) (hbound : ∀ η, |F η| ≤ C * ‖(smoothLinkSobolev A hs 0 η).val‖) :
    ∃ z ∈ simonHighL2Space A k, ∀ η : SmoothNormalSection A,
      is_high_link_section A k (smoothLinkSobolev A hs 0 η) →
      ⟪z, (smoothLinkSobolev A hs 0 η).val⟫_ℝ = F η := by
  let T (η : SmoothNormalSection A) := (smoothLinkSobolev A hs 0 η).val
  let o := SimonCompactJacobiTest.zeroSection A
  have hTo : T o = 0 := by
    change (smoothLinkSobolev A hs 0 o).val = 0
    rw [← linkContinuousJetL_eq_smoothLinkSobolev A hs o (0 : C(Γ, Vec d)) (fun _ => rfl),
      map_zero]
  have hFo : F o = 0 := by
    have h := hbound o
    change |F o| ≤ C * ‖T o‖ at h
    simpa only [hTo, norm_zero, mul_zero, abs_nonpos_iff] using h
  have hT (η ξ : SmoothNormalSection A) (c : ℝ) :
      T (simonTestHeightCombination A η ξ c) = T η + c • T ξ :=
    jet_addScaledSection A hs η ξ c
  have hcongr {η ξ : SmoothNormalSection A} (h : T η = T ξ) : F η = F ξ := by
    have h := hbound (simonTestHeightCombination A η ξ (-1))
    change |F (simonTestHeightCombination A η ξ (-1))| ≤
      C * ‖T (simonTestHeightCombination A η ξ (-1))‖ at h
    rw [hlin, hT, ‹T η = T ξ›, neg_one_smul, add_neg_cancel, norm_zero, mul_zero,
      abs_nonpos_iff, neg_one_mul, ← sub_eq_add_neg, sub_eq_zero] at h
    exact h
  let S : Submodule ℝ (LinkJetL2 A 0) :=
    { carrier := Set.range T
      zero_mem' := ⟨o, hTo⟩
      add_mem' := by
        rintro _ _ ⟨η, rfl⟩ ⟨ξ, rfl⟩
        exact ⟨simonTestHeightCombination A η ξ 1, by rw [hT, one_smul]⟩
      smul_mem' := by
        rintro c _ ⟨η, rfl⟩
        exact ⟨simonTestHeightCombination A o η c, by rw [hT, hTo, zero_add]⟩ }
  let rep (x : S) : SmoothNormalSection A := x.property.choose
  have hrep (x : S) : T (rep x) = x.val := x.property.choose_spec
  have happly (x : S) (η : SmoothNormalSection A) (he : T η = x.val) : F (rep x) = F η :=
    hcongr ((hrep x).trans he.symm)
  let f : S →ₗ[ℝ] ℝ :=
    { toFun := fun x => F (rep x)
      map_add' := by
        intro x y
        rw [happly (x + y) (simonTestHeightCombination A (rep x) (rep y) 1)
          (by rw [hT, hrep x, hrep y, one_smul]; rfl), hlin, one_mul]
      map_smul' := by
        intro c x
        rw [happly (c • x) (simonTestHeightCombination A o (rep x) c)
          (by rw [hT, hTo, hrep x, zero_add]; rfl), hlin, hFo, zero_add]
        rfl }
  have hnorm (x : S) : ‖f x‖ ≤ C * ‖x‖ := by
    change |F (rep x)| ≤ C * ‖x.val‖
    simpa only [hrep x] using (show |F (rep x)| ≤ C * ‖T (rep x)‖ from hbound (rep x))
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq S (f.mkContinuous C hnorm)
  let V := simonHighL2Space A k
  let _ : CompleteSpace V := (show IsClosed (V : Set (LinkJetL2 A 0)) from
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).inter
      (simonModelLowSpace A k).isClosed_orthogonal).completeSpace_coe
  let z := (InnerProductSpace.toDual ℝ (LinkJetL2 A 0)).symm g
  refine ⟨V.starProjection z, V.starProjection_apply_mem z, fun η hη => ?_⟩
  have htest : T η ∈ V := ⟨(smoothLinkSobolev A hs 0 η).property,
    (simonModel_high_iff_orthogonal A _).mp (by
      simpa only [is_high_link_section, lowerLinkJet_smoothLinkSobolev] using hη)⟩
  change ⟪V.starProjection z, T η⟫_ℝ = F η
  rw [V.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr htest]
  change ⟪(InnerProductSpace.toDual ℝ (LinkJetL2 A 0)).symm g, T η⟫_ℝ = _
  rw [InnerProductSpace.toDual_symm_apply]
  let x : S := ⟨T η, ⟨η, rfl⟩⟩
  exact (hg x).trans (happly x η rfl)

end
end Schauder.Analyticity
