import Schauder.Geometry.Link.Spectral.LinkOrderOneSpectralComparison
import Schauder.Geometry.Link.Spectral.LinkExceptionalLocalRellich
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear
import Schauder.Geometry.Link.Jacobi.LinkSmoothJacobiSection

/-! The smooth core pairing of the shifted Jacobi operator. -/

namespace Schauder

open MeasureTheory
open scoped InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The smooth jets of a section and of its shifted Jacobi image. -/
def shiftedJacobiSmoothCore (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) :
    Submodule ℝ (LinkSobolev A 1 × LinkSobolev A 0) where
  carrier := {w | ∃ U V : SmoothNormalSection A,
    (∀ (i : Fin A.count) (p : (A.param i).source),
      (V.val (A.param i p.val)).val = shift • (U.val (A.param i p.val)).val - linkJacobiAt A U i p) ∧
    w = (smoothLinkSobolev A hsphere 1 U, smoothLinkSobolev A hsphere 0 V)}
  zero_mem' := by
    let z : SmoothNormalSection A := ⟨fun _ => 0, fun _ _ => contDiffOn_const⟩
    have hz (s : ℕ) : smoothLinkSobolev A hsphere s z = 0 := by
      simpa only [zero_smul, add_zero] using
        smoothLinkSobolev_linear_combination A hsphere s z z z 0 0 (by simp [z])
    refine ⟨z, z, ?_, by rw [hz, hz]; rfl⟩
    intro i p
    have hJ := A.linkJacobiAt_linear_combination hsphere z z z 0 0
      (by simp [z]) i p
    simp only [zero_smul, add_zero] at hJ
    simp [z, hJ]
  add_mem' := by
    rintro _ _ ⟨U, V, hUV, rfl⟩ ⟨W, Z, hWZ, rfl⟩
    let U' : SmoothNormalSection A :=
      ⟨fun θ => U.val θ + W.val θ, fun i m => (U.property i m).add (W.property i m)⟩
    let V' : SmoothNormalSection A :=
      ⟨fun θ => V.val θ + Z.val θ, fun i m => (V.property i m).add (Z.property i m)⟩
    refine ⟨U', V', ?_, Prod.ext ?_ ?_⟩
    · intro i p
      have hJ := A.linkJacobiAt_linear_combination hsphere U W U' 1 1 (by simp [U']) i p
      simp only [one_smul] at hJ
      change (V.val (A.param i p.val)).val + (Z.val (A.param i p.val)).val = _
      rw [hUV, hWZ, hJ]
      change _ = shift • ((U.val (A.param i p.val)).val + (W.val (A.param i p.val)).val) - _
      rw [smul_add, add_sub_add_comm]
    · change _ + _ = _
      simpa only [one_smul] using
        (smoothLinkSobolev_linear_combination A hsphere 1 U W U' 1 1 (by simp [U'])).symm
    · change _ + _ = _
      simpa only [one_smul] using
        (smoothLinkSobolev_linear_combination A hsphere 0 V Z V' 1 1 (by simp [V'])).symm
  smul_mem' := by
    rintro a _ ⟨U, V, hUV, rfl⟩
    let U' : SmoothNormalSection A := ⟨fun θ => a • U.val θ, fun i m => (U.property i m).const_smul a⟩
    let V' : SmoothNormalSection A := ⟨fun θ => a • V.val θ, fun i m => (V.property i m).const_smul a⟩
    refine ⟨U', V', ?_, Prod.ext ?_ ?_⟩
    · intro i p
      have hJ := A.linkJacobiAt_linear_combination hsphere U U U' a 0 (by simp [U']) i p
      simp only [zero_smul, add_zero] at hJ
      change a • (V.val (A.param i p.val)).val = _
      rw [hUV, smul_sub, hJ]
      change _ = shift • (a • (U.val (A.param i p.val)).val) - _
      rw [smul_comm a shift]
    · change a • _ = _
      simpa only [zero_smul, add_zero] using
        (smoothLinkSobolev_linear_combination A hsphere 1 U U U' a 0 (by simp [U'])).symm
    · change a • _ = _
      simpa only [zero_smul, add_zero] using
        (smoothLinkSobolev_linear_combination A hsphere 0 V V V' a 0 (by simp [V'])).symm

variable (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)

/-- First-order data of a pair in the smooth Jacobi core. -/
def shiftedJacobiCoreDomain : shiftedJacobiSmoothCore A hsphere shift →L[ℝ] LinkSobolev A 1 :=
  (ContinuousLinearMap.fst ℝ _ _).comp (shiftedJacobiSmoothCore A hsphere shift).subtypeL

/-- Order-zero image data of a pair in the smooth Jacobi core. -/
def shiftedJacobiCoreImage : shiftedJacobiSmoothCore A hsphere shift →L[ℝ] LinkSobolev A 0 :=
  (ContinuousLinearMap.snd ℝ _ _).comp (shiftedJacobiSmoothCore A hsphere shift).subtypeL

theorem shiftedJacobiCoreDomain_apply (u : shiftedJacobiSmoothCore A hsphere shift) :
    shiftedJacobiCoreDomain A hsphere shift u = u.val.1 := rfl

theorem shiftedJacobiCoreImage_apply (u : shiftedJacobiSmoothCore A hsphere shift) :
    shiftedJacobiCoreImage A hsphere shift u = u.val.2 := rfl

theorem denseRange_shiftedJacobiCoreDomain : DenseRange (shiftedJacobiCoreDomain A hsphere shift) := by
  intro x
  apply closure_mono _ (denseRange_smoothLinkSobolev A hsphere 1 x)
  rintro _ ⟨U, rfl⟩
  obtain ⟨V, hV⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift U
  exact ⟨⟨_, U, V, hV, rfl⟩, rfl⟩

/-- The shifted Jacobi pairing against a first-order jet. -/
def shiftedJacobiCoreForm :
    shiftedJacobiSmoothCore A hsphere shift →L[ℝ] LinkSobolev A 1 →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (shiftedJacobiCoreImage A hsphere shift)
    (lowerLinkSobolevCLM A (Nat.zero_le 1))

theorem shiftedJacobiCoreForm_apply (u : shiftedJacobiSmoothCore A hsphere shift)
    (v : LinkSobolev A 1) :
    shiftedJacobiCoreForm A hsphere shift u v =
      ⟪shiftedJacobiCoreImage A hsphere shift u, lowerLinkSobolevCLM A (Nat.zero_le 1) v⟫_ℝ :=
  rfl

theorem shiftedJacobiCoreForm_symm (u v : shiftedJacobiSmoothCore A hsphere shift) :
    shiftedJacobiCoreForm A hsphere shift u (shiftedJacobiCoreDomain A hsphere shift v) =
      shiftedJacobiCoreForm A hsphere shift v (shiftedJacobiCoreDomain A hsphere shift u) := by
  obtain ⟨⟨_, _⟩, U, V, hUV, huv⟩ := u
  obtain ⟨⟨_, _⟩, W, Z, hWZ, hwz⟩ := v
  cases huv
  cases hwz
  simp only [shiftedJacobiCoreForm_apply, shiftedJacobiCoreDomain_apply, shiftedJacobiCoreImage_apply,
    lowerLinkSobolevCLM_smoothLinkSobolev]
  change ⟪(smoothLinkSobolev A hsphere 0 V).val, (smoothLinkSobolev A hsphere 0 W).val⟫_ℝ =
    ⟪(smoothLinkSobolev A hsphere 0 Z).val, (smoothLinkSobolev A hsphere 0 U).val⟫_ℝ
  rw [real_inner_comm (smoothLinkSobolev A hsphere 0 U).val (smoothLinkSobolev A hsphere 0 Z).val]
  simpa only [inner_smoothLinkSobolev_zero] using
    A.integral_inner_shiftedJacobi_eq hsphere shift U W V Z hUV hWZ

private theorem coreForm_self_eq_integral (u : shiftedJacobiSmoothCore A hsphere shift)
    (U V : SmoothNormalSection A)
    (hdom : shiftedJacobiCoreDomain A hsphere shift u = smoothLinkSobolev A hsphere 1 U)
    (himg : shiftedJacobiCoreImage A hsphere shift u = smoothLinkSobolev A hsphere 0 V) :
    shiftedJacobiCoreForm A hsphere shift u (shiftedJacobiCoreDomain A hsphere shift u) =
      ∫ θ, ⟪(U.val θ).val, (V.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  rw [shiftedJacobiCoreForm_apply, hdom, himg, lowerLinkSobolevCLM_smoothLinkSobolev]
  change ⟪(smoothLinkSobolev A hsphere 0 V).val, (smoothLinkSobolev A hsphere 0 U).val⟫_ℝ = _
  rw [real_inner_comm]
  exact inner_smoothLinkSobolev_zero A hsphere U V

/-- A sufficiently positive shift controls the first-order norm of every smooth jet. -/
theorem exists_shift_shiftedJacobiCoreForm_diagonal :
    ∃ shift : ℝ, 1 ≤ shift ∧ ∀ u : shiftedJacobiSmoothCore A hsphere shift,
      ‖shiftedJacobiCoreDomain A hsphere shift u‖ ^ 2 ≤
        shiftedJacobiCoreForm A hsphere shift u (shiftedJacobiCoreDomain A hsphere shift u) ∧
      shiftedJacobiCoreForm A hsphere shift u (shiftedJacobiCoreDomain A hsphere shift u) ≤
        shift * ‖shiftedJacobiCoreDomain A hsphere shift u‖ ^ 2 := by
  obtain ⟨s, hs, h⟩ := exists_uniform_shiftedJacobi_orderOne_energy_comparison (l := l) hsphere
  refine ⟨s, hs, ?_⟩
  intro u
  obtain ⟨U, V, hUV, huv⟩ := u.property
  have hdom : shiftedJacobiCoreDomain A hsphere s u = smoothLinkSobolev A hsphere 1 U :=
    congrArg Prod.fst huv
  have himg : shiftedJacobiCoreImage A hsphere s u = smoothLinkSobolev A hsphere 0 V :=
    congrArg Prod.snd huv
  rw [coreForm_self_eq_integral A hsphere s u U V hdom himg, hdom, norm_sq_smoothLinkSobolev]
  exact h A U V hUV

end

end Schauder
