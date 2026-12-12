import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyDegreeOne
import Schauder.Geometry.Link.Spectral.LinkJacobiComplete

/-!
# The weak Jacobi inverse on the degree-one complement

The compact positive-shift resolvent identifies exactly the degree-one
eigenspace. The Fredholm alternative then gives a bounded weak inverse
on its angular order-zero orthogonal complement.
-/

namespace Schauder.Analyticity

open scoped InnerProductSpace

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The degree-one eigenspace in the completed angular order-zero space. -/
noncomputable def linkDegreeOneOrderZeroSubspace (A : LinkAtlas l Γ) (k : ℕ) :
    Submodule ℝ (LinkSobolev A 0) :=
  (linkDegreeOneSubspace A k).comap (linkSobolevSubspace A 0).subtype

/-- The fixed space of the rescaled positive-shift resolvent is exactly the
degree-one eigenspace, including weak order-zero representatives. -/
theorem shiftedJacobiResolvent_smul_eq_iff_mem_linkDegreeOneSubspace
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (s : ℝ)
    (R : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0) (hsymm : R.IsSymmetric)
    (hR : ∀ (f : LinkSobolev A 0) (w : shiftedJacobiSmoothCore A hsphere s),
      ⟪R f, shiftedJacobiCoreImage A hsphere s w⟫_ℝ =
        ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ)
    (u : LinkSobolev A 0) :
    (s + ((k : ℝ) - 1)) • R u = u ↔ u ∈ linkDegreeOneOrderZeroSubspace A k := by
  let τ : ℝ := (k : ℝ) - 1
  let κ := s + τ
  let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
  let j := shiftedJacobiCoreDomain A hsphere s
  let t := shiftedJacobiCoreImage A hsphere s
  change κ • R u = u ↔ u.val ∈ linkDegreeOneSubspace A k
  have hE := coe_linkDegreeOneSubspace_eq_linkEigenJets A hsphere k
  change κ • R u = u ↔ u.val ∈ (linkDegreeOneSubspace A k : Set (LinkJetL2 A 0))
  rw [hE]
  constructor
  · intro hu
    have hWeak (w : shiftedJacobiSmoothCore A hsphere s) :
        ⟪u, t w⟫_ℝ = κ * ⟪u, L (j w)⟫_ℝ := by
      calc
        _ = ⟪κ • R u, t w⟫_ℝ := congrArg (fun x : LinkSobolev A 0 => ⟪x, t w⟫_ℝ) hu.symm
        _ = κ * ⟪R u, t w⟫_ℝ := real_inner_smul_left (R u) (t w) κ
        _ = _ := congrArg (κ * ·) (hR u w)
    obtain ⟨U, hU⟩ := A.exists_smoothNormalSection_of_locally_smoothLinkSobolev_zero hsphere u
      (A.exists_smooth_local_value_of_weak_jacobi_mode hsphere s κ u hWeak)
    have hEig := satisfies_link_eigen_equation_of_smooth_weak_jacobi_mode A hsphere s κ U
      (hU.symm ▸ hWeak)
    have hκ : κ - s = τ := by
      dsimp only [κ]
      ring
    rw [hκ] at hEig
    refine ⟨U, hEig, ?_⟩
    rw [← hU]
    exact ae_smoothLinkSobolev A hsphere U
  · rintro ⟨U, hU, hRep⟩
    have hUjet : smoothLinkSobolev A hsphere 0 U = u :=
      Subtype.ext (smoothLinkSobolev_eq_of_ae A hsphere U hRep)
    let V : SmoothNormalSection A :=
      ⟨fun θ => κ • U.val θ, fun i m => (U.property i m).const_smul κ⟩
    have hV (i : Fin A.count) (p : (A.param i).source) :
        (V.val (A.param i p.val)).val = s • (U.val (A.param i p.val)).val - linkJacobiAt A U i p := by
      change κ • (U.val (A.param i p.val)).val =
        s • (U.val (A.param i p.val)).val - linkJacobiAt A U i p
      rw [sub_eq_add_neg, hU i p, ← add_smul]
    have hVjet : smoothLinkSobolev A hsphere 0 V = κ • u := by
      rw [← hUjet]
      simpa only [zero_smul, add_zero] using
        smoothLinkSobolev_linear_combination A hsphere 0 U U V κ 0 (by intro θ; simp [V])
    let w : shiftedJacobiSmoothCore A hsphere s :=
      ⟨(smoothLinkSobolev A hsphere 1 U, smoothLinkSobolev A hsphere 0 V), U, V, hV, rfl⟩
    apply ext_inner_right ℝ
    intro f
    have h := hR f w
    change ⟪R f, smoothLinkSobolev A hsphere 0 V⟫_ℝ =
      ⟪f, L (smoothLinkSobolev A hsphere 1 U)⟫_ℝ at h
    rw [show L (smoothLinkSobolev A hsphere 1 U) = smoothLinkSobolev A hsphere 0 U from
      lowerLinkSobolevCLM_smoothLinkSobolev A hsphere _ U, hVjet, hUjet] at h
    calc
      _ = κ * ⟪R u, f⟫_ℝ := real_inner_smul_left _ _ _
      _ = κ * ⟪u, R f⟫_ℝ := congrArg (κ * ·) (hsymm u f)
      _ = κ * ⟪R f, u⟫_ℝ := congrArg (κ * ·) (real_inner_comm (R f) u)
      _ = ⟪R f, κ • u⟫_ℝ := (real_inner_smul_right _ _ _).symm
      _ = ⟪u, f⟫_ℝ := h.trans (real_inner_comm _ _)

set_option maxHeartbeats 800000 in
/-- On the angular degree-one complement there is a bounded weak right
inverse of `𝒥Γ + (k - 1) Id`, with first-order Sobolev values. The test
identity uses the smooth core of the positive shift `s Id - 𝒥Γ`. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_weakInverse (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) :
    let C := (linkDegreeOneOrderZeroSubspace A k)ᗮ
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    ∃ (s : ℝ) (W : C →L[ℝ] LinkSobolev A 1), 1 ≤ s ∧
      ∀ f : C, L (W f) ∈ C ∧
        ∀ w : shiftedJacobiSmoothCore A hsphere s,
          (s + ((k : ℝ) - 1)) *
              ⟪L (W f), L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ -
            ⟪L (W f), shiftedJacobiCoreImage A hsphere s w⟫_ℝ =
              ⟪f.val, L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ := by
  intro C L
  let K := linkDegreeOneOrderZeroSubspace A k
  let _ : CompleteSpace (LinkSobolev A 0) :=
    (isClosed_closure : IsClosed (linkSobolevSubspace A 0 : Set (LinkJetL2 A 0))).completeSpace_coe
  let completeC : CompleteSpace C := K.isClosed_orthogonal.completeSpace_coe
  let _ : NormedSpace ℝ (LinkSobolev A 0) := Submodule.normedSpace (linkSobolevSubspace A 0)
  letI normedC : NormedSpace ℝ C := Submodule.normedSpace C
  obtain ⟨s, H, R, hs, hRH, hcompact, hsymm, _, hR⟩ := exists_compact_shiftedJacobi_resolvent A hsphere
  let κ := s + ((k : ℝ) - 1)
  let T : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0 := κ • R
  have hFixed (u : LinkSobolev A 0) : T u = u ↔ u ∈ K :=
    shiftedJacobiResolvent_smul_eq_iff_mem_linkDegreeOneSubspace A hsphere k s R hsymm hR u
  have hRC (u : LinkSobolev A 0) (hu : u ∈ C) : R u ∈ C := by
    apply (K.mem_orthogonal _).2
    intro v hv
    have hvEq : κ • R v = v := (hFixed v).2 hv
    have hRv : R v ∈ K := (hFixed (R v)).1 (by
      change κ • R (R v) = R v
      rw [← map_smul R κ (R v), hvEq])
    exact (hsymm v u).symm.trans ((K.mem_orthogonal u).1 hu (R v) hRv)
  have hTC (u : LinkSobolev A 0) (hu : u ∈ C) : T u ∈ C := C.smul_mem κ (hRC u hu)
  let TC : C →L[ℝ] C := T.restrict hTC
  have hTcompact : IsCompactOperator T := hcompact.smul κ
  have hTCcompact : IsCompactOperator TC :=
    (hTcompact : IsCompactOperator T.toLinearMap).restrict hTC K.isClosed_orthogonal
  have hNoEig : ¬ Module.End.HasEigenvalue TC.toLinearMap (1 : ℝ) := by
    intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    have hEq : TC v = v := hv.apply_eq_smul.trans (one_smul ℝ v)
    have hvK : v.val ∈ K := (hFixed v.val).1 (congrArg Subtype.val hEq)
    have hinner : ⟪v.val, v.val⟫_ℝ = 0 := (K.mem_orthogonal v.val).1 v.property v.val hvK
    exact hv.2 (Subtype.ext (inner_self_eq_zero.mp hinner))
  have hFredholm := @IsCompactOperator.hasEigenvalue_or_mem_resolventSet ℝ C _ _ normedC TC 1
    completeC hTCcompact (one_ne_zero : (1 : ℝ) ≠ 0)
  have hRes := hFredholm.resolve_left hNoEig
  have hUnit : IsUnit (1 - TC) := by
    simpa only [map_one] using (spectrum.mem_resolventSet_iff.mp hRes)
  let Q : C ≃L[ℝ] C := ContinuousLinearEquiv.ofUnit hUnit.unit
  have hQ (v : C) : Q v = (1 - TC) v :=
    congrArg (fun M : C →L[ℝ] C => M v) hUnit.unit_spec
  let G : C →L[ℝ] C := -Q.symm.toContinuousLinearMap
  let W : C →L[ℝ] LinkSobolev A 1 := (H.comp C.subtypeL).comp G
  refine ⟨s, W, hs, fun f => ?_⟩
  have hG : (1 - TC) (G f) = -f := by
    calc
      _ = Q (G f) := (hQ (G f)).symm
      _ = -Q (Q.symm f) := map_neg Q (Q.symm f)
      _ = _ := congrArg Neg.neg (Q.apply_symm_apply f)
  have hEquation : κ • R (G f).val - (G f).val = f.val := by
    have h := congrArg Subtype.val hG
    change (G f).val - κ • R (G f).val = -f.val at h
    rw [← neg_sub, h, neg_neg]
  have hLower : L (W f) = R (G f).val :=
    (congrArg (fun M : LinkSobolev A 0 →L[ℝ] LinkSobolev A 0 => M (G f).val) hRH).symm
  refine ⟨hLower.symm ▸ hRC (G f).val (G f).property, fun w => ?_⟩
  · let test := L (shiftedJacobiCoreDomain A hsphere s w)
    let image := shiftedJacobiCoreImage A hsphere s w
    have hTest : ⟪L (W f), image⟫_ℝ = ⟪(G f).val, test⟫_ℝ :=
      (congrArg (fun x : LinkSobolev A 0 => ⟪x, image⟫_ℝ) hLower).trans (hR (G f).val w)
    change κ * ⟪L (W f), test⟫_ℝ - ⟪L (W f), shiftedJacobiCoreImage A hsphere s w⟫_ℝ = _
    calc
      _ = κ * ⟪R (G f).val, test⟫_ℝ - ⟪(G f).val, test⟫_ℝ :=
        congrArg₂ (· - ·) (congrArg (fun x : LinkSobolev A 0 => κ * ⟪x, test⟫_ℝ) hLower) hTest
      _ = ⟪κ • R (G f).val, test⟫_ℝ - ⟪(G f).val, test⟫_ℝ :=
        congrArg (· - ⟪(G f).val, test⟫_ℝ) (real_inner_smul_left (R (G f).val) test κ).symm
      _ = ⟪κ • R (G f).val - (G f).val, test⟫_ℝ :=
        (inner_sub_left (κ • R (G f).val) (G f).val test).symm
      _ = _ := congrArg (fun x : LinkSobolev A 0 => ⟪x, test⟫_ℝ) hEquation

end Schauder.Analyticity
