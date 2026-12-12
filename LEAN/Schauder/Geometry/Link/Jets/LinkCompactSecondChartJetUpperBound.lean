import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkCompactProjectionDerivativeBounds
import Schauder.Geometry.Link.Charts.LinkChartChristoffelSmooth

namespace Schauder

open scoped BigOperators ContDiff

noncomputable section

local instance {l d : ℕ} :
    NormedAddCommGroup (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

local instance {l d : ℕ} :
    NormedSpace ℝ (Vec l →L[ℝ] Vec d →L[ℝ] Vec d) :=
  inferInstance

variable {l d : ℕ} {Γ : Set (Vec d)}

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- On a compact chart piece, ordinary ambient derivatives control each second covariant coordinate component. -/
theorem LinkAtlas.exists_norm_linkChartJet_two_le_ambient_on_compact
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (K : Set (Vec l)) (hK : IsCompact K)
    (hKs : K ⊆ (A.param i).source) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (u : SmoothNormalSection A) (p : Vec l),
      p ∈ K → ∀ a : Fin 2 → Fin l,
        let U : Vec l → Vec d := fun q => (u.val ((A.param i) q)).val
        ‖linkChartJet (A.param i) u.val 2 p a‖ ≤
          C * (‖fderiv ℝ (fderiv ℝ U) p‖ + ‖fderiv ℝ U p‖) := by
  classical
  let x := A.param i
  let P (q : Vec l) : Vec d →L[ℝ] Vec d :=
    (sphericalNormalFiber Γ (x q)).starProjection
  let e (j : Fin l) : Vec l := EuclideanSpace.single j 1
  have he (j : Fin l) : ‖e j‖ = 1 := by
    simpa only [e, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin l) ℝ).orthonormal.norm_eq_one j
  have hP : ContDiffOn ℝ 2 P x.source := fun q hq =>
    (A.contDiffAt_sphericalNormalProjection hsphere hq 2).contDiffWithinAt
  obtain ⟨B, hB, hPB⟩ :=
    exists_bound_projection_fderiv_fderiv_on_compact x.open_source hK hKs P hP
  have hcontract (q : Vec l) (v : Vec d) : ‖P q v‖ ≤ ‖v‖ := by
    let S := sphericalNormalFiber Γ (x q)
    change ‖S.starProjection v‖ ≤ ‖v‖
    first
    | exact S.norm_starProjection_apply_le v
    | exact S.norm_starProjection_le v
    | rw [← Submodule.coe_orthogonalProjectionOnto_apply]
      change ‖S.orthogonalProjectionOnto v‖ ≤ ‖v‖
      first
      | exact S.norm_orthogonalProjectionOnto_apply_le v
      | exact S.norm_orthogonalProjectionOnto_le v
      | calc
          _ ≤ ‖S.orthogonalProjectionOnto‖ * ‖v‖ :=
            S.orthogonalProjectionOnto.le_opNorm v
          _ ≤ 1 * ‖v‖ := by
            apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
            first
            | exact S.norm_orthogonalProjectionOnto_le
            | exact S.norm_orthogonalProjectionOnto_le_one
          _ = _ := one_mul _

  -- Bound each coefficient on K, then use one common bound for every slot.
  have hcoeff (j : Fin l × Fin l × Fin l) :
      ∃ c : ℝ, 0 ≤ c ∧ ∀ q ∈ K,
        ‖linkChristoffel x q j.1 j.2.1 j.2.2‖ ≤ c := by
    let g (q : Vec l) : ℝ := ‖linkChristoffel x q j.1 j.2.1 j.2.2‖
    have hg : ContinuousOn g K :=
      ((A.contDiffOn_linkChristoffel i j.1 j.2.1 j.2.2 0).continuousOn.norm).mono hKs
    obtain ⟨b, hb⟩ := (hK.image_of_continuousOn hg).bddAbove
    refine ⟨max b 0, le_max_right _ _, ?_⟩
    intro q hq
    exact (hb (show g q ∈ g '' K from ⟨q, hq, rfl⟩)).trans (le_max_left _ _)
  choose c hc hcb using hcoeff
  let G : ℝ := ∑ j : Fin l × Fin l × Fin l, c j
  have hG : 0 ≤ G := Finset.sum_nonneg fun j _ => hc j
  have hΓ (q : Vec l) (hq : q ∈ K) (r s t : Fin l) :
      ‖linkChristoffel x q r s t‖ ≤ G :=
    (hcb (r, s, t) q hq).trans
      (Finset.single_le_sum (fun j _ => hc j) (Finset.mem_univ (r, s, t)))
  let M : ℝ := B + (l : ℝ) * G
  have hM : 0 ≤ M := add_nonneg hB (mul_nonneg (Nat.cast_nonneg _) hG)
  refine ⟨1 + M, add_nonneg zero_le_one hM, ?_⟩

  intro u p hp a
  let U (q : Vec l) : Vec d := (u.val (x q)).val
  let V (j : Fin l) (q : Vec l) : Vec d := fderiv ℝ U q (e j)
  let D : ℝ := ‖fderiv ℝ U p‖
  let H : ℝ := ‖fderiv ℝ (fderiv ℝ U) p‖
  change ‖linkChartJet x u.val 2 p a‖ ≤ (1 + M) * (H + D)
  have hpSource := x.open_source.mem_nhds (hKs hp)
  have hU : ContDiffOn ℝ 2 U x.source := u.property i 2
  have hDU : ContDiffAt ℝ 1 (fderiv ℝ U) p :=
    (hU.contDiffAt hpSource).fderiv_right (by decide)
  have hDUd := hDU.differentiableAt (by norm_num)
  have hPd := (hP.contDiffAt hpSource).differentiableAt (by norm_num)
  have hDP : ‖fderiv ℝ P p‖ ≤ B :=
    (le_add_of_nonneg_right (norm_nonneg (fderiv ℝ (fderiv ℝ P) p))).trans (hPB p hp)
  have hV (s : Fin l) :
      HasFDerivAt (V s) ((ContinuousLinearMap.apply ℝ (Vec d) (e s)).comp
        (fderiv ℝ (fderiv ℝ U) p)) p := by
    let L := ContinuousLinearMap.apply ℝ (Vec d) (e s)
    have hL : HasFDerivAt L L (fderiv ℝ U p) := L.hasFDerivAt
    exact hL.comp p hDUd.hasFDerivAt
  have hproduct (r s : Fin l) :
      chartPartial r (fun q => P q (V s q)) p =
        fderiv ℝ P p (e r) (V s p) +
          P p (fderiv ℝ (fderiv ℝ U) p (e r) (e s)) := by
    have h := congrArg (fun L : Vec l →L[ℝ] Vec d => L (e r))
      (hPd.hasFDerivAt.clm_apply (hV s)).fderiv
    first
    | exact h
    | exact h.trans (add_comm _ _)
  have hjet :
      linkChartJet x u.val 2 p a =
        P p (chartPartial (a 0) (fun q => P q (V (a 1) q)) p) -
          ∑ j : Fin l, linkChristoffel x p (a 0) (a 1) j •
            linkChartJet x u.val 1 p (fun _ => j) := by
    rw [linkChartJet_two_eq]
    simp only [linkChartJet_one_eq] <;> rfl

  have hpartial (j : Fin l) : ‖V j p‖ ≤ D := by
    calc
      _ ≤ D * ‖e j‖ := (fderiv ℝ U p).le_opNorm _
      _ = D := by rw [he, mul_one]
  have hsecond (r s : Fin l) : ‖fderiv ℝ (fderiv ℝ U) p (e r) (e s)‖ ≤ H := by
    calc
      _ ≤ ‖fderiv ℝ (fderiv ℝ U) p (e r)‖ * ‖e s‖ :=
        (fderiv ℝ (fderiv ℝ U) p (e r)).le_opNorm _
      _ = ‖fderiv ℝ (fderiv ℝ U) p (e r)‖ := by rw [he, mul_one]
      _ ≤ H * ‖e r‖ := (fderiv ℝ (fderiv ℝ U) p).le_opNorm _
      _ = H := by rw [he, mul_one]
  have hprojectionTerm (r s : Fin l) : ‖fderiv ℝ P p (e r) (V s p)‖ ≤ B * D := by
    have hr : ‖fderiv ℝ P p (e r)‖ ≤ B := by
      calc
        _ ≤ ‖fderiv ℝ P p‖ * ‖e r‖ := (fderiv ℝ P p).le_opNorm _
        _ = ‖fderiv ℝ P p‖ := by rw [he, mul_one]
        _ ≤ B := hDP
    exact ((fderiv ℝ P p (e r)).le_opNorm (V s p)).trans
      (mul_le_mul hr (hpartial s) (norm_nonneg _) hB)
  have hprojected (r s : Fin l) :
      ‖P p (chartPartial r (fun q => P q (V s q)) p)‖ ≤ B * D + H := by
    refine (hcontract p _).trans ?_
    rw [hproduct r s]
    exact (norm_add_le _ _).trans
      (add_le_add (hprojectionTerm r s) ((hcontract p _).trans (hsecond r s)))
  have hfirst (j : Fin l) : ‖linkChartJet x u.val 1 p (fun _ => j)‖ ≤ D := by
    rw [linkChartJet_one_eq]
    exact (hcontract p (V j p)).trans (hpartial j)
  have hcorrection :
      ‖∑ j : Fin l, linkChristoffel x p (a 0) (a 1) j •
        linkChartJet x u.val 1 p (fun _ => j)‖ ≤ (l : ℝ) * G * D := by
    calc
      _ ≤ ∑ j : Fin l, ‖linkChristoffel x p (a 0) (a 1) j •
          linkChartJet x u.val 1 p (fun _ => j)‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin l, G * D := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        exact mul_le_mul (hΓ p hp (a 0) (a 1) j) (hfirst j) (norm_nonneg _) hG
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]
  rw [hjet]
  calc
    _ ≤ _ := norm_sub_le _ _
    _ ≤ (B * D + H) + (l : ℝ) * G * D :=
      add_le_add (hprojected (a 0) (a 1)) hcorrection
    _ = H + M * D := by dsimp only [M]; ring
    _ ≤ (H + M * D) + (D + M * H) := by
      have hD_nonneg : 0 ≤ D := norm_nonneg (fderiv ℝ U p)
      have hH_nonneg : 0 ≤ H := norm_nonneg (fderiv ℝ (fderiv ℝ U) p)
      exact le_add_of_nonneg_right (add_nonneg hD_nonneg (mul_nonneg hM hH_nonneg))
    _ = (1 + M) * (H + D) := by ring

end

end Schauder
