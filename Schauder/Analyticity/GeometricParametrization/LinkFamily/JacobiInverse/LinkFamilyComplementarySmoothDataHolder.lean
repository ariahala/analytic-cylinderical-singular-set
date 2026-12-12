import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementarySmoothSchauder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementarySmoothData
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderDegreeOneProjection

/-! # The uniform Hölder bound for the actual complementary inverse on smooth data -/

namespace Schauder.Analyticity

open scoped InnerProductSpace NNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

private theorem smoothLinkSobolev_zero_mem_complement_of_holder_projection_eq_zero
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (f : linkNormalHolderCurvatureSpace C α) (F : SmoothNormalSection A)
    (hproj : holderCurvatureDegreeOneL C α k f = 0)
    (hrep : ∀ j (q : C.curvatureChartCore j), (F.val (A.param (C.index j) q)).val = f.val j q) :
    smoothLinkSobolev A hsphere 0 F ∈ (linkDegreeOneOrderZeroSubspace A k)ᗮ := by
  change (linkDegreeOneSubspace A k).orthogonalProjectionOnto (holderCurvatureJetL C α f) = 0 at hproj
  rw [holderCurvatureJetL_eq_smoothLinkSobolev C hsphere f F hrep] at hproj
  have h := (Submodule.orthogonalProjectionOnto_eq_zero_iff (K := linkDegreeOneSubspace A k)).mp hproj
  refine ((linkDegreeOneOrderZeroSubspace A k).mem_orthogonal _).mpr fun e he => ?_
  have he' : e.val ∈ linkDegreeOneSubspace A k := he
  change ⟪e.val, (smoothLinkSobolev A hsphere 0 F).val⟫_ℝ = 0
  exact Submodule.inner_right_of_mem_orthogonal he' h

private theorem mul_add_le_of_lower_norm_bound {D a b z : ℝ} (hD : 0 ≤ D)
    (hz : z ≤ a * b) : D * (b + z) ≤ (D * (1 + a)) * b := by
  calc
    D * (b + z) ≤ D * (b + a * b) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hz) hD
    _ = (D * (1 + a)) * b := by rw [mul_assoc, add_mul, one_mul]

set_option maxHeartbeats 2000000 in
/-- The complementary weak inverse has uniformly bounded `C^{2,α}`
representatives on smooth data. The constant depends only on the reference
cover, exponent and shift. The Sobolev realization is that of the same inverse
that solves the weak equation for every complementary order-zero datum. -/
theorem exists_linkDegreeOneComplement_shiftedJacobi_smoothDataHolder_bound
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ)
    (hα : 0 < α) (hα₁ : α < 1) :
    let X := (linkDegreeOneOrderZeroSubspace A k)ᗮ
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    ∃ (s : ℝ) (W : X →L[ℝ] LinkSobolev A 1) (B : ℝ), 1 ≤ s ∧ 0 < B ∧
      (∀ g : X, L (W g) ∈ X ∧
        ∀ w : shiftedJacobiSmoothCore A hsphere s,
          (s + ((k : ℝ) - 1)) *
              ⟪L (W g), L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ -
            ⟪L (W g), shiftedJacobiCoreImage A hsphere s w⟫_ℝ =
              ⟪g.val, L (shiftedJacobiCoreDomain A hsphere s w)⟫_ℝ) ∧
      ∀ (f : linkNormalHolderCurvatureSpace C α) (F : SmoothNormalSection A),
        holderCurvatureDegreeOneL C α k f = 0 →
        (∀ j (q : C.curvatureChartCore j), (F.val (A.param (C.index j) q)).val = f.val j q) →
        ∃ (g : X) (U : SmoothNormalSection A),
          g.val = smoothLinkSobolev A hsphere 0 F ∧
          smoothLinkSobolev A hsphere 1 U = W g ∧
          smoothLinkSobolev A hsphere 0 U ∈ X ∧
          (∀ (i : Fin A.count) (p : (A.param i).source),
            linkJacobiAt A U i p + ((k : ℝ) - 1) • (U.val (A.param i p.val)).val =
              (F.val (A.param i p.val)).val) ∧
          ‖smoothLinkHolderHeight C hα₁.le U‖ ≤ B * ‖f‖ := by
  intro X L
  let normedH : NormedSpace ℝ (LinkSobolev A 0) := Submodule.normedSpace (linkSobolevSubspace A 0)
  let normedX : NormedSpace ℝ ↥X := Submodule.normedSpace X
  obtain ⟨s, W, hs, hW, hSolve⟩ :=
    exists_linkDegreeOneComplement_shiftedJacobi_smoothDataInverse A hsphere k
  obtain ⟨D, hD, hSchauder⟩ :=
    C.exists_norm_smoothLinkHolderHeight_le_of_shiftedJacobi hsphere ((k : ℝ) - 1) hα hα₁
  let T : ↥X →L[ℝ] LinkSobolev A 0 := L.comp W
  obtain ⟨K, hK, hT⟩ :=
    @ContinuousLinearMap.bound ℝ ℝ ↥X (LinkSobolev A 0) _ _ _ _ normedX normedH _ _ T
  let J := holderCurvatureJetL C α
  let B := D * (1 + K * ‖J‖)
  have hB : 0 < B := mul_pos hD
    (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hK.le J.opNorm_nonneg))
  refine ⟨s, W, B, hs, hB, hW, ?_⟩
  intro f F hproj hrep
  let g : X := ⟨smoothLinkSobolev A hsphere 0 F,
    smoothLinkSobolev_zero_mem_complement_of_holder_projection_eq_zero C hsphere k f F hproj hrep⟩
  obtain ⟨U, hU, hEquation⟩ := hSolve g F rfl
  have hU₀ : smoothLinkSobolev A hsphere 0 U = L (W g) := by
    calc
      _ = L (smoothLinkSobolev A hsphere 1 U) :=
        (lowerLinkSobolevCLM_smoothLinkSobolev A hsphere (Nat.zero_le 1) U).symm
      _ = _ := congrArg L hU
  have hComplement : smoothLinkSobolev A hsphere 0 U ∈ X := by
    rw [hU₀]
    exact (hW g).1
  have hgJet : ‖g‖ = ‖J f‖ := by
    change ‖(smoothLinkSobolev A hsphere 0 F).val‖ = ‖holderCurvatureJetL C α f‖
    exact congrArg (fun w : LinkJetL2 A 0 => ‖w‖)
      (holderCurvatureJetL_eq_smoothLinkSobolev C hsphere f F hrep).symm
  have hg : ‖g‖ ≤ ‖J‖ * ‖f‖ := hgJet.le.trans (J.le_opNorm f)
  have hL₂ : ‖smoothLinkSobolev A hsphere 0 U‖ ≤ (K * ‖J‖) * ‖f‖ := by
    calc
      _ = ‖T g‖ := congrArg (fun u : LinkSobolev A 0 => ‖u‖) hU₀
      _ ≤ K * ‖g‖ := hT g
      _ ≤ K * (‖J‖ * ‖f‖) := mul_le_mul_of_nonneg_left hg hK.le
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨g, U, rfl, hU, hComplement, hEquation, ?_⟩
  calc
    ‖smoothLinkHolderHeight C hα₁.le U‖ ≤ D * (‖f‖ + ‖smoothLinkSobolev A hsphere 0 U‖) :=
      hSchauder U F f hrep hEquation
    _ ≤ B * ‖f‖ := mul_add_le_of_lower_norm_bound hD.le hL₂

end

end Schauder.Analyticity
