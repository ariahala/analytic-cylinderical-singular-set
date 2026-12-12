import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Module.Normalize
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyNormalGraph

/-! # Straightening the horizontal section of Simon's tangent cylinder -/

namespace Schauder.Analyticity

open Set

noncomputable section

variable {d n : ℕ} {Γ : Set (Vec d)}

open private gramInvSqrt from Schauder.Analyticity.Foundations.ModelCone.Cylinders

/-- The transverse inverse square root block of the spine rotation. -/
def horizontalStraighteningMap (L : Vec n →L[ℝ] Vec d) : Vec d →ₗ[ℝ] Vec d :=
  (gramInvSqrt (Matrix.toEuclideanLin.symm L.toLinearMap)).toEuclideanLin

/-- The tangent cylinder reconstructed by translating the horizontal rays along
the graph of its spine tilt. -/
def horizontalSliceCylinder (L : Vec n →L[ℝ] Vec d) (Ξ : Γ → Vec d) : Set (Vec d × Vec n) :=
  {p | ∃ (θ : Γ) (r : ℝ), 0 ≤ r ∧ p.1 = L p.2 + r • Ξ θ}

/-- The straightened and radially normalized horizontal link parametrization. -/
def straightenedHorizontalDirection (L : Vec n →L[ℝ] Vec d) (Ξ : Γ → Vec d) (θ : Γ) : Vec d :=
  NormedSpace.normalize (horizontalStraighteningMap L (Ξ θ))

private theorem gramInvSqrt_sandwich (M : Matrix (Fin d) (Fin n) ℝ) :
    gramInvSqrt M * (1 + M * M.conjTranspose) * gramInvSqrt M = 1 := by
  let G := 1 + M * M.conjTranspose
  have hG : G.PosDef := Matrix.PosDef.one.add_posSemidef (Matrix.posSemidef_self_mul_conjTranspose M)
  let h := hG.isHermitian
  change h.cfc _ * G * h.cfc _ = 1
  conv_lhs => arg 1; arg 2; rw [h.spectral_theorem]
  simp only [Matrix.IsHermitian.cfc, ← map_mul, Matrix.diagonal_mul_diagonal]
  rw [← map_one (Unitary.conjStarAlgAut ℝ _ h.eigenvectorUnitary)]
  congr 1
  rw [← Matrix.diagonal_one]
  congr 1
  funext i
  have hi := hG.eigenvalues_pos i
  change (√(h.eigenvalues i))⁻¹ * h.eigenvalues i * (√(h.eigenvalues i))⁻¹ = 1
  field_simp [Real.sqrt_ne_zero'.mpr hi]
  nlinarith only [Real.sq_sqrt hi.le]

private theorem horizontalStraighteningMap_sandwich (L : Vec n →L[ℝ] Vec d) (x : Vec d) :
    let M := Matrix.toEuclideanLin.symm L.toLinearMap
    let u := horizontalStraighteningMap L x
    horizontalStraighteningMap L (u + L (M.conjTranspose.toEuclideanLin u)) = x := by
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  have h := congrArg (fun B : Matrix (Fin d) (Fin d) ℝ => (Matrix.toLpLin 2 2 B) x)
    (gramInvSqrt_sandwich M)
  simpa only [Matrix.toLpLin_mul_same, map_add, Matrix.toLpLin_one, LinearMap.comp_apply,
    LinearMap.add_apply, LinearMap.id_apply, M, Matrix.toEuclideanLin, LinearEquiv.apply_symm_apply,
    ContinuousLinearMap.coe_coe, horizontalStraighteningMap] using h

/-- The upper coordinate of the inverse spine rotation recovers the transverse
input of the forward rotation. -/
theorem horizontalStraighteningMap_spineRotation (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    let q := spineRotation L p
    horizontalStraighteningMap L (q.1 - L q.2) = p.1 := by
  let M := Matrix.toEuclideanLin.symm L.toLinearMap
  let u := horizontalStraighteningMap L p.1
  let z := (gramInvSqrt M.conjTranspose).toEuclideanLin p.2
  let w := M.conjTranspose.toEuclideanLin u
  change horizontalStraighteningMap L (u + L z - L (z - w)) = p.1
  rw [L.map_sub, show u + L z - (L z - L w) = u + L w by abel]
  exact horizontalStraighteningMap_sandwich L p.1

theorem horizontalStraighteningMap_injective (L : Vec n →L[ℝ] Vec d) :
    Function.Injective (horizontalStraighteningMap L) := by
  intro x y h
  have hx := horizontalStraighteningMap_sandwich L x
  have hy := horizontalStraighteningMap_sandwich L y
  dsimp only at hx hy
  rw [h] at hx
  exact hx.symm.trans hy

/-- Straightening the horizontal ray reconstruction of a tilted centered cylinder
recovers exactly the spherical normal graph parametrizing its transverse cone. -/
theorem range_straightenedHorizontalDirection_eq (L : Vec n →L[ℝ] Vec d) (Ξ : Γ → Vec d)
    (v : NormalSection Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hΞ : ∀ θ, Ξ θ ≠ 0)
    (hcyl : horizontalSliceCylinder L Ξ = centeredCylinder L v) :
    range (straightenedHorizontalDirection L Ξ) = range (linkDirection v) := by
  have hunit (θ : Γ) : ‖linkDirection v θ‖ = 1 := by
    simpa only [Metric.mem_sphere, dist_zero_right] using linkDirection_mem_sphere v θ (hsphere θ)
  apply Set.Subset.antisymm
  · rintro _ ⟨θ, rfl⟩
    have hmem : (Ξ θ, (0 : Vec n)) ∈ horizontalSliceCylinder L Ξ :=
      ⟨θ, 1, zero_le_one, by simp⟩
    rw [hcyl] at hmem
    obtain ⟨p, hp, heq⟩ := hmem
    have hx := horizontalStraighteningMap_spineRotation L p
    dsimp only at hx
    rw [heq] at hx
    simp only [map_zero, sub_zero] at hx
    have hne : p.1 ≠ 0 := by
      rw [← hx, ← (horizontalStraighteningMap L).map_zero]
      exact (horizontalStraighteningMap_injective L).ne (hΞ θ)
    rcases hp.1 with hz | ⟨r, ⟨_, η, rfl⟩, hr, he⟩
    · exact (hne hz).elim
    · refine ⟨η, ?_⟩
      change linkDirection v η = NormedSpace.normalize (horizontalStraighteningMap L (Ξ θ))
      rw [hx, he, NormedSpace.normalize_smul_of_pos hr, NormedSpace.normalize_eq_self_of_norm_eq_one (hunit η)]
  · rintro _ ⟨η, rfl⟩
    let p := (linkDirection v η, (0 : Vec n))
    let q := spineRotation L p
    have hp : p.1 ∈ deformedCone v :=
      Or.inr ⟨1, ⟨_, η, rfl⟩, zero_lt_one, (one_smul ℝ _).symm⟩
    have hmem : q ∈ centeredCylinder L v := ⟨p, ⟨hp, Set.mem_univ _⟩, rfl⟩
    rw [← hcyl] at hmem
    obtain ⟨θ, r, hr, he⟩ := hmem
    have hx : horizontalStraighteningMap L (q.1 - L q.2) = linkDirection v η :=
      horizontalStraighteningMap_spineRotation L p
    rw [he, add_sub_cancel_left, map_smul] at hx
    have hr' : 0 < r := by
      apply lt_of_le_of_ne hr
      rintro rfl
      have hnorm := congrArg norm hx
      simp only [zero_smul, norm_zero, hunit] at hnorm
      exact zero_ne_one hnorm
    refine ⟨θ, ?_⟩
    change NormedSpace.normalize (horizontalStraighteningMap L (Ξ θ)) = _
    rw [← NormedSpace.normalize_smul_of_pos hr' _, hx,
      NormedSpace.normalize_eq_self_of_norm_eq_one (hunit η)]

end

end Schauder.Analyticity
