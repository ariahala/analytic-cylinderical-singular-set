import Schauder.Basic
import TauCeti.Analysis.PDE.Ellipticity.Basic

/-! # Ellipticity and coefficient regularity in link charts -/

namespace Schauder.Analyticity

open TauCeti.PDE

variable {l : ℕ} {S : Set (Vec l)} {a : Fin l → Fin l → Vec l → ℝ}

/-- A quadratic floor and entrywise upper bounds give uniform ellipticity in the chart.
The operator norm of the bilinear form is bounded by the sum of the absolute entries. -/
theorem uniformlyEllipticOn_chartMatrix {c Λ : ℝ} (hc : 0 < c)
    (hfloor : ∀ x ∈ S, ∀ ξ : Vec l, c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, ξ i * a i j x * ξ j)
    (hentry : ∀ x ∈ S, ∀ i j, |a i j x| ≤ Λ) :
    UniformlyEllipticOn S (fun x => Matrix.of fun i j => a i j x)
      c (max c ((l : ℝ) ^ 2 * Λ)) := by
  refine ⟨hc, le_max_left _ _, fun x hx => ⟨fun ξ => ?_, fun η ξ => ?_⟩⟩
  · change c * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j => a i j x).toQuadraticForm' ξ
    simpa only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Matrix.of_apply,
      Finset.mul_sum, mul_assoc] using hfloor x hx ξ
  · let A : Matrix (Fin l) (Fin l) ℝ := fun i j => a i j x
    have hA : ‖matrixBilinearForm A‖ ≤ (l : ℝ) ^ 2 * Λ := calc
      ‖matrixBilinearForm A‖ ≤ ∑ i, ∑ j, |A i j| := norm_matrixBilinearForm_le_sum_abs A
      _ ≤ ∑ _i : Fin l, ∑ _j : Fin l, Λ :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry x hx i j
      _ = (l : ℝ) ^ 2 * Λ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
    change |dotProduct η (A.mulVec ξ)| ≤ _
    rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    exact ((matrixBilinearForm A).le_opNorm₂ η ξ).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hA.trans (le_max_right _ _)) (norm_nonneg η))
        (norm_nonneg ξ))

/-- Chart coefficients that are C¹ on a compact convex set are Lipschitz there
as bundled bilinear forms. -/
theorem exists_holderOnWith_chartMatrix (hS : Convex ℝ S) (hSc : IsCompact S)
    (ha : ∀ i j, ContDiffOn ℝ 1 (a i j) S) :
    ∃ K, HolderOnWith K 1 (fun x => matrixBilinearForm (Matrix.of fun i j => a i j x)) S := by
  choose K hK using fun i j => (ha i j).exists_lipschitzOnWith one_ne_zero hS hSc
  refine ⟨∑ i, ∑ j, K i j, holderOnWith_one.2 (LipschitzOnWith.of_dist_le_mul ?_)⟩
  intro x hx y hy
  rw [dist_eq_norm (matrixBilinearForm (Matrix.of fun i j => a i j x))
    (matrixBilinearForm (Matrix.of fun i j => a i j y)), ← matrixBilinearForm_sub]
  refine (norm_matrixBilinearForm_le_sum_abs _).trans ?_
  push_cast
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Matrix.sub_apply, ← Real.dist_eq]
  exact (hK i j).dist_le_mul x hx y hy

/-- A C¹ scalar forcing term gives a Lipschitz flux in each chart direction
on a compact convex set. -/
theorem exists_holderOnWith_chartFlux (hS : Convex ℝ S) (hSc : IsCompact S)
    {f : Vec l → ℝ} (hf : ContDiffOn ℝ 1 f S) (k : Fin l) :
    ∃ K, HolderOnWith K 1 (fun x => f x • EuclideanSpace.single k (1 : ℝ)) S := by
  have hflux : ContDiffOn ℝ 1 (fun x => f x • EuclideanSpace.single k (1 : ℝ)) S :=
    hf.smul contDiffOn_const
  obtain ⟨K, hK⟩ := hflux.exists_lipschitzOnWith one_ne_zero hS hSc
  exact ⟨K, hK.holderOnWith⟩

end Schauder.Analyticity
