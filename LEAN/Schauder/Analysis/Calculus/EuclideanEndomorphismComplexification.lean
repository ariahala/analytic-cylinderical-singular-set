import Schauder.Basic

namespace Schauder

open scoped ContDiff

noncomputable section

abbrev ComplexVec (d : ℕ) := EuclideanSpace ℂ (Fin d)

/-- Coordinatewise inclusion of the real Euclidean space into its complexification. -/
def euclideanOfReal {d : ℕ} (v : Vec d) : ComplexVec d :=
  WithLp.toLp 2 (fun i : Fin d => (v i : ℂ))

/-- The real Euclidean inclusion preserves the norm. -/
def euclideanOfRealLinearIsometry (d : ℕ) : Vec d →ₗᵢ[ℝ] ComplexVec d where
  toFun := euclideanOfReal
  map_add' v w := by
    ext i
    exact Complex.ofReal_add (v i) (w i)
  map_smul' c v := by
    ext i
    change ((c * v i : ℝ) : ℂ) = c • (v i : ℂ)
    rw [Complex.ofReal_mul, Complex.real_smul]
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    change Real.sqrt (∑ i : Fin d, ‖(v i : ℂ)‖ ^ 2) =
      Real.sqrt (∑ i : Fin d, ‖v i‖ ^ 2)
    simp only [Complex.norm_real]

/-- The real Euclidean inclusion as a continuous real-linear map. -/
def euclideanOfRealCLM (d : ℕ) : Vec d →L[ℝ] ComplexVec d :=
  (euclideanOfRealLinearIsometry d).toContinuousLinearMap

@[simp]
theorem euclideanOfRealCLM_apply {d : ℕ} (v : Vec d) :
    euclideanOfRealCLM d v = euclideanOfReal v := rfl

@[simp]
theorem norm_euclideanOfReal {d : ℕ} (v : Vec d) :
    ‖euclideanOfReal v‖ = ‖v‖ :=
  (euclideanOfRealLinearIsometry d).norm_map v

private def realMatrixToComplex (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ where
  toFun M := M.map Complex.ofRealHom
  map_add' M N := by ext i j; simp
  map_smul' c M := by ext i j; simp [Complex.real_smul]

private def euclideanEndomorphismComplexificationLinear (d : ℕ) :
    (Vec d →L[ℝ] Vec d) →ₗ[ℝ] (ComplexVec d →L[ℂ] ComplexVec d) :=
  ((((LinearMap.toContinuousLinearMap (𝕜 := ℂ)).toLinearMap.comp
    (Matrix.toEuclideanLin (𝕜 := ℂ)).toLinearMap).restrictScalars ℝ).comp
    (realMatrixToComplex d)).comp
    ((Matrix.toEuclideanLin (𝕜 := ℝ)).symm.toLinearMap.comp
      (ContinuousLinearMap.coeLM ℝ))

/-- Complex-linear extension of a real Euclidean endomorphism, continuous and real-linear
as a function of that endomorphism. -/
def euclideanEndomorphismComplexification (d : ℕ) :
    (Vec d →L[ℝ] Vec d) →L[ℝ] (ComplexVec d →L[ℂ] ComplexVec d) :=
  (euclideanEndomorphismComplexificationLinear d).toContinuousLinearMap

theorem euclideanEndomorphismComplexification_apply_ofReal {d : ℕ}
    (A : Vec d →L[ℝ] Vec d) (v : Vec d) :
    euclideanEndomorphismComplexification d A (euclideanOfReal v) =
      euclideanOfReal (A v) := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm A.toLinearMap
  have hM : Matrix.toEuclideanLin M = A.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply A.toLinearMap
  ext i
  change ((Matrix.toEuclideanLin (M.map Complex.ofRealHom)) (euclideanOfReal v)) i =
    ((A v) i : ℂ)
  rw [Matrix.toLpLin_apply]
  change ((M.map Complex.ofRealHom).mulVec (Complex.ofRealHom ∘ WithLp.ofLp v)) i =
    Complex.ofRealHom ((A v) i)
  rw [← RingHom.map_mulVec]
  congr 1
  rw [← show Matrix.toEuclideanLin M v = A v from congrArg (fun f => f v) hM]
  rfl

/-- Real smooth dependence of an endomorphism is preserved by complexification. -/
theorem _root_.ContDiffOn.euclideanEndomorphismComplexification {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {d : ℕ} {n : ℕ∞ω} {s : Set X} {A : X → Vec d →L[ℝ] Vec d}
    (hA : ContDiffOn ℝ n A s) :
    ContDiffOn ℝ n (fun x => euclideanEndomorphismComplexification d (A x)) s := by
  have h := ContinuousLinearMap.contDiff
    (𝕜 := ℝ) (E := Vec d →L[ℝ] Vec d) (F := ComplexVec d →L[ℂ] ComplexVec d)
    (n := n) (Schauder.euclideanEndomorphismComplexification d)
  exact h.comp_contDiffOn hA

end

end Schauder
