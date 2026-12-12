import Schauder.Analyticity.ProjectedSystem.AreaVariation.RegularChartLinearJacobian
import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane
import Schauder.Geometry.Link.Charts.LinkMetricTrace
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-! # First variation of the regular chart Jacobian -/

namespace Schauder.Analyticity

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Operator

variable {N D : ℕ}

/-- Ambient tangential divergence is the trace of the compression to the plane. -/
theorem trace_comp_starProjection_eq_trace_compression (P : Submodule ℝ (Vec D))
    (A : PlaneMatrix D) :
    LinearMap.trace ℝ (Vec D) ((A.comp P.starProjection).toLinearMap) =
      LinearMap.trace ℝ P ((P.orthogonalProjectionOnto.comp (A.comp P.subtypeL)).toLinearMap) := by
  exact LinearMap.trace_comp_comm' P.orthogonalProjectionOnto.toLinearMap
    (A.comp P.subtypeL).toLinearMap

/-- In an orthonormal frame, the tangential divergence is the sum of the
diagonal inner products of the ambient derivative. -/
theorem trace_comp_starProjection_eq_sum_inner {ι : Type*} [Fintype ι]
    (P : Submodule ℝ (Vec D)) (A : PlaneMatrix D) (b : OrthonormalBasis ι ℝ P) :
    LinearMap.trace ℝ (Vec D) ((A.comp P.starProjection).toLinearMap) =
      ∑ i, ⟪(b i : Vec D), A (b i)⟫_ℝ := by
  rw [trace_comp_starProjection_eq_trace_compression, LinearMap.trace_eq_sum_inner _ b]
  exact Finset.sum_congr rfl fun i _ =>
    P.inner_orthogonalProjectionOnto_eq_of_mem_left (b i) (A (b i))

private theorem trace_gramInv_pairing (T : Vec N →L[ℝ] Vec D) (hi : Function.Injective T)
    (A : PlaneMatrix D) :
    let v := fun i : Fin N => T (EuclideanSpace.single i 1)
    let H : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪v i, A (v j)⟫_ℝ
    ((Matrix.gram ℝ v)⁻¹ * H).trace =
      LinearMap.trace ℝ (Vec D) ((A.comp T.range.starProjection).toLinearMap) := by
  intro v H
  let b := (EuclideanSpace.basisFun (Fin N) ℝ).toBasis.map (LinearEquiv.ofInjective T.toLinearMap hi)
  have hb (i : Fin N) : (b i : Vec D) = v i := by
    simp only [b, Module.Basis.map_apply, OrthonormalBasis.coe_toBasis,
      EuclideanSpace.basisFun_apply, LinearEquiv.ofInjective_apply, ContinuousLinearMap.coe_coe, v]
  rw [trace_comp_starProjection_eq_trace_compression, Schauder.trace_eq_sum_inverse_gram_inner b]
  change (∑ i, ∑ j, (Matrix.gram ℝ v)⁻¹ i j * H j i) = _
  have hG : (fun i j => ⟪b i, b j⟫_ℝ : Matrix (Fin N) (Fin N) ℝ) = Matrix.gram ℝ v := by
    ext i j
    change ⟪(b i : Vec D), (b j : Vec D)⟫_ℝ = _
    rw [hb, hb]
    rfl
  rw [hG]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  change H j i = ⟪b j, T.range.orthogonalProjectionOnto (A (b i))⟫_ℝ
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, hb, hb]

private theorem hasDerivAt_det_from_entries {G : ℝ → Matrix (Fin N) (Fin N) ℝ}
    {B : Matrix (Fin N) (Fin N) ℝ} {t : ℝ}
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (B i j) t) (hu : IsUnit (G t).det) :
    HasDerivAt (fun s => (G s).det) ((G t).det * ((G t)⁻¹ * B).trace) t := by
  let e : (Fin N → Fin N → ℝ) ≃L[ℝ] Matrix (Fin N) (Fin N) ℝ := Matrix.ofContinuousLinearEquiv ℝ
  have he : HasDerivAt (fun s i j => G s i j) (fun i j => B i j) t :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr (hG i)
  have hm : HasDerivAt G B t := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t he
  exact (Matrix.hasFDerivAt_det hu).comp_hasDerivAt t hm

/-- Composing the source frame with an infinitesimal ambient perturbation
differentiates its Gram Jacobian by its tangential divergence. -/
theorem hasDerivAt_regularChartJacobian_ambient (T : Vec N →L[ℝ] Vec D)
    (hi : Function.Injective T) (A : PlaneMatrix D) :
    HasDerivAt (fun t : ℝ => regularChartJacobian (((1 : PlaneMatrix D) + t • A).comp T))
      (regularChartJacobian T * LinearMap.trace ℝ (Vec D) ((A.comp T.range.starProjection).toLinearMap)) 0 := by
  let v (i : Fin N) := T (EuclideanSpace.single i 1)
  let w (t : ℝ) (i : Fin N) := v i + t • A (v i)
  let G (t : ℝ) := Matrix.gram ℝ (w t)
  let g := Matrix.gram ℝ v
  let H : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪v i, A (v j)⟫_ℝ
  let Z := LinearMap.trace ℝ (Vec D) ((A.comp T.range.starProjection).toLinearMap)
  have hw₀ (i) : w 0 i = v i := by simp [w]
  have hG₀ : G 0 = g := by simp [G, g, w]
  have hpos : 0 < g.det := Real.sqrt_pos.mp (regularChartJacobian_pos T hi)
  have hsym : g.IsSymm := by
    ext i j
    change ⟪v j, v i⟫_ℝ = ⟪v i, v j⟫_ℝ
    apply real_inner_comm
  have hw (i) : HasDerivAt (fun t => w t i) (A (v i)) 0 := by
    simpa [w] using (hasDerivAt_id (0 : ℝ)).smul_const (A (v i)) |>.const_add (v i)
  have hG (i j) : HasDerivAt (fun t => G t i j) ((Hᵀ + H) i j) 0 := by
    have h := (hw i).inner ℝ (hw j)
    change HasDerivAt (fun t => ⟪w t i,w t j⟫_ℝ) _ 0
    convert h using 1
    simp only [hw₀]
    change ⟪v j,A (v i)⟫_ℝ + ⟪v i,A (v j)⟫_ℝ =
      ⟪v i,A (v j)⟫_ℝ + ⟪A (v i),v j⟫_ℝ
    rw [add_comm, real_inner_comm (A (v i)) (v j)]
  have htr : (g⁻¹ * (Hᵀ + H)).trace = 2*Z := by
    have hmul : (g⁻¹ * Hᵀ).trace = (g⁻¹ * H).trace := by
      rw [← Matrix.trace_transpose (g⁻¹ * Hᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
        hsym.inv.eq, Matrix.trace_mul_comm]
    rw [Matrix.mul_add, Matrix.trace_add, hmul, ← two_mul]
    exact congrArg (2 * ·) (trace_gramInv_pairing T hi A)
  have hd := hasDerivAt_det_from_entries hG (hG₀ ▸ hpos.ne'.isUnit)
  rw [hG₀, htr] at hd
  have hs := hd.sqrt (hG₀ ▸ hpos.ne')
  change HasDerivAt (fun t => Real.sqrt (G t).det) (Real.sqrt g.det * Z) 0
  convert hs using 1
  rw [hG₀]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hpos)]
  rw [Real.sq_sqrt hpos.le, mul_comm]

/-- The pointwise chart area density under an ambient deformation has derivative
equal to the area density times the ambient divergence appearing in stationarity. -/
theorem hasDerivAt_regularChartJacobian_chartVariation {S : Set (Vec D)}
    (e : OpenPartialHomeomorph (Vec N) S) {p : Vec N} (hp : p ∈ e.source)
    (hf : ContDiffAt ℝ 1 (fun a => (e a).val) p)
    (hi : Function.Injective (fderiv ℝ (fun a => (e a).val) p))
    (X : Vec D → Vec D) (hX : DifferentiableAt ℝ X (e p).val) :
    let f := fun a => (e a).val
    HasDerivAt (fun t : ℝ => regularChartJacobian
      (fderiv ℝ (fun a => f a + t • X (f a)) p))
      (regularChartJacobian (fderiv ℝ f p) *
        LinearMap.trace ℝ (Vec D)
          (((fderiv ℝ X (f p)).comp (tangentProjection S (f p))).toLinearMap)) 0 := by
  intro f
  let T := fderiv ℝ f p
  let A := fderiv ℝ X (f p)
  have hTan : tangentProjection S (f p) = T.range.starProjection :=
    tangentProjection_eq_chartFDeriv_starProjection e hp hf hi
  have hDf : HasFDerivAt f T p := (hf.differentiableAt one_ne_zero).hasFDerivAt
  have hAX : HasFDerivAt (fun a => X (f a)) (A.comp T) p := hX.hasFDerivAt.comp p hDf
  have hT (t : ℝ) : fderiv ℝ (fun a => f a + t • X (f a)) p =
      ((1 : PlaneMatrix D) + t • A).comp T := by
    exact (hDf.add (hAX.const_smul t)).fderiv
  simp only [hT, hTan]
  exact hasDerivAt_regularChartJacobian_ambient T hi A

end Schauder.Analyticity
