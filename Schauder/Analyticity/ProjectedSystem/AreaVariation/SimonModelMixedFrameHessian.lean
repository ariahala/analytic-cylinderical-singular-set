import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighFrameBlocks
import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyMetricVariation
import Schauder.Geometry.Link.Jacobi.LinkTranslationCodazziTrace

/-! # Mixed base and angular terms in the relative Gram Hessian -/

namespace Schauder.Analyticity

open scoped InnerProductSpace

open private relativeFrameHessian_fintype from Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelHighFrameBlocks

/-- A trace-free angular strain with speeds orthogonal to the base frame has
zero mixed area Hessian with every base-column variation. The base speeds
may have radial and angular tangential components. -/
theorem deriv_deriv_relativeArea_baseAngular_add {m l D : ℕ}
    (F : Fin m ⊕ Fin l → Vec D) (b : Fin m → Vec D) (a : Fin l → Vec D)
    (hbase : Matrix.gram ℝ (fun j => F (.inl j)) = 1)
    (hcross : ∀ j k, ⟪F (.inl j),F (.inr k)⟫_ℝ = 0)
    (horth : ∀ j k, ⟪F (.inl j),a k⟫_ℝ = 0)
    (hreg : 0 < (Matrix.gram ℝ (fun j => F (.inr j))).det)
    (htrace : ((Matrix.gram ℝ (fun j => F (.inr j)))⁻¹ *
      Matrix.of (fun i j => ⟪F (.inr i),a j⟫_ℝ + ⟪a i,F (.inr j)⟫_ℝ)).trace = 0) :
    let area (H : Fin m ⊕ Fin l → Vec D) (t : ℝ) :=
      Real.sqrt (Matrix.gram ℝ (fun j => F j+t • H j)).det / Real.sqrt (Matrix.gram ℝ F).det
    deriv (deriv (area (Sum.elim b a))) 0 =
      deriv (deriv (area (Sum.elim b 0))) 0 + deriv (deriv (area (Sum.elim 0 a))) 0 := by
  intro area
  let g := Matrix.gram ℝ (fun j => F (.inr j))
  let G := Matrix.gram ℝ F
  have hG : G = Matrix.fromBlocks 1 0 0 g := by
    ext (j|j) (k|k)
    · exact congrFun (congrFun hbase j) k
    · exact hcross j k
    · exact (real_inner_comm _ _).trans (hcross k j)
    · rfl
  have hinv : G⁻¹ = Matrix.fromBlocks 1 0 0 g⁻¹ := by
    rw [hG, Matrix.inv_fromBlocks_zero₂₁_of_isUnit_iff]
    · simp
    · exact iff_of_true isUnit_one (g.isUnit_iff_isUnit_det.mpr hreg.ne'.isUnit)
  have hdet : 0 < G.det := by simpa only [hG,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,one_mul] using hreg
  let K (H : Fin m ⊕ Fin l → Vec D) : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
    fun j k => ⟪F j,H k⟫_ℝ + ⟪H j,F k⟫_ℝ
  let Q := fun H : Fin m ⊕ Fin l → Vec D => Matrix.gram ℝ H
  let X := Sum.elim b a
  let Y : Fin m ⊕ Fin l → Vec D := Sum.elim b 0
  let Z : Fin m ⊕ Fin l → Vec D := Sum.elim 0 a
  let R := (K X).toBlocks₁₁
  let C := (K X).toBlocks₁₂
  let E := (K X).toBlocks₂₁
  let S := (K X).toBlocks₂₂
  have horth' (i j) : ⟪a i,F (.inl j)⟫_ℝ = 0 := (real_inner_comm _ _).trans (horth j i)
  have hY : K Y = Matrix.fromBlocks R C E 0 := by
    ext (j|j) (k|k) <;>
      simp [K,Y,R,C,E,X,Matrix.toBlocks₁₁,Matrix.toBlocks₁₂,Matrix.toBlocks₂₁,horth,horth']
  have hZ : K Z = Matrix.fromBlocks 0 0 0 S := by
    ext (j|j) (k|k) <;> simp [K,Z,S,X,Matrix.toBlocks₂₂,horth,horth']
  have hX : K X = Matrix.fromBlocks R C E S := (Matrix.fromBlocks_toBlocks _).symm
  have htr (M : Matrix (Fin m) (Fin m) ℝ) (N : Matrix (Fin m) (Fin l) ℝ)
      (P : Matrix (Fin l) (Fin m) ℝ) (T : Matrix (Fin l) (Fin l) ℝ) :
      (Matrix.fromBlocks M N P T).trace = M.trace+T.trace := Fintype.sum_sum_type _
  have hspeed (H : Fin m ⊕ Fin l → Vec D) :
      (G⁻¹ * Q H).trace = (Q H).toBlocks₁₁.trace + (g⁻¹ * (Q H).toBlocks₂₂).trace := by
    conv_lhs => rw [hinv,← Matrix.fromBlocks_toBlocks (Q H),Matrix.fromBlocks_multiply,htr]
    simp
  have hQY : (Q Y).toBlocks₂₂ = 0 := by ext i j; simp [Q,Y,Matrix.toBlocks₂₂]
  have hQZ : (Q Z).toBlocks₁₁ = 0 := by ext i j; simp [Q,Z,Matrix.toBlocks₁₁]
  have htrans (H : Fin m ⊕ Fin l → Vec D) : deriv (deriv (area H)) 0 =
      (G⁻¹ * K H).trace^2/4 + (G⁻¹ * Q H).trace - ((G⁻¹ * K H)*(G⁻¹ * K H)).trace/2 :=
    (relativeFrameHessian_fintype F H hdet).deriv
  change deriv (deriv (area X)) 0 = deriv (deriv (area Y)) 0 + deriv (deriv (area Z)) 0
  rw [htrans,htrans,htrans,hspeed,hspeed,hspeed,hQY,hQZ,hX,hY,hZ,hinv]
  have hs : (g⁻¹ * S).trace = 0 := htrace
  have he₁ : (Q X).toBlocks₁₁ = (Q Y).toBlocks₁₁ := rfl
  have he₂ : (Q X).toBlocks₂₂ = (Q Z).toBlocks₂₂ := rfl
  simp only [Matrix.fromBlocks_multiply,one_mul,Matrix.mul_zero,Matrix.zero_mul,zero_add,
    add_zero,htr,Matrix.trace_add,Matrix.trace_zero,hs,he₁,he₂]
  ring

/-- Minimality kills the angular metric trace for every smooth normal speed. -/
theorem modelAngularNormalStrain_trace_zero {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hmin : is_minimal_spherical_link A) (u : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    let x := A.param i
    let U := fun q => (u.val (x q)).val
    let X := fun a => linkChartVector x a p.val
    let D := fun a => chartPartial a U p.val
    let K : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪X a,D b⟫_ℝ + ⟪D a,X b⟫_ℝ
    ((linkChartMetric x p.val)⁻¹ * K).trace = 0 := by
  intro x U X D K
  let B : Matrix (Fin l) (Fin l) ℝ := fun a b => ⟪U p.val,linkSecondFormCoordChart x a b p.val⟫_ℝ
  have Vel (j : Fin l) : HasDerivAt (fun t : ℝ => X j+t • D j) (D j) 0 := by
    simpa only [id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (D j)).const_add (X j)
  have hK : K = (-2 : ℝ) • B := by
    ext a b
    have h := A.hasDerivAt_gram_apply_of_normalChartVariation u p.property
      (fun t j => X j+t • D j) (fun j => by simp [X,x]) Vel a b
    change ⟪X a,D b⟫_ℝ + ⟪D a,X b⟫_ℝ = -2 * B a b
    simpa only [B,U,x,zero_smul,add_zero] using
      ((Vel a).inner ℝ (Vel b)).unique h
  have hb (a b : Fin l) : B a b = B b a := by
    unfold B linkSecondFormCoordChart
    rw [A.chartPartial_linkChartVector_symm p.property a b]
  have hm := A.linkMeanCurvatureTrace_eq_coord i p
  rw [hmin.2.2 i p] at hm
  have h := congrArg (fun z : Vec d => ⟪U p.val,z⟫_ℝ) hm.symm
  have htr : ((linkChartMetric x p.val)⁻¹ * B).trace = 0 := by
    change (∑ a, ∑ b, (linkChartMetric x p.val)⁻¹ a b * B b a) = 0
    calc
      _ = ∑ a, ∑ b, (linkChartMetric x p.val)⁻¹ a b * B a b :=
        Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg (_ * ·) (hb b a)
      _ = 0 := by simpa only [B,x,inner_sum,real_inner_smul_right,inner_zero_right] using h
  rw [hK,Matrix.mul_smul,Matrix.trace_smul,htr,smul_zero]

end Schauder.Analyticity
