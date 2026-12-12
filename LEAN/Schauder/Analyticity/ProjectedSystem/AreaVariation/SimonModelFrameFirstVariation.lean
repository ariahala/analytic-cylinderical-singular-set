import Schauder.Analyticity.ProjectedSystem.DegreeOne.DegreeOneLinkFrameAcceleration
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelLinkFrameStationarity
import Schauder.Analyticity.ProjectedSystem.AreaVariation.SimonModelBaseAngularFrame
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # First variation of the full cone frame in a horizontal acceleration -/

namespace Schauder.Analyticity

open Filter Matrix
open scoped InnerProductSpace Topology

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]
variable {l d n m : ℕ} {Γ : Set (Vec d)}

/-- Contraction of the first metric variation with the inverse reference
metric, including the one-half from the square root of the determinant. -/
def modelFrameFirstVariation (F K : I → Vec d) : ℝ :=
  let C : Matrix I I ℝ := fun i j => ⟪F i,K j⟫_ℝ + ⟪K i,F j⟫_ℝ
  ((gram ℝ F)⁻¹ * C).trace / 2

private theorem hasDerivAt_relativeGramArea_fin {N : ℕ} (F K : Fin N → Vec d)
    (hp : 0 < (gram ℝ F).det) :
    HasDerivAt (fun s : ℝ => Real.sqrt (gram ℝ (fun j => F j+s • K j)).det /
      Real.sqrt (gram ℝ F).det) (modelFrameFirstVariation F K) 0 := by
  let f (j : Fin N) (t : ℝ) := F j+t • K j
  let C : Matrix (Fin N) (Fin N) ℝ := fun i j => ⟪F i,K j⟫_ℝ + ⟪K i,F j⟫_ℝ
  have hf (j) : HasDerivAt (f j) (K j) 0 := by
    simpa only [f,id_eq,one_smul] using ((hasDerivAt_id (0:ℝ)).smul_const (K j)).const_add (F j)
  have hzero (j) : f j 0 = F j := by simp [f]
  have he (i j) : HasDerivAt (fun t => gram ℝ (fun j => f j t) i j) (C i j) 0 := by
    change HasDerivAt (fun t => ⟪f i t,f j t⟫_ℝ) (⟪F i,K j⟫_ℝ + ⟪K i,F j⟫_ℝ) 0
    simpa only [hzero] using! (hf i).inner ℝ (hf j)
  have hpos : 0 < (gram ℝ (fun j => f j 0)).det := by simpa only [hzero] using hp
  have h := (hasDerivAt_sqrt_det_of_entries he hpos).div_const (Real.sqrt (gram ℝ F).det)
  apply h.congr_deriv
  simp only [hzero,modelFrameFirstVariation]
  change Real.sqrt (gram ℝ F).det * ((gram ℝ F)⁻¹ * C).trace / 2 / Real.sqrt (gram ℝ F).det =
    ((gram ℝ F)⁻¹ * C).trace / 2
  field_simp [(Real.sqrt_pos.mpr hp).ne']

/-- First derivative of the relative Gram area in an arbitrary frame direction. -/
theorem hasDerivAt_relativeGramArea_modelFrameFirstVariation
    (F K : I → Vec d) (hp : 0 < (gram ℝ F).det) :
    HasDerivAt (fun s : ℝ => Real.sqrt (gram ℝ (fun j => F j + s • K j)).det /
      Real.sqrt (gram ℝ F).det) (modelFrameFirstVariation F K) 0 := by
  let e := (Fintype.equivFin I).symm
  let C : Matrix I I ℝ := fun i j => ⟪F i,K j⟫_ℝ + ⟪K i,F j⟫_ℝ
  let G := gram ℝ F
  have hdet (u : I → Vec d) : (gram ℝ (fun j => u (e j))).det = (gram ℝ u).det :=
    Matrix.det_reindex_self e.symm (gram ℝ u)
  have h := hasDerivAt_relativeGramArea_fin (fun j => F (e j)) (fun j => K (e j))
    (show 0 < (gram ℝ (fun j => F (e j))).det by rwa [hdet])
  have htr (M : Matrix I I ℝ) : (M.submatrix e e).trace = M.trace := e.sum_comp fun i => M i i
  change HasDerivAt (fun s : ℝ => Real.sqrt (gram ℝ (fun j => F (e j) + s • K (e j))).det /
    Real.sqrt (gram ℝ (fun j => F (e j))).det) (((G.submatrix e e)⁻¹ * C.submatrix e e).trace / 2) 0 at h
  change HasDerivAt _ ((G⁻¹ * C).trace / 2) 0
  simpa only [show ∀ s : ℝ, (gram ℝ (fun j => F (e j) + s • K (e j))).det =
      (gram ℝ (fun j => F j+s • K j)).det from fun s => hdet (fun j => F j+s • K j),
    hdet, Matrix.inv_submatrix_equiv, Matrix.submatrix_mul_equiv, htr] using h

/-- The nonlinear-minus-affine second derivative on any finite frame is its
first variation in the acceleration, transported from the Euclidean index set. -/
theorem deriv_deriv_relativeGramArea_eq_affine_add_firstVariation
    (w v : I → ℝ → Vec d) (a : I → Vec d)
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, HasDerivAt (w j) (v j t) t)
    (hv : ∀ j, HasDerivAt (v j) (a j) 0)
    (hp : 0 < (gram ℝ (fun j => w j 0)).det) :
    let F := fun j => w j 0
    let H := fun j => v j 0
    let m := Real.sqrt (gram ℝ F).det
    deriv (deriv (fun t => Real.sqrt (gram ℝ (fun j => w j t)).det / m)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun j => F j+t • H j)).det / m)) 0 +
        modelFrameFirstVariation F a := by
  intro F H m
  let e := (Fintype.equivFin I).symm
  let G := gram ℝ F
  let C : Matrix I I ℝ := fun i j => ⟪F i,a j⟫_ℝ + ⟪a i,F j⟫_ℝ
  have hdet (u : I → Vec d) : (gram ℝ (fun j => u (e j))).det = (gram ℝ u).det :=
    Matrix.det_reindex_self e.symm (gram ℝ u)
  have htr (M : Matrix I I ℝ) : (M.submatrix e e).trace = M.trace := e.sum_comp fun i => M i i
  have h := deriv_deriv_relativeFrameArea_sub_affine (fun j => w (e j))
    (fun j => v (e j)) (fun j => a (e j)) (hw.mono fun _ ht j => ht (e j)) (fun j => hv (e j))
    (show 0 < (gram ℝ (fun j => F (e j))).det by rwa [hdet])
  change deriv (deriv (fun t => Real.sqrt (gram ℝ (fun j => w (e j) t)).det /
      Real.sqrt (gram ℝ (fun j => F (e j))).det)) 0 =
    deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun j => F (e j)+t • H (e j))).det /
      Real.sqrt (gram ℝ (fun j => F (e j))).det)) 0 +
      (((G.submatrix e e)⁻¹ * C.submatrix e e).trace / 2) at h
  change deriv (deriv (fun t => Real.sqrt (gram ℝ (fun j => w j t)).det / Real.sqrt (gram ℝ F).det)) 0 =
    deriv (deriv (fun t : ℝ => Real.sqrt (gram ℝ (fun j => F j+t • H j)).det /
      Real.sqrt (gram ℝ F).det)) 0 + (G⁻¹ * C).trace / 2
  simpa only [show ∀ t, (gram ℝ (fun j => w (e j) t)).det = (gram ℝ (fun j => w j t)).det
      from fun t => hdet (fun j => w j t),
    show ∀ t : ℝ, (gram ℝ (fun j => F (e j)+t • H (e j))).det =
      (gram ℝ (fun j => F j+t • H j)).det from fun t => hdet (fun j => F j+t • H j),
    hdet,Matrix.inv_submatrix_equiv,Matrix.submatrix_mul_equiv,htr] using h

/-- In a cone frame with orthonormal base directions, the base acceleration
contributes its diagonal contraction and the angular acceleration contributes
the first variation computed with the link metric. -/
theorem modelFrameFirstVariation_baseAngular (F K : Fin m ⊕ Fin l → Vec d)
    (hb : gram ℝ (fun a => F (.inl a)) = 1)
    (hc : ∀ a b, ⟪F (.inl a),F (.inr b)⟫_ℝ = 0)
    (hg : 0 < (gram ℝ (fun b => F (.inr b))).det) :
    modelFrameFirstVariation F K =
      (∑ a, ⟪F (.inl a),K (.inl a)⟫_ℝ) +
      modelFrameFirstVariation (fun b => F (.inr b)) (fun b => K (.inr b)) := by
  let g := gram ℝ (fun b => F (.inr b))
  let C : Matrix (Fin m ⊕ Fin l) (Fin m ⊕ Fin l) ℝ :=
    fun i j => ⟪F i,K j⟫_ℝ + ⟪K i,F j⟫_ℝ
  have hG : gram ℝ F = fromBlocks 1 0 0 g := by
    ext (a|b) (c|e)
    · exact congrFun (congrFun hb a) c
    · exact hc a e
    · exact (real_inner_comm _ _).trans (hc c b)
    · rfl
  have hi : (gram ℝ F)⁻¹ = fromBlocks 1 0 0 g⁻¹ := by
    rw [hG, inv_fromBlocks_zero₂₁_of_isUnit_iff]
    · simp
    · exact iff_of_true isUnit_one (g.isUnit_iff_isUnit_det.mpr hg.ne'.isUnit)
  have ht (B : Matrix (Fin m) (Fin m) ℝ) (X : Matrix (Fin m) (Fin l) ℝ)
      (Y : Matrix (Fin l) (Fin m) ℝ) (Z : Matrix (Fin l) (Fin l) ℝ) :
      (fromBlocks B X Y Z).trace = B.trace + Z.trace := Fintype.sum_sum_type _
  have hdiag : C.toBlocks₁₁.trace = 2 * ∑ j, ⟪F (.inl j),K (.inl j)⟫_ℝ := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change ⟪F (.inl j),K (.inl j)⟫_ℝ + ⟪K (.inl j),F (.inl j)⟫_ℝ = _
    rw [real_inner_comm (F (.inl j)) (K (.inl j)),two_mul]
  change ((gram ℝ F)⁻¹ * C).trace / 2 = _ + (g⁻¹ * C.toBlocks₂₂).trace / 2
  conv_lhs => rw [hi,← fromBlocks_toBlocks C,fromBlocks_multiply,ht]
  simp only [one_mul,Matrix.zero_mul,zero_add,add_zero,hdiag]
  ring

/-- Scaled derivatives of a horizontal ambient acceleration field. The axial
component of the parametrization stays fixed during the variation. -/
def simonHorizontalAccelerationFrame (A : LinkAtlas l Γ) (X : Point n → Γ → Vec d)
    (p : Point n) (i : Fin A.count) (x : Vec l) : Fin (n+1) ⊕ Fin l → Vec (d+n) :=
  let S := (splitCoords d n).symm
  Sum.elim (fun j => S (dirDeriv (coordDir n j) (fun z => X z (A.param i x)) p,0))
    (fun b => S (p.1⁻¹ • chartPartial b (X p ∘ A.param i) x,0))

/-- The full first variation produced by a horizontal acceleration has a
radial derivative and the angular link trace divided by the physical radius. -/
theorem modelFrameFirstVariation_horizontalAcceleration (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (X : Point n → Γ → Vec d) (p : Point n)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source) :
    modelFrameFirstVariation (simonModelBaseAngularFrame A i x)
      (simonHorizontalAccelerationFrame A X p i x) =
      ⟪(A.param i x).val,dirDeriv (radialDir n) (fun z => X z (A.param i x)) p⟫_ℝ +
        p.1⁻¹ * modelLinkFrameAccelerationTrace A (X p) i x := by
  let F := simonModelBaseAngularFrame (n := n) A i x
  let H := simonHorizontalAccelerationFrame A X p i x
  let θ := (A.param i x).val
  let e := A.param i
  let g := linkChartMetric e x
  obtain ⟨hbase,hcross,hang⟩ := simonModelBaseAngularFrame_geometry A hs n i hx
  have hsum : (∑ j, ⟪F (.inl j),H (.inl j)⟫_ℝ) =
      ⟪θ, dirDeriv (radialDir n) (fun z => X z (A.param i x)) p⟫_ℝ := by
    rw [Fin.sum_univ_succ]
    simp [F,H,simonModelBaseAngularFrame,simonModelSplitFrame,simonHorizontalAccelerationFrame,
      coordDir,radialDir,tangentDir,θ]
  let C : Matrix (Fin l) (Fin l) ℝ := fun a b =>
    ⟪linkChartVector e a x, chartPartial b (X p ∘ e) x⟫_ℝ +
    ⟪chartPartial a (X p ∘ e) x, linkChartVector e b x⟫_ℝ
  have hC : (fun a b : Fin l => ⟪F (.inr a),H (.inr b)⟫_ℝ + ⟪H (.inr a),F (.inr b)⟫_ℝ) =
      p.1⁻¹ • C := by
    ext a b
    change ⟪F (.inr a),H (.inr b)⟫_ℝ + ⟪H (.inr a),F (.inr b)⟫_ℝ = p.1⁻¹ * C a b
    simp only [F,H,simonModelBaseAngularFrame,simonModelSplitFrame,simonHorizontalAccelerationFrame,Sum.elim_inr,
      inner_splitCoords_symm,inner_zero_left,add_zero,real_inner_smul_left,real_inner_smul_right,
      C,e,mul_add,linkChartVector,chartPartial]
  change modelFrameFirstVariation F H = _
  rw [modelFrameFirstVariation_baseAngular F H hbase hcross (hang.symm ▸ (A.posDef_chartMetric hx).det_pos),
    hsum,modelFrameFirstVariation,hang,hC,Matrix.mul_smul,Matrix.trace_smul]
  change _ + (p.1⁻¹ * (g⁻¹*C).trace)/2 = _ + p.1⁻¹ * ((g⁻¹*C).trace / 2)
  ring

/-- For a nonlinear full-frame variation with horizontal physical acceleration,
the difference from its affine tangent variation is the radial derivative of
the acceleration plus its angular link trace divided by the radius. -/
theorem deriv_deriv_simonModelFrameArea_horizontalAcceleration (A : LinkAtlas l Γ)
    (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (X : Point n → Γ → Vec d) (p : Point n)
    (i : Fin A.count) {x : Vec l} (hx : x ∈ (A.param i).source)
    (w v : Fin (n+1) ⊕ Fin l → ℝ → Vec (d+n))
    (hw₀ : ∀ j, w j 0 = simonModelBaseAngularFrame A i x j)
    (hw : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ j, HasDerivAt (w j) (v j t) t)
    (hv : ∀ j, HasDerivAt (v j) (simonHorizontalAccelerationFrame A X p i x j) 0) :
    let m := Real.sqrt (linkChartMetric (A.param i) x).det
    deriv (deriv (fun t => Real.sqrt (gram ℝ (fun j => w j t)).det / m)) 0 =
      deriv (deriv (fun t : ℝ => Real.sqrt
        (gram ℝ (fun j => simonModelBaseAngularFrame A i x j + t • v j 0)).det / m)) 0 +
        (⟪(A.param i x).val,dirDeriv (radialDir n) (fun z => X z (A.param i x)) p⟫_ℝ +
          p.1⁻¹ * modelLinkFrameAccelerationTrace A (X p) i x) := by
  intro m
  let F := simonModelBaseAngularFrame (n := n) A i x
  let g := linkChartMetric (A.param i) x
  obtain ⟨hb,hc,hg⟩ := simonModelBaseAngularFrame_geometry A hs n i hx
  have hG : gram ℝ F = fromBlocks 1 0 0 g := by
    ext (a|b) (c|e)
    · exact congrFun (congrFun hb a) c
    · exact hc a e
    · exact (real_inner_comm _ _).trans (hc c b)
    · exact congrFun (congrFun hg b) e
  have hdet : (gram ℝ F).det = g.det := by rw [hG,det_fromBlocks_zero₂₁,det_one,one_mul]
  have hpos : 0 < (gram ℝ (fun j => w j 0)).det := by
    rw [funext hw₀,hdet]
    exact (A.posDef_chartMetric hx).det_pos
  have h := deriv_deriv_relativeGramArea_eq_affine_add_firstVariation w v _ hw hv hpos
  dsimp only at h
  have hdet' : (gram ℝ (fun j => simonModelBaseAngularFrame (n := n) A i x j)).det =
      (linkChartMetric (A.param i) x).det := hdet
  simp only [hw₀,hdet',modelFrameFirstVariation_horizontalAcceleration A hs X p i hx] at h
  exact h


end
end Schauder.Analyticity
