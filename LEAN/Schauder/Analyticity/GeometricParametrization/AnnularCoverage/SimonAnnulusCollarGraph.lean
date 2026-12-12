import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusCollarRegular
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphOpen

/-! # The selected annular graph inside a regular collar -/

namespace Schauder.Analyticity

open Set Metric

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
variable {M : VarifoldMeasure (d+n)} {σ τ C ε : ℝ} {bounds : ℕ → ℝ → ℝ}

/-- An annular window that contains the entire comparison solid with room
for ambient balls, and whose controlled preimages stay in the chart cores. -/
def annularCollar (ρ : ℝ) : Set (Vec d × Vec n) :=
  {w | (7/16)*ρ < ‖w.1‖ ∧ ‖w.1‖ < (9/4)*ρ ∧ ‖w.2‖ < (9/4)*ρ}

/-- The selected controlled graph is relatively closed and open in a regular
collar larger than the solid used by the witness. Local stationary mass
comparisons can therefore run on either side of the solid boundary. -/
theorem SimonAnnularGraph.isClopen_controlledImage_on_collar {c : Point n}
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (h : SimonData chart M Φ b σ τ C ε bounds) (hτ : 0 < τ) (hSlope : C*ε ≤ 1/16)
    (hy : c.2 ∈ ball 0 (τ/1024)) (hρ : 0 < c.1) (hρSmall : c.1 < τ/1024)
    (hRotation : ‖spineRotationCLM (fderiv ℝ Φ c.2) - 1‖ ≤ 1/32)
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ 1/16)
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2))) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    let U := align ⁻¹' annularCollar c.1
    let W := align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularCollar c.1)
    ∃ G : Set (Vec (d+n)), IsClosed G ∧ G ∩ U = W ∧
      IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) := by
  intro F align U W
  have hC : IsOpen (annularCollar (d := d) (n := n) c.1) :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hReg :
      let a := fun z => inverseSpineRotation (fderiv ℝ Φ c.2) (z - (Φ c.2,c.2))
      (a '' (splitCoords d n '' (weight M).support)) ∩ annularCollar c.1 ⊆
        a '' (splitCoords d n '' regularSet (k+n) (weight M).support) := by
    intro a
    rintro _ ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,hCollar⟩
    exact ⟨_,⟨x,h.regular_of_mem_alignedAnnularCollar hτ hSlope hy hRotation hρ hρSmall hx hCollar,rfl⟩,rfl⟩
  obtain ⟨G,hG,hGW⟩ := raw.exists_isClosed_controlledImage_on_collar hρ hs
    (rMin := 3/8) (rMax := 9/4) (η := 1/16) (by norm_num) (by norm_num)
    (U := annularCollar c.1) (by norm_num [annularCollar]) hsmall
  have hEq : G ∩ U = W := hGW
  have hTrace : ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) = Subtype.val ⁻¹' G := by
    ext X
    change X.val ∈ W ↔ X.val ∈ G
    rw [← hEq]
    exact ⟨fun hX => hX.1,fun hX => ⟨hX,X.property.2⟩⟩
  let ι (X : ↥((weight M).support ∩ U)) : ↥((weight M).support) := ⟨X.val,X.property.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hOpen := raw.isOpen_preimage_controlledImage_inter_region_of_fullRank hk hs hC hReg hRank
  refine ⟨G,hG,hEq,⟨hTrace.symm ▸ hG.preimage continuous_subtype_val,?_⟩⟩
  exact hOpen.preimage hι

end Schauder.Analyticity
