import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphOpen
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationarySeparatedMassBudget

/-! # Controlled coverage from a local mass budget -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
variable {ε σ : ℝ} {c : Point n}

/-- The selected witness covers the solid when its controlled charts have
full rank and every putative extra support point has a local mass budget
strictly below the graph mass plus the required residual mass. The measured
graph is the actual controlled image restricted to the solid. -/
theorem SimonAnnularGraph.coversSolid_of_controlled_graph_mass_budget
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (hr : 0 < c.1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ 1/8)
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2)))
    (hMass :
      let F (z : UnitAnnulusPhysicalBase Γ n) :=
        c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
      let align (Y : Vec (d+n)) :=
        inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
      let U := align ⁻¹' annularSolid c.1
      let W := align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)
      ∀ X ∈ (weight M).support ∩ U, X ∉ W → ∃ (r R : ℝ) (B : Set (Vec (d+n))),
        0 < r ∧ r < R ∧ ball X R ⊆ U ∧ Bornology.IsBounded B ∧ ball X r ⊆ B ∧
          (weight M).real B < ((weight M).restrict W).real B +
            (volume : Measure (Vec (k+n))).real (ball 0 1) * r ^ (k+n)) : raw.CoversSolid := by
  let F (z : UnitAnnulusPhysicalBase Γ n) :=
    c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
  let align (Y : Vec (d+n)) :=
    inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
  let U := align ⁻¹' annularSolid c.1
  let W := align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)
  obtain ⟨G,hG,hEq,hRel⟩ := raw.exists_isClosed_isClopen_controlledImage_on_solid_of_fullRank hk hr hs hsmall hRank
  have hGW : G ∩ U = W := hEq
  have hAlign : Continuous align := by
    let L := inverseSpineRotationCLM (fderiv ℝ Φ c.2)
    let translate (X : Vec (d+n)) := splitCoords d n X - (Φ c.2,c.2)
    have hTranslate : Continuous translate := (splitCoords d n).continuous.sub continuous_const
    have he : L ∘ translate = align := funext fun X =>
      inverseSpineRotationCLM_apply (fderiv ℝ Φ c.2) (translate X)
    rw [← he]
    exact L.continuous.comp hTranslate
  have hSolid : IsOpen (annularSolid (d := d) (n := n) c.1) :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  have hU : IsOpen U := hSolid.preimage hAlign
  have hW : MeasurableSet W := hGW ▸ hG.measurableSet.inter hU.measurableSet
  have hRelW : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) := by
    have hPreimage : ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) = Subtype.val ⁻¹' G := by
      ext X
      change X.val ∈ W ↔ X.val ∈ G
      rw [← hGW]
      exact ⟨fun h => h.1,fun h => ⟨h,X.property.2⟩⟩
    rwa [hPreimage]
  intro Z hZ
  rcases hZ with ⟨⟨_,⟨X,hX,rfl⟩,rfl⟩,hXU⟩
  have hXW : X ∈ W := by
    by_contra hnot
    obtain ⟨r,R,B,hr₀,hrR,hIn,hB,hSub,hBudget⟩ := hMass X ⟨hX,hXU⟩ hnot
    exact hnot (hM.mem_of_clopen_graph_mass_budget hU hW hRelW hX hr₀ hrR hIn hB hSub hBudget)
  exact hXW.1

end Schauder.Analyticity

