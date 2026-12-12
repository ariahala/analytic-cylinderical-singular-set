import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphOpen
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAlignedAnnulusMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryTwoSheetMass

/-! # Excluding nearby extra sheets on a Simon annulus -/

namespace Schauder.Analyticity

open MeasureTheory Metric Set

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
variable {ε σ : ℝ} {c : Point n}

/-- Euclidean balls of radius at most one quarter of the scale about
points well inside the annulus stay in the comparison solid. -/
theorem ball_subset_alignedAnnularSolid_of_interior
    (L : Vec n →L[ℝ] Vec d) (p : Vec (d+n)) {x : Vec (d+n)} {ρ t : ℝ}
    (hρ : 0 < ρ) (ht : t ≤ ρ/4)
    (hx : let q := simonAmbientToAligned L (x-p)
      (3/4) * ρ < ‖q.1‖ ∧ ‖q.1‖ < (3/2) * ρ ∧ ‖q.2‖ < ρ) :
    ball x t ⊆ (fun z => simonAmbientToAligned L (z-p)) ⁻¹' annularSolid ρ := by
  intro z hz
  let F (z : Vec (d+n)) := simonAmbientToAligned L (z-p)
  have hInv (w : Vec (d+n)) : simonAlignedToAmbient L (F w) = w-p := by
    simp only [F, simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
      ContinuousLinearEquiv.symm_apply_apply]
  have hSq := dist_sq_simonAlignedToAmbient L (F z) (F x)
  rw [hInv, hInv, dist_sub_right] at hSq
  have hFst : dist (F z).1 (F x).1 ≤ dist z x := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    nlinarith only [hSq, sq_nonneg ‖(F z).2 - (F x).2‖]
  have hSnd : dist (F z).2 (F x).2 ≤ dist z x := by
    rw [dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) dist_nonneg).mp
    nlinarith only [hSq, sq_nonneg ‖(F z).1 - (F x).1‖]
  have hDiff₁ : |‖(F z).1‖ - ‖(F x).1‖| ≤ dist z x := calc
    _ ≤ ‖(F z).1 - (F x).1‖ := abs_norm_sub_norm_le _ _
    _ ≤ _ := by rwa [← dist_eq_norm]
  have hDiff₂ : ‖(F z).2‖ - ‖(F x).2‖ ≤ dist z x := calc
    _ ≤ ‖(F z).2 - (F x).2‖ := norm_sub_norm_le _ _
    _ ≤ _ := by rwa [← dist_eq_norm]
  rcases abs_le.mp hDiff₁ with ⟨hl, hh⟩
  have hzx : dist z x < ρ/4 := (mem_ball.mp hz).trans_le ht
  change (3/4) * ρ < ‖(F x).1‖ ∧ ‖(F x).1‖ < (3/2) * ρ ∧ ‖(F x).2‖ < ρ at hx
  change ρ/2 < ‖(F z).1‖ ∧ ‖(F z).1‖ < 2*ρ ∧ ‖(F z).2‖ < 2*ρ
  exact ⟨by linarith only [hl,hzx,hx.1], by linarith only [hh,hzx,hx.2.1,hρ],
    by linarith only [hDiff₂,hzx,hx.2.2,hρ]⟩

/-- A near-unit upper mass bound around an interior point rules out an
extra sheet when there is a nearby point of the same controlled graph. -/
theorem SimonAnnularGraph.mem_controlledImage_of_near_unit_mass
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1) (hr : 0 < c.1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ 1/8)
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2))) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    let U := align ⁻¹' annularSolid c.1
    let W := align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)
    ∀ {x y : Vec (d+n)} {s t : ℝ},
      x ∈ (weight M).support → y ∈ (weight M).support → y ∈ W → 0 < s → s < t →
      ball x t ⊆ U → dist y x ≤ s/2 →
      (weight M).real (ball x s) < (1 + (1/2 : ℝ) ^ (k+n)) *
        (volume : Measure (Vec (k+n))).real (ball 0 1) * s ^ (k+n) → x ∈ W := by
  intro F align U W x y s t hx hy hyW hs₀ hst hBall hDist hMass
  obtain ⟨G, hG, hEq, hRel⟩ :=
    raw.exists_isClosed_isClopen_controlledImage_on_solid_of_fullRank hk hr hs hsmall hRank
  have hGW : G ∩ U = W := hEq
  have hAlign : Continuous align := by
    let L := inverseSpineRotationCLM (fderiv ℝ Φ c.2)
    let translate (X : Vec (d+n)) := splitCoords d n X - (Φ c.2,c.2)
    have hEqual : L ∘ translate = align := funext fun X =>
      inverseSpineRotationCLM_apply (fderiv ℝ Φ c.2) (translate X)
    rw [← hEqual]
    exact L.continuous.comp ((splitCoords d n).continuous.sub continuous_const)
  have hU : IsOpen U := ((isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))).preimage hAlign
  have hW : MeasurableSet W := hGW ▸ hG.measurableSet.inter hU.measurableSet
  have hTrace : ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) = Subtype.val ⁻¹' G := by
    ext X
    change X.val ∈ W ↔ X.val ∈ G
    rw [← hGW]
    exact ⟨fun h => h.1, fun h => ⟨h, X.property.2⟩⟩
  have hyU : y ∈ U := (show align y ∈ (F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1 from hyW).2
  exact hM.mem_of_clopen_graph_near_unit_mass hU hW (hTrace.symm ▸ hRel) hx ⟨hy, hyU⟩ hyW
    hs₀ hst hBall hDist hMass

end Schauder.Analyticity
