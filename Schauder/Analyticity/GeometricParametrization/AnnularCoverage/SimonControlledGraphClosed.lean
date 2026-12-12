import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnularGraphClosure

/-! # A compact representative of the controlled image in the annular solid -/

namespace Schauder.Analyticity

open Metric Set

open private continuous_linkDirection_smooth from Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnularGraphClosure

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {Θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
variable {W : Set (UnitAnnulusPhysicalBase Γ n)} {w : UnitAnnulusPhysicalBase Γ n → Vec d}

/-- On a solid with room for the height error at its inner boundary, the
controlled graph image agrees with the image of a compact parameter window. -/
theorem RescaledSimonAnnulus.compactCore_image_inter_eq_controlled_of_height_le
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ a, ‖Θ a‖ = 1) (hΘc : Continuous Θ) {U : Set (Vec d × Vec n)}
    {rMin rMax η : ℝ} (hMin : 1 / 3 < rMin) (hMax : rMax < 3)
    (hU : U ⊆ {x | (rMin + η) * ρ < ‖x.1‖ ∧ ‖x.1‖ < rMax * ρ ∧ ‖x.2‖ < rMax * ρ})
    (hsmall : ∀ p ∈ witnessParameterRegion Γ n 3,
      ρ • rescaledSimonGraph Θ w p ∈ U → ‖w p‖ ≤ η) :
    let F (p : UnitAnnulusPhysicalBase Γ n) := ρ • rescaledSimonGraph Θ w p
    let K : Set (UnitAnnulusPhysicalBase Γ n) :=
      Icc rMin rMax ×ˢ ((univ : Set Γ) ×ˢ closedBall (0 : Vec n) rMax)
    IsCompact (F '' K) ∧ (F '' K) ∩ U = (F '' witnessParameterRegion Γ n 3) ∩ U := by
  intro F K
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have hKcontrolled : K ⊆ witnessParameterRegion Γ n 3 := by
    intro p hp
    obtain ⟨⟨hl,hu⟩,_,hz⟩ := hp
    have hz' : ‖p.2.2‖ ≤ rMax := by rwa [mem_closedBall, dist_zero_right] at hz
    exact ⟨⟨hMin.trans_le hl, hu.trans_lt hMax⟩, hz'.trans_lt hMax⟩
  have hControlledW : witnessParameterRegion Γ n 3 ⊆ W :=
    fun _ hp => hw.mem_of_unit_bounds hp.1.1 hp.1.2 hp.2.le
  have hF : ContinuousOn F W := by
    have hDirection : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => Θ p.2.1) :=
      hΘc.comp (continuous_fst.comp continuous_snd)
    have hR : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => p.1 • Θ p.2.1) :=
      continuous_fst.smul hDirection
    have hY : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact ((hR.continuousOn.add hw.continuousOn_height).const_smul ρ).prodMk (hY.const_smul ρ).continuousOn
  have hPreimage (p : UnitAnnulusPhysicalBase Γ n) (hp : p ∈ witnessParameterRegion Γ n 3)
      (hpU : F p ∈ U) : p ∈ K := by
    have hSolid := hU hpU
    have hHeight := hsmall p hp hpU
    obtain ⟨hRadialLower,hRadialUpper⟩ := hw.radial_bounds_of_scaledGraph_norm hρ hΘ (hControlledW hp)
    have hlo : rMin + η < ‖(F p).1‖ / ρ := (lt_div_iff₀ hρ).mpr hSolid.1
    have hup : ‖(F p).1‖ / ρ < rMax := (div_lt_iff₀ hρ).mpr hSolid.2.1
    have hz := hSolid.2.2
    change ‖ρ • p.2.2‖ < rMax * ρ at hz
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_comm rMax ρ] at hz
    have hz' := (mul_lt_mul_iff_right₀ hρ).mp hz
    change ‖(F p).1‖ / ρ - ‖w p‖ ≤ p.1 at hRadialLower
    change p.1 ≤ ‖(F p).1‖ / ρ at hRadialUpper
    refine ⟨⟨by linarith only [hlo,hRadialLower,hHeight],hRadialUpper.trans hup.le⟩,mem_univ _,?_⟩
    simpa only [mem_closedBall, dist_zero_right] using hz'.le
  refine ⟨hK.image_of_continuousOn (hF.mono (hKcontrolled.trans hControlledW)),?_⟩
  refine Subset.antisymm (inter_subset_inter_left U (image_mono hKcontrolled)) ?_
  rintro x ⟨⟨p,hp,rfl⟩,hpU⟩
  exact ⟨⟨p,hPreimage p hp hpU,rfl⟩,hpU⟩

/-- On any subset of the annular solid, the controlled graph image agrees
with the image of the compact window `[3/8,2] × Γ × closedBall 0 2`, provided
its controlled preimages there satisfy the height bound. -/
theorem RescaledSimonAnnulus.compactCore_image_inter_eq_controlled_of_smallHeight
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ a, ‖Θ a‖ = 1) (hΘc : Continuous Θ) {U : Set (Vec d × Vec n)}
    (hU : U ⊆ annularSolid ρ)
    (hsmall : ∀ p ∈ witnessParameterRegion Γ n 3,
      ρ • rescaledSimonGraph Θ w p ∈ U → ‖w p‖ ≤ 1 / 8) :
    let F (p : UnitAnnulusPhysicalBase Γ n) := ρ • rescaledSimonGraph Θ w p
    let K : Set (UnitAnnulusPhysicalBase Γ n) := Icc (3/8 : ℝ) 2 ×ˢ ((univ : Set Γ) ×ˢ closedBall (0 : Vec n) 2)
    IsCompact (F '' K) ∧ (F '' K) ∩ U = (F '' witnessParameterRegion Γ n 3) ∩ U := by
  refine hw.compactCore_image_inter_eq_controlled_of_height_le hρ hΘ hΘc
    (rMin := 3/8) (rMax := 2) (η := 1/8) (by norm_num) (by norm_num) ?_ hsmall
  intro x hx
  have h := hU hx
  change ((3/8 : ℝ) + 1/8) * ρ < ‖x.1‖ ∧ ‖x.1‖ < 2 * ρ ∧ ‖x.2‖ < 2 * ρ
  rwa [show (3/8 : ℝ) + 1/8 = 1/2 by norm_num, one_div, inv_mul_eq_div]

variable {k : ℕ} {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
variable {ε σ : ℝ} {c : Point n}

/-- The selected graph is represented by a closed set inside any aligned
solid satisfying the compact parameter margins. -/
theorem SimonAnnularGraph.exists_isClosed_controlledImage_on_collar
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c) (hr : 0 < c.1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) {U : Set (Vec d × Vec n)}
    {rMin rMax η : ℝ} (hMin : 1 / 3 < rMin) (hMax : rMax < 3)
    (hU : U ⊆ {x | (rMin + η) * c.1 < ‖x.1‖ ∧ ‖x.1‖ < rMax * c.1 ∧ ‖x.2‖ < rMax * c.1})
    (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ η) :
    let Θ := linkDirection (chart.height (b c.2)).val
    let F (p : UnitAnnulusPhysicalBase Γ n) := c.1 • rescaledSimonGraph Θ raw.height p
    let align (X : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2, c.2))
    ∃ G : Set (Vec (d+n)), IsClosed G ∧
      G ∩ align ⁻¹' U = align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ U) := by
  intro Θ F align
  let K : Set (UnitAnnulusPhysicalBase Γ n) :=
    Icc rMin rMax ×ˢ ((univ : Set Γ) ×ˢ closedBall (0 : Vec n) rMax)
  have hUnit (a : Γ) : ‖Θ a‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using linkDirection_mem_sphere (chart.height (b c.2)).val a (hs a)
  have hHeight (p : UnitAnnulusPhysicalBase Γ n) (hp : p ∈ witnessParameterRegion Γ n 3) :
      ‖raw.height p‖ ≤ η := by
    obtain ⟨i,x,hx,hangle⟩ := (annularChartCover A).covers p.2.1
    have hh := raw.annulus.chart_bound i (p.1,x,p.2.2) hp.1.1 hp.1.2 (ball_subset_closedBall hx) hp.2
    have hhp : (p.1,(A.param ((annularChartCover A).index i) x),p.2.2) = p := by
      rw [hangle]
    rw [← hhp]
    exact hh.1.trans hsmall
  have hCompact : IsCompact (F '' K) ∧
      (F '' K) ∩ U = (F '' witnessParameterRegion Γ n 3) ∩ U :=
    raw.annulus.compactCore_image_inter_eq_controlled_of_height_le hr hUnit
      (continuous_linkDirection_smooth (chart.height (b c.2)) hs) hMin hMax hU
      (fun p hp _ => hHeight p hp)
  have hAlign : Continuous align := by
    let L := inverseSpineRotationCLM (fderiv ℝ Φ c.2)
    let translate (X : Vec (d+n)) := splitCoords d n X - (Φ c.2,c.2)
    have hTranslate : Continuous translate := (splitCoords d n).continuous.sub continuous_const
    have hEq : L ∘ translate = align := funext fun X =>
      inverseSpineRotationCLM_apply (fderiv ℝ Φ c.2) (translate X)
    rw [← hEq]
    exact L.continuous.comp hTranslate
  refine ⟨align ⁻¹' (F '' K),hCompact.1.isClosed.preimage hAlign,?_⟩
  rw [← preimage_inter, hCompact.2]

/-- The selected Simon graph has a closed representative in the original
ambient coordinates, agreeing exactly with its controlled image inside the
aligned solid. The threshold is the zeroth-order height estimate already
carried by the witness. -/
theorem SimonAnnularGraph.exists_isClosed_controlledImage_on_solid
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c) (hr : 0 < c.1)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ 1/8) :
    let Θ := linkDirection (chart.height (b c.2)).val
    let F (p : UnitAnnulusPhysicalBase Γ n) := c.1 • rescaledSimonGraph Θ raw.height p
    let align (X : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2, c.2))
    ∃ G : Set (Vec (d+n)), IsClosed G ∧
      G ∩ align ⁻¹' annularSolid c.1 = align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1) := by
  refine raw.exists_isClosed_controlledImage_on_collar hr hs
    (rMin := 3/8) (rMax := 2) (η := 1/8) (by norm_num) (by norm_num) ?_ hsmall
  intro x hx
  change ((3/8 : ℝ) + 1/8) * c.1 < ‖x.1‖ ∧ ‖x.1‖ < 2 * c.1 ∧ ‖x.2‖ < 2 * c.1
  rwa [show (3/8 : ℝ) + 1/8 = 1/2 by norm_num, one_div, inv_mul_eq_div]

end Schauder.Analyticity

