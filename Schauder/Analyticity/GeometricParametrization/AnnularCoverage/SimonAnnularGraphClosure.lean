import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonAnnularGraph
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall

/-! # Closed support of a small annular graph -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {Θ : Γ → Vec d} {S Reg : Set (Vec d × Vec n)} {ρ E : ℝ}
variable {W : Set (UnitAnnulusPhysicalBase Γ n)} {w : UnitAnnulusPhysicalBase Γ n → Vec d}

/-- Local smoothness in the link charts gives continuity on the physical
parameter domain of the annular height. -/
theorem RescaledSimonAnnulus.continuousOn_height
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) : ContinuousOn w W := by
  intro p hp
  obtain ⟨i, hi⟩ := A.covers p.2.1
  let e := A.param i
  let pull (q : UnitAnnulusPhysicalBase Γ n) : ℝ × Vec l × Vec n :=
    (q.1, e.symm q.2.1, q.2.2)
  let f (z : ℝ × Vec l × Vec n) := w (z.1, e z.2.1, z.2.2)
  have hInverse : ContinuousAt (fun q : UnitAnnulusPhysicalBase Γ n => e.symm q.2.1) p :=
    (e.continuousAt_symm hi).comp_of_eq continuousAt_snd.fst rfl
  have hPull : ContinuousAt pull p :=
    continuousAt_fst.prodMk (hInverse.prodMk continuousAt_snd.snd)
  have hParam : ((pull p).1, e (pull p).2.1, (pull p).2.2) ∈ W := by
    change (p.1, e (e.symm p.2.1), p.2.2) ∈ W
    rwa [e.right_inv hi]
  have hF : ContinuousAt f (pull p) := (hw.chart_contDiffAt i (e.map_target hi) hParam).continuousAt
  have hLocal : ContinuousAt (f ∘ pull) p := hF.comp hPull
  refine (hLocal.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_snd.fst.eventually_mem (e.open_target.mem_nhds hi)] with q hq
  change w (q.1, e (e.symm q.2.1), q.2.2) = w q
  rw [e.right_inv hq]

/-- If the support in an ambient subset of the annular solid is contained in
the closure of the small-height graph image there, it equals the image of the
controlled graph on that subset. Small-height preimages remain in a fixed
compact core in the open region of the chart estimates. -/
theorem RescaledSimonAnnulus.image_controlled_inter_eq_of_subset_closure_smallGraph
    (hw : RescaledSimonAnnulus A Θ S Reg ρ E W w) (hρ : 0 < ρ)
    (hΘ : ∀ a, ‖Θ a‖ = 1) (hΘc : Continuous Θ) {U : Set (Vec d × Vec n)}
    (hU : U ⊆ annularSolid ρ)
    (hDense : S ∩ U ⊆ closure ((fun p => ρ • rescaledSimonGraph Θ w p) ''
      {p ∈ W | ‖w p‖ ≤ 1 / 8 ∧ ρ • rescaledSimonGraph Θ w p ∈ U})) :
    ((fun p => ρ • rescaledSimonGraph Θ w p) '' witnessParameterRegion Γ n 3) ∩ U = S ∩ U := by
  let F (p : UnitAnnulusPhysicalBase Γ n) := ρ • rescaledSimonGraph Θ w p
  let Q : Set (UnitAnnulusPhysicalBase Γ n) :=
    Icc (3/8 : ℝ) 2 ×ˢ ((univ : Set Γ) ×ˢ closedBall (0 : Vec n) 2)
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  have hQ : IsCompact Q := isCompact_Icc.prod (isCompact_univ.prod (isCompact_closedBall _ _))
  have hQcontrolled : Q ⊆ witnessParameterRegion Γ n 3 := by
    intro p hp
    obtain ⟨⟨hl, hu⟩, _, hz⟩ := hp
    have hz' : ‖p.2.2‖ ≤ 2 := by rwa [mem_closedBall, dist_zero_right] at hz
    exact ⟨⟨(by norm_num : (1 : ℝ)/3 < 3/8).trans_le hl,
      hu.trans_lt (by norm_num)⟩, hz'.trans_lt (by norm_num)⟩
  have hControlledW : witnessParameterRegion Γ n 3 ⊆ W :=
    fun _ hp => hw.mem_of_unit_bounds hp.1.1 hp.1.2 hp.2.le
  have hF : ContinuousOn F W := by
    have hDirection : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => Θ p.2.1) :=
      hΘc.comp (continuous_fst.comp continuous_snd)
    have hR : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => p.1 • Θ p.2.1) :=
      continuous_fst.smul hDirection
    have hY : Continuous (fun p : UnitAnnulusPhysicalBase Γ n => p.2.2) :=
      continuous_snd.comp continuous_snd
    exact ((hR.continuousOn.add hw.continuousOn_height).const_smul ρ).prodMk
      (hY.const_smul ρ).continuousOn
  have hSmallCore : {p ∈ W | ‖w p‖ ≤ 1 / 8 ∧ F p ∈ U} ⊆ Q := by
    intro p hp
    obtain ⟨hpW, hHeight, hImage⟩ := hp
    have hSolid := hU hImage
    obtain ⟨hRadialLower, hRadialUpper⟩ := hw.radial_bounds_of_scaledGraph_norm hρ hΘ hpW
    have hLower : (1 / 2 : ℝ) < ‖(F p).1‖ / ρ :=
      (lt_div_iff₀ hρ).mpr (by linarith only [hSolid.1])
    have hUpper : ‖(F p).1‖ / ρ < 2 := (div_lt_iff₀ hρ).mpr hSolid.2.1
    have hAxial := hSolid.2.2
    change ‖ρ • p.2.2‖ < 2 * ρ at hAxial
    rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_comm 2 ρ] at hAxial
    have hAxial' := (mul_lt_mul_iff_right₀ hρ).mp hAxial
    change ‖(F p).1‖ / ρ - ‖w p‖ ≤ p.1 at hRadialLower
    change p.1 ≤ ‖(F p).1‖ / ρ at hRadialUpper
    refine ⟨⟨by linarith only [hLower, hRadialLower, hHeight],
      hRadialUpper.trans hUpper.le⟩, mem_univ _, ?_⟩
    simpa only [mem_closedBall, dist_zero_right] using hAxial'.le
  have hClosed : IsClosed (F '' Q) :=
    (hQ.image_of_continuousOn (hF.mono (hQcontrolled.trans hControlledW))).isClosed
  apply Subset.antisymm
  · intro X hX
    exact ⟨hw.image_subset (image_mono hControlledW hX.1), hX.2⟩
  · intro X hX
    have hCore := closure_minimal (image_mono hSmallCore) hClosed (hDense hX)
    exact ⟨image_mono hQcontrolled hCore, hX.2⟩

private theorem continuous_linkDirection_smooth (v : SmoothNormalSection A)
    (hs : ∀ a : Γ, ‖a.val‖ = 1) : Continuous (linkDirection v.val) := by
  rw [continuous_iff_continuousAt]
  intro a
  obtain ⟨i, hi⟩ := A.covers a
  let e := A.param i
  have hSource := e.open_source.mem_nhds (e.map_target hi)
  have hCorrection := (contDiffOn_linkDirection_sub v hs i).continuousOn.continuousAt hSource
  have hParam := (A.smooth_param i 0).continuousOn.continuousAt hSource
  have hF : ContinuousAt (fun z => linkDirection v.val (e z)) (e.symm a) := by
    convert hCorrection.add hParam using 1
    funext z
    exact (sub_add_cancel _ _).symm
  refine (hF.comp (e.continuousAt_symm hi)).congr ?_
  filter_upwards [e.open_target.mem_nhds hi] with a' ha'
  change linkDirection v.val (e (e.symm a')) = linkDirection v.val a'
  rw [e.right_inv ha']

variable {k : ℕ} {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
variable {ε σ : ℝ} {c : Point n}

/-- Controlled coverage follows if the small-height part of the same
annular graph approximates all support points in the solid. -/
theorem SimonAnnularGraph.coversSolid_of_subset_closure_smallGraph
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (hr : 0 < c.1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hDense :
      let Θ := linkDirection (chart.height (b c.2)).val
      let align := fun x => inverseSpineRotation (fderiv ℝ Φ c.2) (x - (Φ c.2, c.2))
      let F := fun p => c.1 • rescaledSimonGraph Θ raw.height p
      (align '' (splitCoords d n '' (weight M).support)) ∩ annularSolid c.1 ⊆
        closure (F '' {p ∈ raw.domain | ‖raw.height p‖ ≤ 1 / 8 ∧ F p ∈ annularSolid c.1})) :
    raw.CoversSolid := by
  have hUnit (a : Γ) : ‖linkDirection (chart.height (b c.2)).val a‖ = 1 := by
    simpa only [mem_sphere, dist_zero_right] using
      linkDirection_mem_sphere (chart.height (b c.2)).val a (hs a)
  have hEq := raw.annulus.image_controlled_inter_eq_of_subset_closure_smallGraph hr
    hUnit (continuous_linkDirection_smooth (chart.height (b c.2)) hs) Subset.rfl hDense
  intro X hX
  exact (hEq.symm.subset hX).1

/-- An almost-everywhere small graph description of the varifold weight in
the aligned solid yields coverage of its entire support there. -/
theorem SimonAnnularGraph.coversSolid_of_ae_mem_smallGraph
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)
    (hr : 0 < c.1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hAE :
      let Θ := linkDirection (chart.height (b c.2)).val
      let F := fun p => c.1 • rescaledSimonGraph Θ raw.height p
      let align := fun X : Vec (d+n) =>
        inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2, c.2))
      ∀ᵐ X ∂(weight M), align X ∈ annularSolid c.1 →
        align X ∈ F '' {p ∈ raw.domain | ‖raw.height p‖ ≤ 1 / 8 ∧ F p ∈ annularSolid c.1}) :
    raw.CoversSolid := by
  let Θ := linkDirection (chart.height (b c.2)).val
  let F (p : UnitAnnulusPhysicalBase Γ n) := c.1 • rescaledSimonGraph Θ raw.height p
  let align (X : Vec (d+n)) :=
    inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2, c.2))
  let U : Set (Vec d × Vec n) := annularSolid c.1
  let I := F '' {p ∈ raw.domain | ‖raw.height p‖ ≤ 1 / 8 ∧ F p ∈ U}
  have hAlign : Continuous align := by
    let L := inverseSpineRotationCLM (fderiv ℝ Φ c.2)
    let translate (X : Vec (d+n)) := splitCoords d n X - (Φ c.2, c.2)
    have hTranslate : Continuous translate := (splitCoords d n).continuous.sub continuous_const
    have hEq : L ∘ translate = align := funext fun X =>
      inverseSpineRotationCLM_apply (fderiv ℝ Φ c.2) (translate X)
    rw [← hEq]
    exact L.continuous.comp hTranslate
  have hU : IsOpen U := (isOpen_lt continuous_const continuous_fst.norm).inter
    ((isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.norm continuous_const))
  have hClosed : IsClosed (align ⁻¹' (closure I ∪ Uᶜ)) :=
    (isClosed_closure.union hU.isClosed_compl).preimage hAlign
  have hFull : align ⁻¹' (closure I ∪ Uᶜ) ∈ ae (weight M) := by
    filter_upwards [hAE] with X hX
    change align X ∈ closure I ∨ align X ∉ U
    by_cases h : align X ∈ U
    · exact Or.inl (subset_closure (hX h))
    · exact Or.inr h
  have hSupport := Measure.support_subset_of_isClosed hClosed hFull
  have hDense :
      ((fun x => inverseSpineRotation (fderiv ℝ Φ c.2) (x - (Φ c.2, c.2))) ''
        (splitCoords d n '' (weight M).support)) ∩ U ⊆ closure I := by
    rintro _ ⟨⟨_, ⟨X, hX, rfl⟩, rfl⟩, hU_X⟩
    rcases hSupport hX with hGraph | hOutside
    · exact hGraph
    · exact (hOutside hU_X).elim
  exact raw.coversSolid_of_subset_closure_smallGraph hr hs hDense

end Schauder.Analyticity
