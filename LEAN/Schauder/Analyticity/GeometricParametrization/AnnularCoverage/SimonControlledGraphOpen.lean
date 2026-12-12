import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledGraphClosed
import Schauder.Analyticity.Foundations.ModelCone.RegularImageOpen

/-! # The controlled annular graph in the relative topology of the regular support -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped ContDiff Topology

variable {l d k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)}
variable {Φ : Vec n → Vec d} {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ}
variable {ε σ : ℝ} {c : Point n}

namespace SimonAnnularGraph

variable (raw : SimonAnnularGraph chart M Φ b bounds ε σ c)

/-- The selected graph in aligned coordinates in one angular link chart. -/
noncomputable def alignedChart (i : Fin A.count) (p : ℝ × Vec l × Vec n) : Vec d × Vec n :=
  c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height
    (p.1,A.param i p.2.1,p.2.2)

private theorem contDiffAt_alignedChart (hs : ∀ a : Γ, ‖a.val‖ = 1) (i : Fin A.count)
    {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source)
    (hpW : (p.1,A.param i p.2.1,p.2.2) ∈ raw.domain) :
    ContDiffAt ℝ ∞ (raw.alignedChart i) p := by
  let v := chart.height (b c.2)
  let θ (x : Vec l) := linkDirection v.val (A.param i x)
  have hN := (A.param i).open_source.mem_nhds hp
  have hθ : ContDiffAt ℝ ∞ θ p.2.1 := by
    have h := ((contDiffOn_linkDirection_sub v hs i).contDiffAt hN).add
      ((contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt hN)
    simpa only [θ, v, Pi.add_apply, sub_add_cancel] using h
  have hProj : ContDiffAt ℝ ∞ (fun q : ℝ × Vec l × Vec n => q.2.1) p := contDiffAt_snd.fst
  have hAngle : ContDiffAt ℝ ∞ (fun q : ℝ × Vec l × Vec n => θ q.2.1) p :=
    ContDiffAt.fun_comp (g := θ) (f := fun q : ℝ × Vec l × Vec n => q.2.1) p hθ hProj
  have hB := (contDiffAt_fst.smul hAngle).add (raw.annulus.chart_contDiffAt i hp hpW)
  exact (hB.prodMk contDiffAt_snd.snd).const_smul c.1

/-- A full-rank controlled chart is relatively open in any open region
where the support is regular. The region may extend beyond the witness's solid. -/
theorem controlledImage_inter_region_mem_nhdsWithin_of_fullRank
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1) (i : Fin A.count)
    {U : Set (Vec d × Vec n)} (hU : IsOpen U)
    (hRegU :
      let align := fun z => inverseSpineRotation (fderiv ℝ Φ c.2) (z - (Φ c.2,c.2))
      (align '' (splitCoords d n '' (weight M).support)) ∩ U ⊆
        align '' (splitCoords d n '' regularSet (k+n) (weight M).support))
    {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source)
    (hpCtrl : (p.1,A.param i p.2.1,p.2.2) ∈ witnessParameterRegion Γ n 3)
    (hpU : raw.alignedChart i p ∈ U)
    (hi : Function.Injective (fderiv ℝ (raw.alignedChart i) p)) {X : Vec (d+n)}
    (hX : inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2,c.2)) = raw.alignedChart i p) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ U) ∈ 𝓝[(weight M).support] X := by
  intro F align
  let C := witnessParameterRegion Γ n 3
  let pull (q : ℝ × Vec l × Vec n) := (q.1,A.param i q.2.1,q.2.2)
  let L := ((splitCoords d n).symm.toContinuousLinearMap).comp (spineRotationCLM (fderiv ℝ Φ c.2))
  let x₀ := (splitCoords d n).symm (Φ c.2,c.2)
  let f (z : Vec d × Vec n) := L z + x₀
  let G (q : ℝ × Vec l × Vec n) := f (raw.alignedChart i q)
  have hf_align (Y : Vec (d+n)) : f (align Y) = Y := by
    apply (splitCoords d n).injective
    change splitCoords d n (L (align Y) + x₀) = _
    rw [map_add]
    simp only [L, align, x₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, spineRotationCLM_apply, spineRotation_inverseSpineRotation,
      sub_add_cancel]
  have halign_f (z : Vec d × Vec n) : align (f z) = z := by
    change inverseSpineRotation _ (splitCoords d n (L z + x₀) - _) = z
    rw [map_add]
    simp only [L, x₀, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, spineRotationCLM_apply, add_sub_cancel_right,
      inverseSpineRotation_spineRotation]
  have hL : Function.Injective L := by
    intro x y he
    exact (halign_f x).symm.trans ((congrArg align (congrArg (· + x₀) he)).trans (halign_f y))
  have hCtrlW (q : UnitAnnulusPhysicalBase Γ n) (hq : q ∈ C) : q ∈ raw.domain :=
    raw.annulus.mem_of_unit_bounds hq.1.1 hq.1.2 hq.2.le
  have hF : ContDiffAt ℝ ∞ (raw.alignedChart i) p := raw.contDiffAt_alignedChart hs i hp (hCtrlW _ hpCtrl)
  have hG : ContDiffAt ℝ 1 G p := (L.contDiff.contDiffAt.comp p (hF.of_le (by simp))).add contDiffAt_const
  have hDG : fderiv ℝ G p = L.comp (fderiv ℝ (raw.alignedChart i) p) := by
    change fderiv ℝ (fun q => (L ∘ raw.alignedChart i) q + x₀) p = _
    rw [fderiv_add_const]
    exact L.fderiv_comp_left (hF.differentiableAt (by simp))
  have hGi : Function.Injective (fderiv ℝ G p) := hDG.symm ▸ hL.comp hi
  have hC : IsOpen C := (isOpen_Ioo.preimage continuous_fst).inter
    (isOpen_lt continuous_snd.snd.norm continuous_const)
  have hAngle : ContinuousAt (fun q : ℝ × Vec l × Vec n => A.param i q.2.1) p :=
    ((A.param i).continuousAt hp).comp (f := fun q : ℝ × Vec l × Vec n => q.2.1) continuousAt_snd.fst
  have hPull : ContinuousAt pull p := continuousAt_fst.prodMk (hAngle.prodMk continuousAt_snd.snd)
  have hNear : ∀ᶠ q in 𝓝 p, pull q ∈ C ∧ raw.alignedChart i q ∈ U :=
    (hPull.eventually_mem (hC.mem_nhds hpCtrl)).and (hF.continuousAt.eventually_mem (hU.mem_nhds hpU))
  have hReg (q : ℝ × Vec l × Vec n) (hq : pull q ∈ C) (hqU : raw.alignedChart i q ∈ U) :
      G q ∈ regularSet (k+n) (weight M).support := by
    have hZ := raw.annulus.image_subset ⟨pull q,hCtrlW _ hq,rfl⟩
    obtain ⟨Z,⟨Y,hY,rfl⟩,hE⟩ := hRegU ⟨hZ,hqU⟩
    change align Y = raw.alignedChart i q at hE
    change f (raw.alignedChart i q) ∈ regularSet (k+n) (weight M).support
    rw [← hE, hf_align]
    exact hY
  have hDim : Module.finrank ℝ (ℝ × Vec l × Vec n) = k+n := by
    simp only [Vec, Module.finrank_prod, Module.finrank_self, finrank_euclideanSpace_fin]
    omega
  have hMap := map_nhds_eq_nhdsWithin_of_fullRank hDim hG hGi
    (hNear.mono fun q hq => (hReg q hq.1 hq.2).choose) (hReg p hpCtrl hpU)
  have hGX : G p = X := by
    change f (raw.alignedChart i p) = X
    rw [← hX, hf_align]
  rw [hGX] at hMap
  rw [← hMap]
  change ∀ᶠ q in 𝓝 p, align (G q) ∈ (F '' C) ∩ U
  filter_upwards [hNear] with q hq
  change align (f (raw.alignedChart i q)) ∈ (F '' C) ∩ U
  rw [halign_f]
  exact ⟨⟨pull q,hq.1,rfl⟩,hq.2⟩

/-- At a full-rank point in the annular solid, the controlled image is a
relative neighborhood in the original support. -/
theorem controlledImage_inter_solid_mem_nhdsWithin_of_fullRank
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1) (i : Fin A.count)
    {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source)
    (hpCtrl : (p.1,A.param i p.2.1,p.2.2) ∈ witnessParameterRegion Γ n 3)
    (hpSolid : raw.alignedChart i p ∈ annularSolid c.1)
    (hi : Function.Injective (fderiv ℝ (raw.alignedChart i) p)) {X : Vec (d+n)}
    (hX : inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n X - (Φ c.2,c.2)) = raw.alignedChart i p) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1) ∈ 𝓝[(weight M).support] X := by
  have hU : IsOpen (annularSolid (d := d) (n := n) c.1) :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  exact raw.controlledImage_inter_region_mem_nhdsWithin_of_fullRank hk hs i hU raw.annulus.reg
    hp hpCtrl hpSolid hi hX

/-- The selected controlled image in an open regular region is open relative
to the full support. It suffices to check one full-rank chart at each point. -/
theorem isOpen_preimage_controlledImage_inter_region_of_fullRank
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    {U : Set (Vec d × Vec n)} (hU : IsOpen U)
    (hRegU :
      let align := fun z => inverseSpineRotation (fderiv ℝ Φ c.2) (z - (Φ c.2,c.2))
      (align '' (splitCoords d n '' (weight M).support)) ∩ U ⊆
        align '' (splitCoords d n '' regularSet (k+n) (weight M).support))
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2))) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    IsOpen ((↑) ⁻¹' (align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ U)) :
      Set ↥((weight M).support)) := by
  intro F align
  apply isOpen_iff_mem_nhds.mpr
  intro X hX
  change align X.val ∈ (F '' witnessParameterRegion Γ n 3) ∩ U at hX
  obtain ⟨⟨p,hp,he⟩,hIn⟩ := hX
  obtain ⟨i,x,hx,hAngle,hi⟩ := hRank p hp
  let q : ℝ × Vec l × Vec n := (p.1,x,p.2.2)
  have hfp : raw.alignedChart i q = F p := by
    change F (p.1,A.param i x,p.2.2) = F p
    rw [hAngle]
  have hq : (q.1,A.param i q.2.1,q.2.2) ∈ witnessParameterRegion Γ n 3 := by
    change (p.1,A.param i x,p.2.2) ∈ witnessParameterRegion Γ n 3
    rw [hAngle]
    exact hp
  have hqIn : raw.alignedChart i q ∈ U := by rwa [hfp,he]
  have hm := raw.controlledImage_inter_region_mem_nhdsWithin_of_fullRank hk hs i hU hRegU hx hq
    hqIn hi (he.symm.trans hfp.symm)
  change align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ U) ∈ map Subtype.val (𝓝 X)
  rwa [map_nhds_subtype_val]

/-- The selected controlled image in the aligned solid is relatively open. -/
theorem isOpen_preimage_controlledImage_inter_solid_of_fullRank
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2))) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    IsOpen ((↑) ⁻¹' (align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)) :
      Set ↥((weight M).support)) := by
  have hU : IsOpen (annularSolid (d := d) (n := n) c.1) :=
    (isOpen_lt continuous_const continuous_fst.norm).inter
      ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
  exact raw.isOpen_preimage_controlledImage_inter_region_of_fullRank hk hs hU raw.annulus.reg hRank

/-- At the witness's height threshold, full rank makes the closed representative
of the controlled graph relatively clopen inside the solid. -/
theorem exists_isClosed_isClopen_controlledImage_on_solid_of_fullRank
    (hk : k = l+1) (hr : 0 < c.1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hsmall : bounds 2 (1/2) * ε * c.1 ^ σ ≤ 1/8)
    (hRank : ∀ p ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = p.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (p.1,x,p.2.2))) :
    let F (z : UnitAnnulusPhysicalBase Γ n) :=
      c.1 • rescaledSimonGraph (linkDirection (chart.height (b c.2)).val) raw.height z
    let align (Y : Vec (d+n)) :=
      inverseSpineRotation (fderiv ℝ Φ c.2) (splitCoords d n Y - (Φ c.2,c.2))
    let U := align ⁻¹' annularSolid c.1
    ∃ G : Set (Vec (d+n)), IsClosed G ∧
      G ∩ U = align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1) ∧
      IsClopen ((↑) ⁻¹' G : Set ↥((weight M).support ∩ U)) := by
  intro F align U
  obtain ⟨G,hG,hEq⟩ := raw.exists_isClosed_controlledImage_on_solid hr hs hsmall
  refine ⟨G,hG,hEq,⟨hG.preimage continuous_subtype_val,?_⟩⟩
  let ι (X : ↥((weight M).support ∩ U)) : ↥((weight M).support) := ⟨X.val,X.property.1⟩
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  have hOpen := raw.isOpen_preimage_controlledImage_inter_solid_of_fullRank hk hs hRank
  have ho : IsOpen (ι ⁻¹' ((↑) ⁻¹' (align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)))) :=
    hOpen.preimage hι
  convert ho using 1
  ext X
  change X.val ∈ G ↔ X.val ∈ align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularSolid c.1)
  rw [← hEq]
  exact ⟨fun h => ⟨h,X.property.2⟩,fun h => h.1⟩

end SimonAnnularGraph
end Schauder.Analyticity

