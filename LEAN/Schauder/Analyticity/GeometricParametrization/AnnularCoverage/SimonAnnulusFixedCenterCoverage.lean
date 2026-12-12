import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusCollarBall
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonAnnulusSupportMass
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonUniformAnnulusRank
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonWitnessHorizontalThreshold
import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.StationaryTwoSheetMass

/-! # Coverage of the entire aligned solid at a fixed spine point -/

namespace Schauder.Analyticity

open Filter MeasureTheory Metric Set
open scoped Topology

variable {d n l k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- A full-rank controlled graph covers the solid when its nearby graph points
and the near-unit upper mass bound are available at one relative radius. -/
theorem SimonAnnularGraph.coversSolid_of_near_graph_and_mass
    {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
    {b : Vec n → chart.domain} {σ τ ε K : ℝ} {bounds : ℕ → ℝ → ℝ} {ρ : ℝ} {y : Vec n}
    (raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y))
    (hData : SimonData chart M Φ b σ τ K ε bounds) (hM : IsMultiplicityOneStationary (k+n) M)
    (hτ : 0 < τ) (hSlope : K*ε ≤ 1/16) (hy : y ∈ ball 0 (τ/1024))
    (hρ : 0 < ρ) (hρSmall : ρ < τ/1024)
    (hRot : ‖spineRotationCLM (fderiv ℝ Φ y) - 1‖ ≤ 1/32)
    (hk : k = l+1) (hs : ∀ a : Γ, ‖a.val‖ = 1)
    (hHeight : bounds 2 (1/2) * ε * ρ ^ σ ≤ 1/16)
    (hFullRank : ∀ q ∈ witnessParameterRegion Γ n 3, ∃ (i : Fin A.count) (x : Vec l),
      x ∈ (A.param i).source ∧ A.param i x = q.2.1 ∧
        Function.Injective (fderiv ℝ (raw.alignedChart i) (q.1,x,q.2.2)))
    {t : ℝ} (ht : 0 < t) (ht₆₄ : t ≤ 1/64)
    (hNear :
      let p := (splitCoords d n).symm (Φ y,y)
      let L := fderiv ℝ Φ y
      ∀ x ∈ (weight M).support, simonAmbientToAligned L (x-p) ∈ annularSolid ρ →
        ∃ q ∈ witnessParameterRegion Γ n 3,
          let F := ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
          dist x (p + simonAlignedToAmbient L F) < (t/2)*ρ)
    (hMass :
      let p := (splitCoords d n).symm (Φ y,y)
      let L := fderiv ℝ Φ y
      ∀ x ∈ (weight M).support, simonAmbientToAligned L (x-p) ∈ annularSolid ρ →
        (weight M).real (ball x (ρ*t)) <
          (1+(1/2 : ℝ)^(k+n))*(volume : Measure (Vec (k+n))).real (ball 0 1)*(ρ*t)^(k+n)) :
    raw.CoversSolid := by
  let p := (splitCoords d n).symm (Φ y,y)
  let L := fderiv ℝ Φ y
  let F (q : UnitAnnulusPhysicalBase Γ n) :=
    ρ • rescaledSimonGraph (linkDirection (chart.height (b y)).val) raw.height q
  let align (z : Vec (d+n)) := simonAmbientToAligned L (z-p)
  let U := align ⁻¹' annularCollar ρ
  let W := align ⁻¹' ((F '' witnessParameterRegion Γ n 3) ∩ annularCollar ρ)
  have hAlign (z : Vec (d+n)) : align z =
      inverseSpineRotation L (splitCoords d n z - (Φ y,y)) := by
    simp only [align, simonAmbientToAligned, map_sub, p, ContinuousLinearEquiv.apply_symm_apply]
  have hInv (z : Vec (d+n)) : p + simonAlignedToAmbient L (align z) = z := by
    simp only [align, simonAlignedToAmbient, simonAmbientToAligned, spineRotation_inverseSpineRotation,
      ContinuousLinearEquiv.symm_apply_apply]
    abel
  obtain ⟨G,hG,hEq,hRel⟩ := raw.isClopen_controlledImage_on_collar hData hτ hSlope hy hρ hρSmall
    hRot hk hs hHeight hFullRank
  have hAlignEq : align = (fun z => inverseSpineRotation L (splitCoords d n z - (Φ y,y))) :=
    funext hAlign
  rw [← hAlignEq] at hEq hRel
  have hGW : G ∩ U = W := hEq
  have hRelW : IsClopen ((↑) ⁻¹' W : Set ↥((weight M).support ∩ U)) := hRel
  have hU : IsOpen U := by
    have hC : IsOpen (annularCollar (d := d) (n := n) ρ) :=
      (isOpen_lt continuous_const continuous_fst.norm).inter
        ((isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_lt continuous_snd.norm continuous_const))
    have hA : Continuous align := by
      change Continuous (fun z => inverseSpineRotation L (splitCoords d n (z-p)))
      simp only [← inverseSpineRotationCLM_apply]
      exact (inverseSpineRotationCLM L).continuous.comp
        ((splitCoords d n).continuous.comp (continuous_id.sub continuous_const))
    exact hC.preimage hA
  have hW : MeasurableSet W := hGW ▸ hG.measurableSet.inter hU.measurableSet
  rintro _ ⟨⟨_,⟨x,hx,rfl⟩,rfl⟩,hSolid⟩
  have hxSolid : align x ∈ annularSolid ρ := by rwa [hAlign]
  obtain ⟨q,hq,hDist⟩ := hNear x hx hxSolid
  let z := p + simonAlignedToAmbient L (F q)
  have hqDomain : q ∈ raw.domain := raw.annulus.mem_of_unit_bounds hq.1.1 hq.1.2 hq.2.le
  obtain ⟨_,⟨z',hz',rfl⟩,hImage⟩ := raw.annulus.image_subset ⟨q,hqDomain,rfl⟩
  have hImage' : align z' = F q := (hAlign z').trans hImage
  have hz : z ∈ (weight M).support := by
    change p + simonAlignedToAmbient L (F q) ∈ (weight M).support
    rwa [← hImage', hInv]
  have hZAlign : align z = F q := by
    change align (p + simonAlignedToAmbient L (F q)) = F q
    rw [← hImage',hInv]
  have hBall : ball x (ρ/32) ⊆ U := ball_subset_alignedAnnularCollar_of_solid L p hρ le_rfl hxSolid
  have hR : ρ*t < ρ/32 := by
    rw [show ρ/32 = ρ * (1/32) by ring]
    exact mul_lt_mul_of_pos_left (ht₆₄.trans_lt (by norm_num)) hρ
  have hDist' : dist z x < (ρ*t)/2 := by
    change dist x z < (t/2)*ρ at hDist
    rw [dist_comm, show (ρ*t)/2 = (t/2)*ρ by ring]
    exact hDist
  have hzU : z ∈ U := hBall (mem_ball.mpr (hDist'.trans ((half_lt_self (mul_pos hρ ht)).trans hR)))
  have hzW : z ∈ W := ⟨⟨q,hq,hZAlign.symm⟩,hzU⟩
  have hCover := hM.mem_of_clopen_graph_near_unit_mass hU hW hRelW hx ⟨hz,hzU⟩ hzW
    (mul_pos hρ ht) hR hBall hDist'.le
    (hMass x hx hxSolid)
  have hImageX : align x ∈ F '' witnessParameterRegion Γ n 3 := hCover.1
  rwa [hAlign] at hImageX

/-- For each center in the smaller spine ball, every selected controlled
annular graph covers the entire solid at all sufficiently small scales. The
collar gives a common relative margin even at points near the solid boundary. -/
theorem NormalizedLinkChart.exists_excess_threshold_eventually_annularSolid_covered
    (chart : NormalizedLinkChart A k) (hs : ∀ a : Γ, ‖a.val‖ = 1) (hk : k = l+1)
    (K : ℝ) (hK : 0 < K) (bounds : ℕ → ℝ → ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
      {b : Vec n → chart.domain} {σ τ ε : ℝ},
      0 < σ → 0 < τ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
      SimonData chart M Φ b σ τ K ε bounds → IsMultiplicityOneStationary (k+n) M →
      ∀ y ∈ ball (0 : Vec n) (τ/1024),
        ∀ᶠ ρ : ℝ in 𝓝[>] 0, ∀ raw : SimonAnnularGraph chart M Φ b bounds ε σ (ρ,y), raw.CoversSolid := by
  obtain ⟨εr,hεr,hRank⟩ := chart.exists_excess_threshold_controlledAnnulus_fullRank (n := n) hs K hK bounds
  obtain ⟨εs,hεs,hRotation⟩ := exists_simonHorizontalInputThreshold (k := k) d n K hK bounds
    (r := 1) (s := 1/32) (by norm_num) (by norm_num)
  let e := (1/16 : ℝ) / K
  have he : 0 < e := div_pos (by norm_num) hK
  refine ⟨min (min εr εs) e,lt_min (lt_min hεr hεs) he,?_⟩
  intro M Φ b σ τ ε hσ hτ hτ₁ hε hsmall hData hM y hy
  have hyLarge : y ∈ ball (0 : Vec n) τ := ball_subset_ball (by linarith only [hτ]) hy
  have hSlope : K*ε ≤ 1/16 := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (hsmall.trans (min_le_right _ _))
  let p := (splitCoords d n).symm (Φ y,y)
  let L := fderiv ℝ Φ y
  obtain ⟨t₀,ht₀,hMass⟩ := hData.eventually_annularSolid_support_ball_mass_lt hM hσ hk hs hyLarge
    (show 0 < (1/2 : ℝ) ^ (k+n) by positivity)
  let t := min t₀ (1/64)
  have ht : 0 < t := lt_min ht₀ (by norm_num)
  have ht₆₄ : t ≤ 1/64 := min_le_right _ _
  have hNear := hData.eventually_near_controlledAnnularGraph_of_mem_solid hM hσ hs hyLarge (half_pos ht)
  filter_upwards [hNear,hMass,Ioo_mem_nhdsGT (show 0 < τ/1024 by positivity)]
    with ρ hNearρ hMassρ hρ raw
  have hρ' : ρ < τ/16 := hρ.2.trans_le (by linarith only [hτ])
  let c : SimonAnnularCenter n τ := ⟨(ρ,y),⟨⟨hρ.1,hρ'⟩,hyLarge⟩⟩
  obtain ⟨hHeight,hFullRank⟩ := hRank hσ.le hτ hτ₁ hε
    ((hsmall.trans (min_le_left _ _)).trans (min_le_left _ _)) hData c raw
  have hRot := (hRotation chart M Φ b σ τ ε hσ.le hτ hτ₁ hε
    ((hsmall.trans (min_le_left _ _)).trans (min_le_right _ _)) hData y hyLarge ρ hρ.1 hρ').2.1
  exact raw.coversSolid_of_near_graph_and_mass hData hM hτ hSlope hy hρ.1 hρ.2 hRot
    hk hs hHeight hFullRank ht ht₆₄ (hNearρ raw)
    (fun x hx hSolid => hMassρ x hx hSolid t ht (min_le_left _ _))

end Schauder.Analyticity
