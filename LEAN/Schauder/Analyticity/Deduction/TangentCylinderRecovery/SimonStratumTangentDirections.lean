import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.SimonControlledAnnularCoverage
import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.SimonLinkFamilyIdentification
import Schauder.Analyticity.GeometricParametrization.SimonInput.SimonWitnessLinkChartSmall
import Schauder.Geometry.Link.Spectral.LinkConeSpanNonflatness
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-! # Tangent directions of the support at the original Simon centers -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff Topology

variable {d l k n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Undo the spine alignment on a direction in split coordinates. -/
noncomputable def simonUnalignDirection (L : Vec n →L[ℝ] Vec d) :
    (Vec d × Vec n) →L[ℝ] Vec (d+n) :=
  (splitCoords d n).symm.toContinuousLinearMap.comp (spineRotationCLM L)

@[simp] theorem simonUnalignDirection_apply (L : Vec n →L[ℝ] Vec d) (p : Vec d × Vec n) :
    simonUnalignDirection L p = (splitCoords d n).symm (spineRotation L p) := by
  simp only [simonUnalignDirection, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    spineRotationCLM_apply]

theorem simonUnalignDirection_injective (L : Vec n →L[ℝ] Vec d) :
    Function.Injective (simonUnalignDirection L) := by
  intro u v huv
  simp only [simonUnalignDirection_apply] at huv
  simpa only [inverseSpineRotation_spineRotation] using
    congrArg (inverseSpineRotation L) ((splitCoords d n).symm.injective huv)

variable {chart : NormalizedLinkChart A k} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ} {σ τ K ε : ℝ}

/-- The unit transverse directions of the deformed link, with bounded axial
components, give tangent directions to the full support at each original Simon
center. Only the forward inclusion of the selected annular graphs is used. -/
theorem SimonData.unalign_linkDirection_axial_mem_tangentConeAt
    (h : SimonData chart M Φ b σ τ K ε bounds) (hσ : 0 < σ)
    {y : Vec n} (hy : y ∈ ball 0 τ) (ξ : Γ) {z : Vec n} (hz : ‖z‖ ≤ 1) :
    simonUnalignDirection (fderiv ℝ Φ y) (linkDirection (chart.height (b y)).val ξ, z) ∈
      tangentConeAt ℝ (weight M).support ((splitCoords d n).symm (Φ y,y)) := by
  have hτ : 0 < τ := dist_nonneg.trans_lt (mem_ball.mp hy)
  let θ := linkDirection (chart.height (b y)).val
  let x := (splitCoords d n).symm (Φ y,y)
  let L := fderiv ℝ Φ y
  let F := simonUnalignDirection L
  let r (i : ℕ) : ℝ := (τ/32) * (1 / ((i : ℝ) + 1))
  have hr (i : ℕ) : 0 < r i := by
    dsimp only [r]
    positivity
  have hr' (i : ℕ) : r i < τ/16 := by
    have hi : 1 ≤ (i : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg i)
    have hc : 1 / ((i : ℝ) + 1) ≤ 1 :=
      (div_le_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hi)
    exact (mul_le_of_le_one_right (div_nonneg hτ.le (by norm_num)) hc).trans_lt
      (by linarith only [hτ])
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, mul_zero] using
      (tendsto_const_nhds (x := τ/32)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  let raw (i : ℕ) : SimonAnnularGraph chart M Φ b bounds ε σ (r i,y) :=
    Classical.choice (h.nonempty_annularGraph (c := (r i,y)) hy (hr i) (hr' i))
  let w (i : ℕ) := (raw i).height (1,ξ,z)
  have hw (i : ℕ) : ‖w i‖ ≤ bounds 2 (1/2) * ε * (r i) ^ σ :=
    (raw i).jets.norm_le_on_base (by norm_num) (by norm_num) (hz.trans_lt (by norm_num))
  have hwLim : Tendsto w atTop (𝓝 0) := squeeze_zero_norm hw <| by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := bounds 2 (1/2) * ε)).mul (hrLim.rpow_const_nhds_zero hσ)
  let D (i : ℕ) := F (θ ξ + w i,z)
  have hFirst : Tendsto (fun i => θ ξ + w i) atTop (𝓝 (θ ξ)) := by
    simpa only [add_zero] using (tendsto_const_nhds (x := θ ξ)).add hwLim
  have hSecond : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
  have hDLim : Tendsto D atTop (𝓝 (F (θ ξ,z))) :=
    (F.continuous.tendsto _).comp (hFirst.prodMk_nhds hSecond)
  have hpoint (i : ℕ) : x + r i • D i ∈ (weight M).support := by
    have hbase : (1,ξ,z) ∈ (raw i).domain :=
      (raw i).annulus.mem_of_unit_bounds (by norm_num) (by norm_num) (hz.trans (by norm_num))
    have hImage := (raw i).annulus.image_subset ⟨(1,ξ,z), hbase, rfl⟩
    obtain ⟨_, ⟨X, hX, rfl⟩, hEq⟩ := hImage
    change inverseSpineRotation L (splitCoords d n X - (Φ y,y)) =
      r i • rescaledSimonGraph θ (raw i).height (1,ξ,z) at hEq
    have hAligned := congrArg (spineRotation L) hEq
    rw [spineRotation_inverseSpineRotation, ← spineRotationCLM_apply, map_smul,
      spineRotationCLM_apply] at hAligned
    have hX' : splitCoords d n X - (Φ y,y) = r i • spineRotation L (θ ξ + w i,z) := by
      simpa only [rescaledSimonGraph, one_smul, w] using hAligned
    have hp : x + r i • D i = X := by
      apply (splitCoords d n).injective
      simp only [map_add, map_smul, x, D, F, simonUnalignDirection_apply,
        ContinuousLinearEquiv.apply_symm_apply, ← hX', add_sub_cancel]
    exact hp.symm ▸ hX
  refine mem_tangentConeAt_of_seq atTop (fun i => (r i)⁻¹) (fun i => r i • D i) ?_
    (Eventually.of_forall hpoint) ?_
  · simpa only [zero_smul] using hrLim.smul hDLim
  · have heq : (fun i => (r i)⁻¹ • (r i • D i)) = D := by
      funext i
      rw [smul_smul, inv_mul_cancel₀ (hr i).ne', one_smul]
    rw [heq]
    exact hDLim

private theorem exists_regular_tangentCone_submodule {N D : ℕ} {S : Set (Vec D)} {x : Vec D}
    (hx : x ∈ regularSet N S) :
    ∃ V : Submodule ℝ (Vec D), tangentConeAt ℝ S x = (V : Set (Vec D)) ∧
      Module.finrank ℝ V = N := by
  obtain ⟨hxS, e, hxT, hSmooth, hInj⟩ := hx
  let p := e.symm ⟨x,hxS⟩
  have hp : p ∈ e.source := e.map_target hxT
  have hpx : (e p).val = x := congrArg Subtype.val (e.right_inv hxT)
  have hF := (hSmooth 1).contDiffAt (e.open_source.mem_nhds hp)
  let L := fderiv ℝ (fun a => (e a).val) p
  refine ⟨L.toLinearMap.range, ?_, ?_⟩
  · rw [← hpx, tangentConeAt_eq_range_chartFDeriv e hp hF (hInj p hp)]
    rfl
  · rw [LinearMap.finrank_range_of_inj (hInj p hp : Function.Injective L.toLinearMap)]
    simp [Vec]

private theorem add_le_finrank_of_link_and_axial_directions {m : ℕ}
    (F : (Vec d × Vec n) →L[ℝ] Vec (d+n)) (hF : Function.Injective F)
    (V : Submodule ℝ (Vec (d+n))) (f : Fin m → Vec d) (hind : LinearIndependent ℝ f)
    (hLink : ∀ i, F (f i,0) ∈ V) (hAxial : ∀ z, F (0,z) ∈ V) :
    m+n ≤ Module.finrank ℝ V := by
  let P := Submodule.span ℝ (Set.range f)
  let W := P.prod (⊤ : Submodule ℝ (Vec n))
  have hP : P ≤ V.comap (F.toLinearMap.comp (LinearMap.inl ℝ (Vec d) (Vec n))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i,rfl⟩
    exact hLink i
  have hW : W.map F.toLinearMap ≤ V := by
    rintro _ ⟨p,hp,rfl⟩
    change F p ∈ V
    have hp₁ : p.1 ∈ P := (Submodule.mem_prod.mp hp).1
    have hsplit : p = (p.1,0) + (0,p.2) := by simp
    rw [hsplit, map_add]
    exact V.add_mem (hP hp₁) (hAxial p.2)
  have hPdim : Module.finrank ℝ P = m := by
    simpa only [P, Fintype.card_fin] using finrank_span_eq_card hind
  have hWdim : Module.finrank ℝ W = m+n := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod, finrank_top, hPdim]
    simp [Vec]
  rw [← hWdim, (Submodule.equivMapOfInjective F.toLinearMap hF W).finrank_eq]
  exact Submodule.finrank_mono hW

/-- A small deformation of a nonflat isolated cone link still contributes too
many independent directions for any original Simon center to be regular. -/
theorem NormalizedLinkChart.exists_parameter_threshold_stratum_singular
    (chart : NormalizedLinkChart A k) (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A) :
    ∃ η : ℝ, 0 < η ∧
      ∀ {σ τ K ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ},
        SimonData chart M Φ b σ τ K ε bounds → 0 < σ →
        ∀ {y : Vec n}, y ∈ ball 0 τ → ‖(b y).val‖ < η →
          (splitCoords d n).symm (Φ y,y) ∉ regularSet (k+n) (weight M).support := by
  obtain ⟨q, δ, hδ, hsample⟩ := exists_independent_link_sample_of_small_perturbation A hl hcone hsphere
  let C := annularChartCover A
  obtain ⟨η, hη, _, hsmall⟩ := chart.exists_ball_linkDirection_sub_lt C hsphere hδ
  refine ⟨η, hη, ?_⟩
  intro σ τ K ε M Φ b bounds h hσ y hy hb hreg
  let θ := linkDirection (chart.height (b y)).val
  have hind : LinearIndependent ℝ (fun i => θ (q i)) := by
    apply hsample θ
    intro i
    obtain ⟨j,p,hp,he⟩ := C.covers (q i)
    have hp' := closedBall_subset_closedBall
      (by linarith only [(C.good j).1] : C.radius j ≤ 2 * C.radius j) (ball_subset_closedBall hp)
    rw [← he, dist_eq_norm]
    exact (hsmall (b y) hb j p hp').1
  obtain ⟨V, hV, hVdim⟩ := exists_regular_tangentCone_submodule hreg
  let F := simonUnalignDirection (fderiv ℝ Φ y)
  have hdir (ξ : Γ) (z : Vec n) (hz : ‖z‖ ≤ 1) : F (θ ξ,z) ∈ V := by
    change F (θ ξ,z) ∈ (V : Set (Vec (d+n)))
    rw [← hV]
    exact h.unalign_linkDirection_axial_mem_tangentConeAt hσ hy ξ hz
  have hAxial (z : Vec n) : F (0,z) ∈ V := by
    let ξ := q ⟨0, by omega⟩
    let s := (‖z‖ + 1)⁻¹
    have hs : 0 < s := inv_pos.mpr (by positivity)
    have hz : ‖s • z‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs.le]
      change (‖z‖ + 1)⁻¹ * ‖z‖ ≤ 1
      rw [inv_mul_eq_div]
      exact (div_le_one (by positivity)).mpr (by linarith only)
    have hsub := V.sub_mem (hdir ξ (s • z) hz) (hdir ξ 0 (by simp))
    rw [← map_sub, Prod.mk_sub_mk, sub_self, sub_zero] at hsub
    have hmul := V.smul_mem s⁻¹ hsub
    rw [← map_smul] at hmul
    simpa only [Prod.smul_mk, smul_zero, smul_smul, inv_mul_cancel₀ hs.ne', one_smul] using hmul
  have hdim := add_le_finrank_of_link_and_axial_directions F
    (simonUnalignDirection_injective _) V (fun i => θ (q i)) hind
    (fun i => hdir (q i) 0 (by simp)) hAxial
  omega

/-- After fixing the cone chart and Simon constant, one excess threshold makes
the entire original Simon graph singular on its original spine ball. -/
theorem NormalizedLinkChart.exists_excess_threshold_stratum_singular
    (chart : NormalizedLinkChart A k) (hsphere : ∀ ξ : Γ, ‖ξ.val‖ = 1)
    (hk : k = l + 1) (hl : 0 < l) (hcone : is_minimal_cone_link A) (K : ℝ) (hK : 0 < K) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ {σ τ ε : ℝ} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
        {b : Vec n → chart.domain} {bounds : ℕ → ℝ → ℝ},
        SimonData chart M Φ b σ τ K ε bounds → 0 < σ → τ ≤ 1 → 0 ≤ ε → ε ≤ ε₀ →
        ∀ {y : Vec n}, y ∈ ball 0 τ →
          (splitCoords d n).symm (Φ y,y) ∉ regularSet (k+n) (weight M).support := by
  obtain ⟨η, hη, hs⟩ := chart.exists_parameter_threshold_stratum_singular (n := n) hsphere hk hl hcone
  refine ⟨η/(2*K), div_pos hη (by positivity), ?_⟩
  intro σ τ ε M Φ b bounds h hσ hτ₁ hε hbound y hy
  have hτ : 0 < τ := dist_nonneg.trans_lt (mem_ball.mp hy)
  have hy₂ : y ∈ ball 0 (2*τ) := ball_subset_ball (by linarith only [hτ]) hy
  have hy₁ : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hy).le.trans hτ₁
  have hsmall : K*ε < η := by
    have he := (le_div_iff₀ (by positivity : 0 < 2*K)).mp hbound
    linarith only [he, hη]
  apply hs h hσ hy
  exact ((h.norm_linkParameter_le hτ hy₂).trans
    (mul_le_of_le_one_right (mul_nonneg hK.le hε) (Real.rpow_le_one (norm_nonneg _) hy₁ hσ.le))).trans_lt hsmall

end Schauder.Analyticity
