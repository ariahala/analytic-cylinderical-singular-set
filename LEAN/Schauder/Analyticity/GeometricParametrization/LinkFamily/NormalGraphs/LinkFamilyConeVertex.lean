import Schauder.Analyticity.Foundations.ModelCone.RegularChartTangentPlane
import Schauder.Geometry.Link.Spectral.LinkConeSpanNonflatness
import Mathlib.Analysis.Calculus.TangentCone.Seq

/-! # Isolated vertices of spherical link cones -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

variable {d l : ℕ} {Γ : Set (Vec d)}

private noncomputable def radialConePolarHomeomorph
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    Ioi (0 : ℝ) × Γ ≃ₜ {x : radialCone Γ // x.val ≠ 0} where
  toFun z :=
    ⟨⟨z.1.val • z.2.val, Or.inr ⟨z.1.val, z.2, z.1.property, rfl⟩⟩, by
      intro hz
      have h := congrArg norm hz
      rw [norm_smul, Real.norm_of_nonneg z.1.property.le, hsphere, mul_one, norm_zero] at h
      exact z.1.property.ne' h⟩
  invFun x :=
    (⟨‖x.val.val‖, norm_pos_iff.mpr x.property⟩,
      ⟨NormedSpace.normalize x.val.val, (mem_radialCone_iff_normalize_mem hsphere x.property).mp
        x.val.property⟩)
  left_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      simp [norm_smul, Real.norm_of_nonneg z.1.property.le, hsphere]
    · apply Subtype.ext
      exact (NormedSpace.normalize_smul_of_pos z.1.property z.2.val).trans
        (NormedSpace.normalize_eq_self_of_norm_eq_one (hsphere z.2))
  right_inv x := Subtype.ext (Subtype.ext (NormedSpace.norm_smul_normalize x.val.val))
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := by
    let f : {x : radialCone Γ // x.val ≠ 0} → Vec d := fun x => x.val.val
    have hf : Continuous f := continuous_subtype_val.comp continuous_subtype_val
    refine (hf.norm.subtype_mk _).prodMk (?_ : Continuous (fun x => (⟨_, _⟩ : Γ)))
    apply Continuous.subtype_mk
    exact (hf.norm.inv₀ (fun x => norm_ne_zero_iff.mpr x.property)).smul hf

private theorem injective_radial_chart_fderiv (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {i : Fin A.count} {r : ℝ} (hr : 0 < r)
    {p : Vec l} (hp : p ∈ (A.param i).source) :
    Function.Injective (fderiv ℝ (fun z : ℝ × Vec l => z.1 • (A.param i z.2).val) (r, p)) := by
  let f (q : Vec l) := (A.param i q).val
  let F (z : ℝ × Vec l) := z.1 • f z.2
  let fst := ContinuousLinearMap.fst ℝ ℝ (Vec l)
  let snd := ContinuousLinearMap.snd ℝ ℝ (Vec l)
  let J := fderiv ℝ f p
  have hf : HasFDerivAt f J p :=
    ((A.smooth_param i 1).contDiffAt ((A.param i).open_source.mem_nhds hp)).differentiableAt
      (by norm_num) |>.hasFDerivAt
  have hfst : HasFDerivAt (Prod.fst : ℝ × Vec l → ℝ) fst (r, p) := fst.hasFDerivAt
  have hfsnd : HasFDerivAt (f ∘ (Prod.snd : ℝ × Vec l → Vec l)) (J.comp snd) (r, p) :=
    hf.comp (r, p) snd.hasFDerivAt
  have hF : HasFDerivAt F (r • J.comp snd + fst.smulRight (f p)) (r, p) :=
    hfst.smul hfsnd
  change Function.Injective (fderiv ℝ F (r, p))
  rw [hF.fderiv]
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨a, v⟩ hz
  change r • J v + a • f p = 0 at hz
  have ha := congrArg (fun w => ⟪f p, w⟫_ℝ) hz
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    A.inner_chartDerivative_radial_eq_zero hsphere hp v, real_inner_self_eq_norm_sq,
    show ‖f p‖ = 1 from hsphere (A.param i p), inner_zero_right] at ha
  have ha0 : a = 0 := by simpa using ha
  have hv : J v = 0 := by
    simpa [ha0, hr.ne'] using hz
  have hv0 : v = 0 := A.regular_param i p hp (hv.trans (map_zero J).symm)
  simp [ha0, hv0]

/-- Every point of a smooth spherical link cone away from its vertex has a
smooth embedded chart of the expected dimension. -/
theorem is_smooth_embedded_point_radialCone (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (x : radialCone Γ) (hx : x.val ≠ 0) :
    is_smooth_embedded_point (l + 1) x := by
  let P := radialConePolarHomeomorph hsphere
  let z := P.symm ⟨x, hx⟩
  obtain ⟨i, hi⟩ := A.covers z.2
  let pos : TopologicalSpace.Opens ℝ := ⟨Ioi 0, isOpen_Ioi⟩
  let nz : TopologicalSpace.Opens (radialCone Γ) :=
    ⟨{x | x.val ≠ 0}, isOpen_ne.preimage continuous_subtype_val⟩
  let er : OpenPartialHomeomorph ℝ (Ioi (0 : ℝ)) :=
    (pos.openPartialHomeomorphSubtypeCoe ⟨z.1⟩).symm
  let eo := nz.openPartialHomeomorphSubtypeCoe ⟨⟨x, hx⟩⟩
  let T : Vec (l + 1) ≃L[ℝ] ℝ × Vec l := by
    rw [Nat.add_comm]
    exact (EuclideanSpace.finAddEquivProd :
      Vec (1 + l) ≃L[ℝ] Vec 1 × Vec l).trans
      ((PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).prodCongr
        (ContinuousLinearEquiv.refl ℝ (Vec l)))
  let e := (T.toHomeomorph.toOpenPartialHomeomorph.trans
    ((er.prod (A.param i)).transHomeomorph P)).trans eo
  have her : er.source = Ioi (0 : ℝ) :=
    pos.openPartialHomeomorphSubtypeCoe_target ⟨z.1⟩
  have her_val {r : ℝ} (hr : r ∈ er.source) : (er r).val = r :=
    (pos.openPartialHomeomorphSubtypeCoe ⟨z.1⟩).right_inv hr
  have hsource : e.source = T ⁻¹' (Ioi 0 ×ˢ (A.param i).source) := by
    simp [e, her, eo]
  have hchart : EqOn (fun q => (e q).val)
      (fun q => (T q).1 • (A.param i (T q).2).val) e.source := by
    intro q hq
    have hr : (T q).1 ∈ er.source := by
      rw [her]
      exact (hsource ▸ hq).1
    change (er (T q).1).val • (A.param i (T q).2).val = _
    rw [her_val hr]
  have htgt : x ∈ e.target := by
    let q := T.symm (z.1.val, (A.param i).symm z.2)
    have hTq : T q = (z.1.val, (A.param i).symm z.2) := T.apply_symm_apply _
    have hq : q ∈ e.source := by
      rw [hsource]
      change T q ∈ Ioi 0 ×ˢ (A.param i).source
      rw [hTq]
      exact ⟨z.1.property, (A.param i).map_target hi⟩
    have heq : e q = x := by
      apply Subtype.ext
      change (fun u => (e u).val) q = x.val
      rw [hchart hq]
      change (T q).1 • (A.param i (T q).2).val = x.val
      rw [hTq, (A.param i).right_inv hi]
      exact congrArg (fun t : {x : radialCone Γ // x.val ≠ 0} => t.val.val)
        (P.apply_symm_apply ⟨x, hx⟩)
    rw [← heq]
    exact e.map_source hq
  refine ⟨e, htgt, ?_, ?_⟩
  · intro j
    apply ContDiffOn.congr _ hchart
    rw [hsource]
    exact T.contDiff.contDiffOn.fst.smul
      ((A.smooth_param i j).comp T.contDiff.contDiffOn.snd fun _ h => h.2)
  · intro q hq
    have hp : T q ∈ Ioi (0 : ℝ) ×ˢ (A.param i).source := by
      rw [hsource] at hq
      exact hq
    rw [Filter.EventuallyEq.fderiv_eq (hchart.eventuallyEq_of_mem (e.open_source.mem_nhds hq))]
    change Function.Injective (fderiv ℝ
      ((fun z : ℝ × Vec l => z.1 • (A.param i z.2).val) ∘ T) q)
    rw [T.comp_right_fderiv]
    exact (injective_radial_chart_fderiv A hsphere hp.1 hp.2).comp T.injective

/-- A spherical link with more independent directions than the cone dimension
has an isolated singular vertex. -/
theorem has_isolated_cone_vertex_of_independent_link_sample (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (f : Fin (l + 2) → Γ)
    (hind : LinearIndependent ℝ (fun i => (f i).val)) : has_isolated_cone_vertex l Γ := by
  refine ⟨is_smooth_embedded_point_radialCone A hsphere, ?_⟩
  rintro ⟨e, he, hSmooth, hInj⟩
  let p := e.symm ⟨0, mem_insert 0 _⟩
  have hp : p ∈ e.source := e.map_target he
  have hp0 : (e p).val = 0 := congrArg Subtype.val (e.right_inv he)
  let D := fderiv ℝ (fun q => (e q).val) p
  have htan : tangentConeAt ℝ (radialCone Γ) 0 = (D.toLinearMap.range : Set (Vec d)) := by
    rw [← hp0, tangentConeAt_eq_range_chartFDeriv e hp
      ((hSmooth 1).contDiffAt (e.open_source.mem_nhds hp)) (hInj p hp)]
    rfl
  have hf (i : Fin (l + 2)) : (f i).val ∈ D.toLinearMap.range := by
    rw [← SetLike.mem_coe, ← htan]
    let r (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    refine mem_tangentConeAt_of_seq atTop (fun n => (r n)⁻¹)
      (fun n => r n • (f i).val) ?_ (Eventually.of_forall fun n => ?_) ?_
    · simpa only [zero_smul] using hr0.smul (tendsto_const_nhds (x := (f i).val))
    · rw [zero_add]
      exact Or.inr ⟨r n, f i, hr n, rfl⟩
    · have hseq : (fun n => (r n)⁻¹ • (r n • (f i).val)) = fun _ => (f i).val := by
        funext n
        rw [smul_smul, inv_mul_cancel₀ (hr n).ne', one_smul]
      rw [hseq]
      exact tendsto_const_nhds
  have hle : Submodule.span ℝ (range (fun i => (f i).val)) ≤ D.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact hf i
  have hdim := Submodule.finrank_mono hle
  rw [finrank_span_eq_card hind, Fintype.card_fin,
    LinearMap.finrank_range_of_inj (hInj p hp)] at hdim
  simp [Vec] at hdim

end Schauder.Analyticity
