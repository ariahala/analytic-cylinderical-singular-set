import Schauder.Geometry.Link.Charts.LinkIntrinsicAtlas
import Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
import Schauder.Geometry.Link.Jacobi.LinkJacobiGreen
import Schauder.Geometry.Link.Jacobi.LinkRepresentedJacobiGraphSymmetry

/-! The shifted Jacobi energy is equivalent to the geometric first-order Sobolev norm. -/

namespace Schauder

open Bundle MeasureTheory
open scoped ContDiff InnerProductSpace Manifold

variable {l d : ℕ} {Γ : Set (Vec d)}

open private sum_setIntegral_link_cells from
  Schauder.Geometry.Link.Jacobi.LinkRepresentedJacobiGraphSymmetry

private theorem integrable_continuous_link (A : LinkAtlas l Γ) {f : Γ → ℝ}
    (hf : Continuous f) : Integrable f A.riemannianVolume := by
  let _ := A.chartedSpace
  let _ := A.isManifold
  let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  let _ : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  let _ := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  let _ := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  let : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem sum_chartCellIntegral_eq_integral (A : LinkAtlas l Γ) {f : Γ → ℝ}
    (hf : Integrable f A.riemannianVolume) :
    (∑ i : Fin A.count, ∫ p in A.integrationCell i,
      Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)
      ∂(volume : Measure (Vec l))) = ∫ θ, f θ ∂A.riemannianVolume := by
  calc
    _ = ∑ i : Fin A.count, ∫ θ in (A.param i) '' A.integrationCell i,
        f θ ∂A.riemannianVolume := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (A.setIntegral_riemannianVolume_param_image
        (A.measurableSet_integrationCell i) (fun _ hp => hp.1) f).symm
    _ = _ := sum_setIntegral_link_cells A f hf

private theorem linkSobolevNormSq_one_eq (A : LinkAtlas l Γ) (u : SmoothNormalSection A) :
    linkSobolevNormSq A 1 u =
      (∫ θ, ‖(u.val θ).val‖ ^ 2 ∂A.riemannianVolume) +
      ∑ i : Fin A.count, ∫ p in A.integrationCell i,
        Real.sqrt (linkChartMetric (A.param i) p).det *
          (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
        ∂(volume : Measure (Vec l)) := by
  have h₀ (i : Fin A.count) (p : Vec l) :
      linkChartJetDensity (A.param i) u.val 0 p =
        Real.sqrt (linkChartMetric (A.param i) p).det * ‖(u.val ((A.param i) p)).val‖ ^ 2 := by
    simp [linkChartJetDensity, linkChartJet, mul_comm]
  have h₁ (i : Fin A.count) {p : Vec l} (hp : p ∈ (A.param i).source) :
      linkChartJetDensity (A.param i) u.val 1 p =
        Real.sqrt (linkChartMetric (A.param i) p).det *
          (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2) := by
    dsimp only [linkChartJetDensity]
    rw [← A.sum_norm_sq_linkFrameJet hp u.val 1, mul_comm]
    congr 1
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin d)) _ _ fun a => ?_
    have ha : (fun _ : Fin 1 => (Equiv.funUnique (Fin 1) (Fin d)) a) = a :=
      funext fun j => congrArg a (Subsingleton.elim _ j)
    rw [ha]
  let _ := A.chartedSpace
  have hu : Continuous (fun θ : Γ => (u.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A u).continuous
  unfold linkSobolevNormSq
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp_rw [h₀]
  have hmass : Continuous (fun θ : Γ => ‖(u.val θ).val‖ ^ 2) := hu.norm.pow 2
  rw [sum_chartCellIntegral_eq_integral A (integrable_continuous_link A hmass)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact setIntegral_congr_fun (A.measurableSet_integrationCell i) fun p hp => h₁ i hp.1

set_option maxHeartbeats 1800000 in
private theorem exists_shiftedJacobi_orderOne_energy_comparison (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ shift : ℝ, 1 ≤ shift ∧ ∀ (u v : SmoothNormalSection A),
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤ shift * linkSobolevNormSq A 1 u := by
  classical
  obtain ⟨C, hC, hPbound⟩ := A.exists_linkJacobi_potential_pairing_bound hsphere
  let shift := C + 1
  have hshift : 1 ≤ shift := by dsimp [shift]; linarith only [hC]
  refine ⟨shift, hshift, fun u v hv => ?_⟩
  let _ := A.chartedSpace
  let U (θ : Γ) := (u.val θ).val
  let V (θ : Γ) := (v.val θ).val
  let E (θ : Γ) := ⟪U θ, V θ⟫_ℝ
  let M (θ : Γ) := ‖U θ‖ ^ 2
  choose B hB hBc using fun a b : Fin d => A.exists_continuous_linkSecondFormFrame hsphere a b
  let P (θ : Γ) := ∑ a : Fin d, ∑ b : Fin d, ⟪B a b θ, U θ⟫_ℝ ^ 2
  have hU : Continuous U := (SmoothNormalSection.contMDiff_ambient A u).continuous
  have hV : Continuous V := (SmoothNormalSection.contMDiff_ambient A v).continuous
  have hE : Continuous E := hU.inner hV
  have hM : Continuous M := hU.norm.pow 2
  have hP : Continuous P := continuous_finsetSum _ fun a _ =>
    continuous_finsetSum _ fun b _ => ((hB a b).inner hU).pow 2
  have hEint := integrable_continuous_link A hE
  have hMint := integrable_continuous_link A hM
  have hPint := integrable_continuous_link A hP
  have hPnonneg : ∀ θ : Γ, 0 ≤ P θ := fun θ =>
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _
  have hPupper (θ : Γ) : P θ ≤ C * M θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
    have he : (A.param i) p.val = θ := (A.param i).right_inv hi
    rw [← he]
    simpa only [P, M, hBc _ _ i p] using hPbound i p (U ((A.param i) p.val))
  let grad := ∑ i : Fin A.count, ∫ p in A.integrationCell i,
    Real.sqrt (linkChartMetric (A.param i) p).det *
      (∑ a : Fin d, ‖linkFrameJet (A.param i) u.val 1 (fun _ => a) p‖ ^ 2)
    ∂(volume : Measure (Vec l))
  have hgrad_nonneg : 0 ≤ grad := by
    refine Finset.sum_nonneg fun i _ => integral_nonneg fun p => ?_
    exact mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hgrad : grad = (∫ θ, E θ ∂A.riemannianVolume) -
      shift * (∫ θ, M θ ∂A.riemannianVolume) + ∫ θ, P θ ∂A.riemannianVolume := by
    let f (θ : Γ) := E θ - shift * M θ + P θ
    calc
      grad = ∑ i : Fin A.count, ∫ p in A.integrationCell i,
          Real.sqrt (linkChartMetric (A.param i) p).det * f ((A.param i) p)
          ∂(volume : Measure (Vec l)) := by
        refine (A.integral_linkJacobiAt_rough_energy hsphere u).trans ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        refine setIntegral_congr_fun (A.measurableSet_integrationCell i) fun p hp => ?_
        rw [dite_eq_left hp.1]
        let q : (A.param i).source := ⟨p, hp.1⟩
        let θ := (A.param i) q.val
        change Real.sqrt (linkChartMetric (A.param i) p).det *
            (-⟪U θ, linkJacobiAt A u i q⟫_ℝ +
              ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i q a b, U θ⟫_ℝ ^ 2) = _
        have hp' : P θ = ∑ a : Fin d, ∑ b : Fin d, ⟪linkSecondFormFrame A i q a b, U θ⟫_ℝ ^ 2 := by
          dsimp only [P, θ]
          simp only [hBc _ _ i q]
        rw [← hp']
        congr 1
        change -⟪U θ, linkJacobiAt A u i q⟫_ℝ + P θ = E θ - shift * M θ + P θ
        have hv' : V θ = shift • U θ - linkJacobiAt A u i q := hv i q
        simp only [E, M, hv', inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      _ = ∫ θ, f θ ∂A.riemannianVolume := sum_chartCellIntegral_eq_integral A
        (integrable_continuous_link A ((hE.sub (continuous_const.mul hM)).add hP))
      _ = _ := by
        dsimp only [f]
        have hsub : Integrable (fun θ => E θ - shift * M θ) A.riemannianVolume :=
          hEint.sub (hMint.const_mul shift)
        rw [integral_add hsub hPint,
          integral_sub hEint (hMint.const_mul shift), integral_const_mul]
  have hP_le : (∫ θ, P θ ∂A.riemannianVolume) ≤ C * ∫ θ, M θ ∂A.riemannianVolume := by
    rw [← integral_const_mul]
    exact integral_mono hPint (hMint.const_mul C) hPupper
  have hP_ge : 0 ≤ ∫ θ, P θ ∂A.riemannianVolume := integral_nonneg hPnonneg
  have hgrad_le := mul_le_mul_of_nonneg_right hshift hgrad_nonneg
  rw [linkSobolevNormSq_one_eq]
  change (∫ θ, M θ ∂A.riemannianVolume) + grad ≤ (∫ θ, E θ ∂A.riemannianVolume) ∧
    (∫ θ, E θ ∂A.riemannianVolume) ≤ shift * ((∫ θ, M θ ∂A.riemannianVolume) + grad)
  constructor
  · dsimp only [shift] at hgrad
    linarith only [hgrad, hP_le]
  · rw [mul_add]
    linarith only [hgrad, hP_ge, one_mul grad ▸ hgrad_le]

/-- A single shift works in every atlas for the two first-order energy bounds. -/
theorem exists_uniform_shiftedJacobi_orderOne_energy_comparison
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) :
    ∃ shift : ℝ, 1 ≤ shift ∧ ∀ (A : LinkAtlas l Γ) (u v : SmoothNormalSection A),
      (∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
        shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p) →
      linkSobolevNormSq A 1 u ≤ (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ∧
      (∫ θ, ⟪(u.val θ).val, (v.val θ).val⟫_ℝ ∂A.riemannianVolume) ≤ shift * linkSobolevNormSq A 1 u := by
  classical
  by_cases h : Nonempty (LinkAtlas l Γ)
  · obtain ⟨B⟩ := h
    obtain ⟨shift, hshift, hB⟩ := exists_shiftedJacobi_orderOne_energy_comparison B hsphere
    refine ⟨shift, hshift, fun A u v hv => ?_⟩
    let uB := A.rechartSmoothNormalSection B u
    let vB := A.rechartSmoothNormalSection B v
    have hJacobiB (j : Fin B.count) (q : (B.param j).source) :
        (vB.val ((B.param j) q.val)).val =
          shift • (uB.val ((B.param j) q.val)).val - linkJacobiAt B uB j q := by
      let θ : Γ := (B.param j) q.val
      obtain ⟨i, hi⟩ := A.covers θ
      let p : (A.param i).source := ⟨(A.param i).symm θ, (A.param i).map_target hi⟩
      have he : (A.param i) p.val = (B.param j) q.val := (A.param i).right_inv hi
      calc
        _ = (v.val ((A.param i) p.val)).val :=
          congrArg (fun θ : Γ => (v.val θ).val) he.symm
        _ = shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p := hv i p
        _ = _ := A.shiftedJacobiAt_eq_for_other_atlas B hsphere u i j p q he shift
    rw [A.linkSobolevNormSq_eq_for_other_atlas B hsphere u 1,
      A.riemannianVolume_eq_for_other_atlas B]
    exact hB uB vB hJacobiB
  · exact ⟨1, le_rfl, fun A => (h ⟨A⟩).elim⟩

/-- The shifted Jacobi operator is symmetric in the smooth link pairing. -/
theorem LinkAtlas.integral_inner_shiftedJacobi_eq (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ) (u w v z : SmoothNormalSection A)
    (huv : ∀ (i : Fin A.count) (p : (A.param i).source), (v.val ((A.param i) p.val)).val =
      shift • (u.val ((A.param i) p.val)).val - linkJacobiAt A u i p)
    (hwz : ∀ (i : Fin A.count) (p : (A.param i).source), (z.val ((A.param i) p.val)).val =
      shift • (w.val ((A.param i) p.val)).val - linkJacobiAt A w i p) :
    (∫ θ, ⟪(v.val θ).val, (w.val θ).val⟫_ℝ ∂A.riemannianVolume) =
      ∫ θ, ⟪(u.val θ).val, (z.val θ).val⟫_ℝ ∂A.riemannianVolume := by
  let _ := A.chartedSpace
  have hcont (q : SmoothNormalSection A) : Continuous (fun θ => (q.val θ).val) :=
    (SmoothNormalSection.contMDiff_ambient A q).continuous
  have hvw := integrable_continuous_link A ((hcont v).inner (hcont w))
  have huz := integrable_continuous_link A ((hcont u).inner (hcont z))
  let f (θ : Γ) :=
    let i := (A.covers θ).choose
    let p : (A.param i).source :=
      ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
    ⟪linkJacobiAt A u i p, (w.val θ).val⟫_ℝ - ⟪(u.val θ).val, linkJacobiAt A w i p⟫_ℝ
  have hzero : (∫ θ, f θ ∂A.riemannianVolume) = 0 :=
    A.integral_linkJacobiAt_pairing_sub_eq_zero hsphere u w
  apply sub_eq_zero.mp
  rw [← integral_sub hvw huz]
  calc
    _ = ∫ θ, -f θ ∂A.riemannianVolume := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro θ
      let i := (A.covers θ).choose
      let p : (A.param i).source :=
        ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
      have hθ : (A.param i) p.val = θ := (A.param i).right_inv (A.covers θ).choose_spec
      have hv := huv i p
      have hz := hwz i p
      rw [hθ] at hv hz
      change ⟪(v.val θ).val, (w.val θ).val⟫_ℝ - ⟪(u.val θ).val, (z.val θ).val⟫_ℝ =
        -(⟪linkJacobiAt A u i p, (w.val θ).val⟫_ℝ -
          ⟪(u.val θ).val, linkJacobiAt A w i p⟫_ℝ)
      rw [hv, hz, inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
      ring
    _ = 0 := by rw [integral_neg, hzero, neg_zero]

end Schauder
