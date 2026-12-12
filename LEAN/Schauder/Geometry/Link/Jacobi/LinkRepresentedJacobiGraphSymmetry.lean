import Schauder.Geometry.Link.Jacobi.LinkJacobiGreen
import Schauder.Geometry.Link.Jacobi.LinkJacobiChartTrace
import Schauder.Geometry.Link.Jets.LinkJetInnerProduct
import Schauder.Geometry.Link.Sobolev.LinkSobolevCellSupport
import Schauder.Geometry.Link.Sobolev.LinkSobolevSpectralBridge

namespace Schauder

open Bundle MeasureTheory Set
open scoped BigOperators ContDiff InnerProductSpace Manifold

private noncomputable def representedJacobiSkew
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (U W : SmoothNormalSection A) (θ : Γ) : ℝ :=
  (∑ j : Fin d, A.scalarLaplacian (fun ζ => (U.val ζ).val j) θ * (W.val θ).val j) -
    (∑ j : Fin d, (U.val θ).val j * A.scalarLaplacian (fun ζ => (W.val ζ).val j) θ)

private theorem representedJacobiSkew_chart
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U W : SmoothNormalSection A)
    (i : Fin A.count) (p : (A.param i).source) :
    ⟪linkJacobiAt A U i p, (W.val (A.param i p)).val⟫_ℝ -
        ⟪(U.val (A.param i p)).val, linkJacobiAt A W i p⟫_ℝ =
      representedJacobiSkew A U W (A.param i p) := by
  have hinner (a b : Vec d) : ⟪a, b⟫_ℝ = ∑ j : Fin d, a j * b j := by
    simp only [PiLp.inner_apply, Real.inner_apply, mul_comm]
  have htrace (V : SmoothNormalSection A) (j : Fin d) :
      A.ambientHessianTrace i (fun q => (V.val (A.param i q)).val) p j =
        A.scalarLaplacian (fun ζ => (V.val ζ).val j) (A.param i p) :=
    A.ambientHessianTrace_apply V p.property j
  have h := A.linkJacobiAt_pairing_sub_eq_ambient hsphere U W i p
  dsimp only at h
  simp only [hinner, htrace] at h
  simpa only [representedJacobiSkew, hinner] using h

private theorem integrable_representedJacobiSkew
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (U W : SmoothNormalSection A) :
    Integrable (representedJacobiSkew A U W) A.riemannianVolume := by
  letI := A.chartedSpace
  letI := A.isManifold
  letI : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
  letI : RiemannianBundle (fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ) :=
    ⟨A.inducedMetric.toRiemannianMetric⟩
  letI := Bundle.instIsContMDiffRiemannianBundle A.inducedMetric
  letI := IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, Vec l)) (n := ∞) (F := Vec l)
    (V := fun θ : Γ => TangentSpace (𝓘(ℝ, Vec l)) θ)
  letI : IsFiniteMeasure A.riemannianVolume := by
    change IsFiniteMeasure (TauCeti.riemannianVolume (𝓘(ℝ, Vec l)) Γ)
    infer_instance
  have hcoord (V : SmoothNormalSection A) (j : Fin d) :
      ContMDiff (𝓘(ℝ, Vec l)) 𝓘(ℝ) 2 (fun θ : Γ => (V.val θ).val j) := by
    let proj : Vec d →L[ℝ] ℝ := EuclideanSpace.proj j
    exact proj.contDiff.contMDiff.comp
      ((SmoothNormalSection.contMDiff_ambient A V).of_le
        (WithTop.coe_le_coe.mpr (le_top : (2 : ENat) ≤ ⊤)))
  have hlap (V : SmoothNormalSection A) (j : Fin d) :
      Continuous (A.scalarLaplacian (fun θ => (V.val θ).val j)) := by
    change Continuous
      (TauCeti.Manifold.laplaceBeltrami (𝓘(ℝ, Vec l)) (fun θ => (V.val θ).val j))
    exact TauCeti.Manifold.continuous_laplaceBeltrami (hcoord V j)
  have hL : Integrable
      (fun θ : Γ =>
        ∑ j : Fin d, A.scalarLaplacian (fun ζ => (U.val ζ).val j) θ * (W.val θ).val j)
      A.riemannianVolume := by
    refine integrable_finsetSum Finset.univ ?_
    intro j _
    exact ((hlap U j).mul (hcoord W j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hR : Integrable
      (fun θ : Γ =>
        ∑ j : Fin d, (U.val θ).val j * A.scalarLaplacian (fun ζ => (W.val ζ).val j) θ)
      A.riemannianVolume := by
    refine integrable_finsetSum Finset.univ ?_
    intro j _
    exact ((hcoord U j).continuous.mul (hlap W j)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  exact hL.sub hR

private theorem integral_representedJacobiSkew_eq_zero
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (U W : SmoothNormalSection A) :
    (∫ θ, representedJacobiSkew A U W θ ∂A.riemannianVolume) = 0 := by
  refine Eq.trans ?_ (A.integral_linkJacobiAt_pairing_sub_eq_zero hsphere U W)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro θ
  let i := (A.covers θ).choose
  let p : (A.param i).source :=
    ⟨(A.param i).symm θ, (A.param i).map_target (A.covers θ).choose_spec⟩
  have hθ : A.param i p = θ := (A.param i).right_inv (A.covers θ).choose_spec
  have h := representedJacobiSkew_chart A hsphere U W i p
  rw [hθ] at h
  exact h.symm

private theorem sum_setIntegral_link_cells
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (f : Γ → ℝ) (hf : Integrable f A.riemannianVolume) :
    (∑ i : Fin A.count, ∫ θ in (A.param i) '' A.integrationCell i, f θ ∂A.riemannianVolume) =
      ∫ θ, f θ ∂A.riemannianVolume := by
  classical
  let C (i : Fin A.count) := (A.param i) '' A.integrationCell i
  have hmem (i : Fin A.count) (θ : Γ) :
      θ ∈ C i ↔
        θ ∈ (A.param i).target ∧ ∀ j : Fin A.count, j < i → θ ∉ (A.param j).target := by
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(A.param i).map_source hp.1, hp.2⟩
    · rintro ⟨hθ, hfirst⟩
      have h := (A.param i).right_inv hθ
      refine ⟨(A.param i).symm θ, ⟨(A.param i).map_target hθ, ?_⟩, h⟩
      simpa only [h] using hfirst
  have hmeas (i : Fin A.count) : MeasurableSet (C i) := by
    have heq : C i =
        (A.param i).target \ ⋃ j : {j : Fin A.count // j < i}, (A.param j.val).target := by
      ext θ
      rw [hmem]
      simp only [mem_sdiff, mem_iUnion]
      exact and_congr_right fun _ =>
        ⟨fun h ⟨j, hj⟩ => h j.val j.property hj,
          fun h j hj hθ => h ⟨⟨j, hj⟩, hθ⟩⟩
    rw [heq]
    exact (A.param i).open_target.measurableSet.diff
      (isOpen_iUnion fun j : {j : Fin A.count // j < i} => (A.param j.val).open_target).measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint C) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro θ hi hj
    have hi' := (hmem i θ).mp hi
    have hj' := (hmem j θ).mp hj
    rcases lt_or_gt_of_ne hij with h | h
    · exact hj'.2 i h hi'.1
    · exact hi'.2 j h hj'.1
  have hcover : (⋃ i, C i) = univ := by
    apply eq_univ_of_forall
    intro θ
    let S := Finset.univ.filter fun i : Fin A.count => θ ∈ (A.param i).target
    have hS : S.Nonempty := by
      obtain ⟨i, hi⟩ := A.covers θ
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    let i := S.min' hS
    refine mem_iUnion.mpr ⟨i, (hmem i θ).mpr ⟨?_, ?_⟩⟩
    · exact (Finset.mem_filter.mp (S.min'_mem hS)).2
    · intro j hj hθ
      exact hj.not_ge (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hθ⟩))
  change (∑ i, ∫ θ in C i, f θ ∂A.riemannianVolume) = _
  rw [← integral_iUnion_fintype hmeas hdisj (fun _ => hf.integrableOn), hcover, setIntegral_univ]

private theorem ae_represented_jacobi_graph_on_cell
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ) (shift : ℝ)
    {u : LinkSobolev A 2} {v : LinkSobolev A 0} (U : SmoothNormalSection A)
    (hU : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (u.val t) p = weightedJetComponent A U t p)
    (huv : has_jacobi_value A shift (show 2 ≤ 2 by rfl) u v) (i : Fin A.count) :
    ∀ᵐ p ∂(volume : Measure (Vec l)), ∀ hp : p ∈ A.integrationCell i,
      let x : (A.param i).source := ⟨p, hp.1⟩
      let c := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
      let b := (U.val (A.param i p)).val
      (linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0) p = c • b ∧
        (linkJetComponent A v 0 (Nat.zero_le 0) i Fin.elim0) p =
          c • (-linkJacobiAt A U i x - shift • b) := by
  let t₀ : LinkJetIndex A 2 := ⟨0, i, Fin.elim0⟩
  let t₂ (a : Fin d) : LinkJetIndex A 2 := ⟨⟨2, by decide⟩, i, fun _ => a⟩
  filter_upwards [hU t₀, ae_all_iff.mpr (fun a : Fin d => hU (t₂ a)), huv i]
    with p hrep₀ hrep₂ hgraph
  intro hp
  let x : (A.param i).source := ⟨p, hp.1⟩
  let c := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
  let b := (U.val (A.param i p)).val
  have h₀ : (linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0) p = c • b := by
    change (linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0) p =
      (A.integrationCell i).indicator
        (fun q => Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) •
          linkFrameJet (A.param i) U.val 0 Fin.elim0 q) p at hrep₀
    rw [Set.indicator_of_mem hp] at hrep₀
    simpa [linkFrameJet, linkChartJet, c, b] using hrep₀
  have h₂ (a : Fin d) : (linkJetComponent A u 2 le_rfl i (fun _ => a)) p =
      c • linkFrameJet (A.param i) U.val 2 (fun _ => a) p := by
    have h := hrep₂ a
    change (linkJetComponent A u 2 le_rfl i (fun _ => a)) p =
      (A.integrationCell i).indicator
        (fun q => Real.sqrt (Real.sqrt (linkChartMetric (A.param i) q).det) •
          linkFrameJet (A.param i) U.val 2 (fun _ => a) q) p at h
    rw [Set.indicator_of_mem hp] at h
    exact h
  have hlap : (∑ a : Fin d, (linkJetComponent A u 2 le_rfl i (fun _ => a)) p) =
      c • linkNormalLaplacianAt A U i x := by
    calc
      _ = c • ∑ I : Fin 2 → Fin l, (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1) •
          linkChartJet (A.param i) U.val 2 p I := by
        simp only [h₂, ← Finset.smul_sum]
        exact congrArg (c • ·) (A.linkNormalLaplacianAt_trace U i x)
      _ = _ := congrArg (c • ·) (A.linkNormalLaplacianAt_trace U i x).symm
  let B := linkSecondFormFrame A i x
  have hpot : (∑ a : Fin d, ∑ j : Fin d, ⟪B a j, c • b⟫_ℝ • B a j) =
      c • ∑ a : Fin d, ∑ j : Fin d, ⟪B a j, b⟫_ℝ • B a j := by
    simp only [real_inner_smul_right, mul_smul, Finset.smul_sum]
  have hv := hgraph hp
  change (linkJetComponent A v 0 (Nat.zero_le 0) i Fin.elim0) p =
    -(∑ a : Fin d, (linkJetComponent A u 2 le_rfl i (fun _ => a)) p) -
      (∑ a : Fin d, ∑ j : Fin d,
        ⟪B a j, (linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0) p⟫_ℝ • B a j) -
      shift • (linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0) p at hv
  refine ⟨h₀, ?_⟩
  change (linkJetComponent A v 0 (Nat.zero_le 0) i Fin.elim0) p =
    c • (-linkJacobiAt A U i x - shift • b)
  rw [hv, h₀, hlap, hpot, smul_comm shift c]
  simp only [linkJacobiAt, smul_sub, smul_neg, smul_add]
  abel

private theorem weighted_jacobi_pairing_sub {d : ℕ} (c shift : ℝ)
    (u w Ju Jw : Vec d) :
    ⟪c • (-Ju - shift • u), c • w⟫_ℝ -
        ⟪c • u, c • (-Jw - shift • w)⟫_ℝ =
      (c * c) * -(⟪Ju, w⟫_ℝ - ⟪u, Jw⟫_ℝ) := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
    inner_neg_left, inner_neg_right]
  ring

set_option maxHeartbeats 2500000 in
private theorem represented_jacobi_pairing_sub_cell
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    {u w : LinkSobolev A 2} {v z : LinkSobolev A 0} (U W : SmoothNormalSection A)
    (hU : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (u.val t) p = weightedJetComponent A U t p)
    (hW : ∀ t : LinkJetIndex A 2, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (w.val t) p = weightedJetComponent A W t p)
    (huv : has_jacobi_value A shift (show 2 ≤ 2 by rfl) u v)
    (hwz : has_jacobi_value A shift (show 2 ≤ 2 by rfl) w z)
    (i : Fin A.count) :
    ⟪linkJetComponent A v 0 (Nat.zero_le 0) i Fin.elim0,
        linkJetComponent A w 0 (Nat.zero_le 2) i Fin.elim0⟫_ℝ -
      ⟪linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0,
        linkJetComponent A z 0 (Nat.zero_le 0) i Fin.elim0⟫_ℝ =
      ∫ θ in (A.param i) '' A.integrationCell i,
        -representedJacobiSkew A U W θ ∂A.riemannianVolume := by
  let u₀ := linkJetComponent A u 0 (Nat.zero_le 2) i Fin.elim0
  let w₀ := linkJetComponent A w 0 (Nat.zero_le 2) i Fin.elim0
  let v₀ := linkJetComponent A v 0 (Nat.zero_le 0) i Fin.elim0
  let z₀ := linkJetComponent A z 0 (Nat.zero_le 0) i Fin.elim0
  let C := A.integrationCell i
  let f (θ : Γ) := -representedJacobiSkew A U W θ
  have hvout : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∉ C → v₀ p = 0 :=
    ae_eq_zero_off_integrationCell_linkSobolev A v ⟨0, i, Fin.elim0⟩
  have hzout : ∀ᵐ p ∂(volume : Measure (Vec l)), p ∉ C → z₀ p = 0 :=
    ae_eq_zero_off_integrationCell_linkSobolev A z ⟨0, i, Fin.elim0⟩
  have hEq : (fun p => ⟪v₀ p, w₀ p⟫_ℝ - ⟪u₀ p, z₀ p⟫_ℝ) =ᵐ[volume]
      C.indicator (fun p => Real.sqrt (linkChartMetric (A.param i) p).det * f (A.param i p)) := by
    filter_upwards [ae_represented_jacobi_graph_on_cell A shift U hU huv i,
      ae_represented_jacobi_graph_on_cell A shift W hW hwz i, hvout, hzout]
      with p hUcell hWcell hv hz
    by_cases hp : p ∈ C
    · let x : (A.param i).source := ⟨p, hp.1⟩
      let c := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
      let bU := (U.val (A.param i p)).val
      let bW := (W.val (A.param i p)).val
      let JU := linkJacobiAt A U i x
      let JW := linkJacobiAt A W i x
      have hU' : u₀ p = c • bU ∧ v₀ p = c • (-JU - shift • bU) := hUcell hp
      have hW' : w₀ p = c • bW ∧ z₀ p = c • (-JW - shift • bW) := hWcell hp
      have hleft : ⟪v₀ p, w₀ p⟫_ℝ = ⟪c • (-JU - shift • bU), c • bW⟫_ℝ :=
        congrArg₂ (fun a b : Vec d => ⟪a, b⟫_ℝ) hU'.2 hW'.1
      have hright : ⟪u₀ p, z₀ p⟫_ℝ = ⟪c • bU, c • (-JW - shift • bW)⟫_ℝ :=
        congrArg₂ (fun a b : Vec d => ⟪a, b⟫_ℝ) hU'.1 hW'.2
      have hf : -(⟪JU, bW⟫_ℝ - ⟪bU, JW⟫_ℝ) = f (A.param i p) :=
        congrArg Neg.neg (representedJacobiSkew_chart A hsphere U W i x)
      have hc : c * c = Real.sqrt (linkChartMetric (A.param i) p).det :=
        (pow_two c).symm.trans (Real.sq_sqrt (Real.sqrt_nonneg _))
      calc
        ⟪v₀ p, w₀ p⟫_ℝ - ⟪u₀ p, z₀ p⟫_ℝ =
            ⟪c • (-JU - shift • bU), c • bW⟫_ℝ -
              ⟪c • bU, c • (-JW - shift • bW)⟫_ℝ :=
          congrArg₂ (· - ·) hleft hright
        _ = (c * c) * -(⟪JU, bW⟫_ℝ - ⟪bU, JW⟫_ℝ) :=
          weighted_jacobi_pairing_sub c shift bU bW JU JW
        _ = Real.sqrt (linkChartMetric (A.param i) p).det * f (A.param i p) :=
          congrArg₂ (· * ·) hc hf
        _ = _ := (Set.indicator_of_mem hp (fun q : Vec l =>
          Real.sqrt (linkChartMetric (A.param i) q).det * f (A.param i q))).symm
    · have hleft : ⟪v₀ p, w₀ p⟫_ℝ = 0 :=
        (congrArg (fun a : Vec d => ⟪a, w₀ p⟫_ℝ) (hv hp)).trans (inner_zero_left _)
      have hright : ⟪u₀ p, z₀ p⟫_ℝ = 0 :=
        (congrArg (fun b : Vec d => ⟪u₀ p, b⟫_ℝ) (hz hp)).trans (inner_zero_right _)
      calc
        ⟪v₀ p, w₀ p⟫_ℝ - ⟪u₀ p, z₀ p⟫_ℝ = 0 - 0 :=
          congrArg₂ (· - ·) hleft hright
        _ = 0 := sub_self _
        _ = _ := (Set.indicator_of_notMem hp _).symm
  have hC := A.measurableSet_integrationCell i
  change ⟪v₀, w₀⟫_ℝ - ⟪u₀, z₀⟫_ℝ = ∫ θ in (A.param i) '' C, f θ ∂A.riemannianVolume
  simp only [MeasureTheory.L2.inner_def]
  rw [← integral_sub (MeasureTheory.L2.integrable_inner v₀ w₀)
    (MeasureTheory.L2.integrable_inner u₀ z₀)]
  calc
    _ = ∫ p in C, Real.sqrt (linkChartMetric (A.param i) p).det * f (A.param i p) :=
      (integral_congr_ae hEq).trans (integral_indicator hC)
    _ = _ := (A.setIntegral_riemannianVolume_param_image hC (fun _ hp => hp.1) f).symm

theorem inner_eq_of_represented_link_jacobi_graph_pairs
    {l d : ℕ} {Γ : Set (Vec d)} (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift : ℝ)
    {u w : LinkSobolev A 2} {v z : LinkSobolev A 0}
    (hu : u.val ∈ smoothLinkJets A 2) (hw : w.val ∈ smoothLinkJets A 2)
    (huv : has_jacobi_value A shift (show 2 ≤ 2 by rfl) u v)
    (hwz : has_jacobi_value A shift (show 2 ≤ 2 by rfl) w z) :
    ⟪v.val, lowerLinkJet A (Nat.zero_le 2) w⟫_ℝ =
      ⟪lowerLinkJet A (Nat.zero_le 2) u, z.val⟫_ℝ := by
  obtain ⟨U, hU⟩ := hu
  obtain ⟨W, hW⟩ := hw
  let e : LinkJetIndex A 0 ≃ Fin A.count :=
    { toFun := fun t => t.2.1
      invFun := fun i => ⟨0, i, Fin.elim0⟩
      left_inv := by
        rintro ⟨j, i, a⟩
        have hj : j = 0 := Fin.eq_zero j
        subst j
        have ha : a = Fin.elim0 := funext fun b => b.elim0
        simp only [ha]
      right_inv := fun _ => rfl }
  let f (θ : Γ) := -representedJacobiSkew A U W θ
  have hsum :
      ⟪v.val, lowerLinkJet A (Nat.zero_le 2) w⟫_ℝ -
        ⟪lowerLinkJet A (Nat.zero_le 2) u, z.val⟫_ℝ =
        ∑ i : Fin A.count, ∫ θ in (A.param i) '' A.integrationCell i, f θ ∂A.riemannianVolume := by
    simp only [PiLp.inner_apply, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ i : Fin A.count,
          (⟪v.val (e.symm i), (lowerLinkJet A (Nat.zero_le 2) w) (e.symm i)⟫_ℝ -
            ⟪(lowerLinkJet A (Nat.zero_le 2) u) (e.symm i), z.val (e.symm i)⟫_ℝ) :=
        Fintype.sum_equiv e _ _ (fun t => by rw [e.symm_apply_apply])
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        exact represented_jacobi_pairing_sub_cell A hsphere shift U W hU hW huv hwz i
  have hf : Integrable f A.riemannianVolume := (integrable_representedJacobiSkew A U W).neg
  apply sub_eq_zero.mp
  rw [hsum, sum_setIntegral_link_cells A f hf]
  change (∫ θ, -representedJacobiSkew A U W θ ∂A.riemannianVolume) = 0
  rw [integral_neg, integral_representedJacobiSkew_eq_zero A hsphere U W, neg_zero]

end Schauder
