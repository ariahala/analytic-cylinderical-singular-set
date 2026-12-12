import Schauder.Geometry.Link.Jets.LinkAllOrderFrameJetOverlap
import Schauder.Geometry.Link.Sobolev.LinkChartFrameEnergy
import Schauder.Geometry.Link.Sobolev.LinkCoherentSmoothSobolevJets
import Schauder.Geometry.Link.Jets.LinkJetNormIdentity
import Schauder.Geometry.Link.Jacobi.LinkJacobiRoughEnergy
import Schauder.Geometry.Link.Jacobi.LinkSecondFormFrameSmooth

/-! Comparing atlas choices for the same embedded compact link. -/

namespace Schauder

open Set Filter MeasureTheory
open scoped ContDiff Topology BigOperators ENNReal InnerProductSpace

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private def appendedParam (A B : LinkAtlas l Γ) (i : Fin (A.count + B.count)) :
    OpenPartialHomeomorph (Vec l) Γ :=
  Fin.addCases A.param B.param i

/-- The regular parametrizations of either atlas can be included in a common atlas. -/
def LinkAtlas.append (A B : LinkAtlas l Γ) : LinkAtlas l Γ where
  count := A.count + B.count
  param := appendedParam A B
  compact_link := A.compact_link
  covers θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    exact ⟨Fin.castAdd B.count i, by simpa only [appendedParam, Fin.addCases_left] using hi⟩
  smooth_param := by
    intro k
    refine Fin.addCases (motive := fun k => ∀ a : ℕ,
      ContDiffOn ℝ a (fun p : Vec l => (appendedParam A B k p).val)
        (appendedParam A B k).source) ?_ ?_ k
    · intro i a
      simpa only [appendedParam, Fin.addCases_left] using A.smooth_param i a
    · intro i a
      simpa only [appendedParam, Fin.addCases_right] using B.smooth_param i a
  regular_param := by
    intro k
    refine Fin.addCases (motive := fun k => ∀ p : Vec l,
      p ∈ (appendedParam A B k).source →
        Function.Injective (fderiv ℝ (fun q : Vec l =>
          (appendedParam A B k q).val) p)) ?_ ?_ k
    · intro i p
      simpa only [appendedParam, Fin.addCases_left] using A.regular_param i p
    · intro i p
      simpa only [appendedParam, Fin.addCases_right] using B.regular_param i p

@[simp] theorem LinkAtlas.param_append_left (A B : LinkAtlas l Γ) (i : Fin A.count) :
    (A.append B).param (Fin.castAdd B.count i) = A.param i := by
  change appendedParam A B (Fin.castAdd B.count i) = A.param i
  simp only [appendedParam, Fin.addCases_left]

@[simp] theorem LinkAtlas.param_append_right (A B : LinkAtlas l Γ) (i : Fin B.count) :
    (A.append B).param (Fin.natAdd A.count i) = B.param i := by
  change appendedParam A B (Fin.natAdd A.count i) = B.param i
  simp only [appendedParam, Fin.addCases_right]

/-- A smooth normal section remains smooth in the combined atlas. -/
theorem LinkAtlas.contDiffOn_append_smoothNormalSection
    (A B : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin (A.append B).count) (m : ℕ) :
    ContDiffOn ℝ m (fun p => (u.val ((A.append B).param i p)).val)
      ((A.append B).param i).source := by
  intro p hp
  let x := (A.append B).param i
  obtain ⟨j, hj⟩ := A.covers (x p)
  let e := A.param j
  have htarget : (A.append B).param i p ∈
      ((A.append B).param (Fin.castAdd B.count j)).target := by
    simpa only [A.param_append_left B j] using hj
  have htransition : ContDiffAt ℝ m (fun q => e.symm (x q)) p := by
    simpa only [A.param_append_left B j] using
      (A.append B).contDiffAt_transition hp htarget m
  have hu : ContDiffAt ℝ m (fun q => (u.val (e q)).val) (e.symm (x p)) :=
    (u.property j m).contDiffAt (e.open_source.mem_nhds (e.map_target hj))
  refine ((hu.comp p htransition).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [x.continuousAt hp (e.open_target.mem_nhds hj)] with q hq
  change (u.val (x q)).val = (u.val (e (e.symm (x q)))).val
  rw [e.right_inv hq]

/-- Two regular embedded atlases give the same smooth normal sections. -/
theorem LinkAtlas.contDiffOn_smoothNormalSection_other_atlas
    (A B : LinkAtlas l Γ) (u : SmoothNormalSection A)
    (i : Fin B.count) (m : ℕ) :
    ContDiffOn ℝ m (fun p => (u.val (B.param i p)).val) (B.param i).source := by
  have he := A.param_append_right B i
  have hsource := congrArg (fun e : OpenPartialHomeomorph (Vec l) Γ => e.source) he
  have hu := A.contDiffOn_append_smoothNormalSection B u (Fin.natAdd A.count i) m
  rw [hsource] at hu
  refine hu.congr fun p _ => ?_
  exact congrArg (fun θ : Γ => (u.val θ).val)
    (congrArg (fun e : OpenPartialHomeomorph (Vec l) Γ => e p) he.symm)

/-- Covariant frame components from two regular embedded atlases agree
where the parametrizations describe the same point of the link. -/
theorem LinkAtlas.linkFrameJet_eq_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count) (j : Fin B.count)
    {p q : Vec l} (hp : p ∈ (A.param i).source) (hq : q ∈ (B.param j).source)
    (h : A.param i p = B.param j q) (k : ℕ) (a : Fin k → Fin d) :
    linkFrameJet (A.param i) u.val k a p = linkFrameJet (B.param j) u.val k a q := by
  let u' : SmoothNormalSection (A.append B) :=
    ⟨u.val, A.contDiffOn_append_smoothNormalSection B u⟩
  have hleft : p ∈ ((A.append B).param (Fin.castAdd B.count i)).source := by
    simpa only [A.param_append_left B i] using hp
  have hright : q ∈ ((A.append B).param (Fin.natAdd A.count j)).source := by
    simpa only [A.param_append_right B j] using hq
  have heq :
      (A.append B).param (Fin.castAdd B.count i) p =
        (A.append B).param (Fin.natAdd A.count j) q := by
    simpa only [A.param_append_left B i, A.param_append_right B j] using h
  simpa only [A.param_append_left B i, A.param_append_right B j, u'] using
    (A.append B).linkFrameJet_eq_on_overlap hsphere u'
      (Fin.castAdd B.count i) (Fin.natAdd A.count j) hleft hright heq k a

/-- A smooth normal section, represented in another regular atlas of the same link. -/
def LinkAtlas.rechartSmoothNormalSection (A B : LinkAtlas l Γ) (u : SmoothNormalSection A) :
    SmoothNormalSection B :=
  ⟨u.val, fun i m => A.contDiffOn_smoothNormalSection_other_atlas B u i m⟩

@[simp] theorem LinkAtlas.rechartSmoothNormalSection_val
    (A B : LinkAtlas l Γ) (u : SmoothNormalSection A) :
    (A.rechartSmoothNormalSection B u).val = u.val := rfl

/-- The spherical second form gives the same ambient vector in both atlases. -/
theorem LinkAtlas.linkSecondFormFrame_eq_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (i : Fin A.count) (j : Fin B.count) (p : (A.param i).source) (q : (B.param j).source)
    (h : A.param i p.val = B.param j q.val) (a b : Fin d) :
    linkSecondFormFrame A i p a b = linkSecondFormFrame B j q a b := by
  let i' := Fin.castAdd B.count i
  let j' := Fin.natAdd A.count j
  have hp : p.val ∈ ((A.append B).param i').source := by
    simpa only [i', A.param_append_left] using p.property
  have hq : q.val ∈ ((A.append B).param j').source := by
    simpa only [j', A.param_append_right] using q.property
  have heq : (A.append B).param i' p.val = (A.append B).param j' q.val := by
    simpa only [i', j', A.param_append_left, A.param_append_right] using h
  have hform := (A.append B).linkSecondFormFrame_eq_on_overlap hsphere i' j'
    ⟨p.val, hp⟩ ⟨q.val, hq⟩ heq a b
  change linkSecondFormFrameChart (A.append B) i' a b p.val =
    linkSecondFormFrameChart (A.append B) j' a b q.val at hform
  change linkSecondFormFrameChart A i a b p.val = linkSecondFormFrameChart B j a b q.val
  simpa only [linkSecondFormFrameChart, i', j', A.param_append_left, A.param_append_right] using hform

/-- The pointwise Jacobi operator is independent of the regular embedded atlas. -/
theorem LinkAtlas.linkJacobiAt_eq_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count) (j : Fin B.count)
    (p : (A.param i).source) (q : (B.param j).source)
    (h : A.param i p.val = B.param j q.val) :
    linkJacobiAt A u i p = linkJacobiAt B (A.rechartSmoothNormalSection B u) j q := by
  have hvalue := congrArg (fun θ : Γ => (u.val θ).val) h
  simp only [linkJacobiAt, linkNormalLaplacianAt, A.rechartSmoothNormalSection_val]
  simp_rw [fun a : Fin d => A.linkFrameJet_eq_for_other_atlas B hsphere u i j
    p.property q.property h 2 (fun _ => a)]
  simp_rw [A.linkSecondFormFrame_eq_for_other_atlas B hsphere i j p q h, hvalue]

/-- A scalar shift of the negative Jacobi operator has the same ambient chart value
in every regular embedded atlas. -/
theorem LinkAtlas.shiftedJacobiAt_eq_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (i : Fin A.count) (j : Fin B.count)
    (p : (A.param i).source) (q : (B.param j).source)
    (h : A.param i p.val = B.param j q.val) (shift : ℝ) :
    shift • (u.val (A.param i p.val)).val - linkJacobiAt A u i p =
      shift • ((A.rechartSmoothNormalSection B u).val (B.param j q.val)).val -
        linkJacobiAt B (A.rechartSmoothNormalSection B u) j q := by
  rw [A.rechartSmoothNormalSection_val, A.linkJacobiAt_eq_for_other_atlas B hsphere u i j p q h, h]

/-- The induced volume agrees between two atlases whenever all charts of the
first atlas occur in the second atlas. -/
theorem LinkAtlas.riemannianVolume_eq_of_chart_inclusion
    (A B : LinkAtlas l Γ) (ι : Fin A.count → Fin B.count)
    (hι : ∀ i, A.param i = B.param (ι i)) :
    A.riemannianVolume = B.riemannianVolume := by
  classical
  apply Measure.ext_of_lintegral
  intro f _
  let U (n : ℕ) : Set Γ := if hn : n < A.count then (A.param ⟨n, hn⟩).target else ∅
  let D := disjointed U
  have hU (n : ℕ) : MeasurableSet (U n) := by
    unfold U
    split_ifs with hn
    · exact (A.param ⟨n, hn⟩).open_target.measurableSet
    · exact MeasurableSet.empty
  have hcov : (⋃ n, D n) = univ := by
    rw [iUnion_disjointed]
    apply eq_univ_of_forall
    intro θ
    obtain ⟨i, hi⟩ := A.covers θ
    refine mem_iUnion.mpr ⟨i.val, ?_⟩
    simpa only [U, dite_eq_left i.isLt] using hi
  have hlocal (n : ℕ) :
      (∫⁻ θ in D n, f θ ∂A.riemannianVolume) =
        ∫⁻ θ in D n, f θ ∂B.riemannianVolume := by
    by_cases hn : n < A.count
    · let i : Fin A.count := ⟨n, hn⟩
      let x := A.param i
      let S := (fun p => x p) ⁻¹' D n ∩ x.source
      have hDsub : D n ⊆ x.target := by
        simpa only [U, dite_eq_left hn, i, x] using disjointed_le U n
      have hSsm : S ⊆ x.source := inter_subset_right
      have hS : MeasurableSet S :=
        x.continuousOn.measurableSet_preimage_inter x.open_source.measurableSet
          (MeasurableSet.disjointed hU n)
      have himage : x '' S = D n := by
        ext θ
        constructor
        · rintro ⟨p, hp, rfl⟩
          exact hp.1
        · intro hθ
          have hθt := hDsub hθ
          refine ⟨x.symm θ, ⟨?_, x.map_target hθt⟩, x.right_inv hθt⟩
          change x (x.symm θ) ∈ D n
          rwa [x.right_inv hθt]
      have hBs : S ⊆ (B.param (ι i)).source := by
        simpa only [← hι i] using hSsm
      have hB := B.setLIntegral_riemannianVolume_param_image hS hBs f
      rw [← hι i] at hB
      change (∫⁻ θ in x '' S, f θ ∂B.riemannianVolume) =
        ∫⁻ p in S, ENNReal.ofReal (Real.sqrt (linkChartMetric x p).det) *
          f (x p) ∂(volume : Measure (Vec l)) at hB
      rw [← himage]
      exact (A.setLIntegral_riemannianVolume_param_image hS hSsm f).trans hB.symm
    · have hDempty : D n = ∅ := by
        apply Subset.antisymm _ (Set.empty_subset _)
        simpa only [U, dite_eq_right hn] using disjointed_le U n
      simp only [hDempty, Measure.restrict_empty, lintegral_zero_measure]
  calc
    _ = ∫⁻ θ in ⋃ n, D n, f θ ∂A.riemannianVolume := by
      rw [hcov, Measure.restrict_univ]
    _ = ∑' n, ∫⁻ θ in D n, f θ ∂A.riemannianVolume :=
      lintegral_iUnion (MeasurableSet.disjointed hU) (disjoint_disjointed U) f
    _ = ∑' n, ∫⁻ θ in D n, f θ ∂B.riemannianVolume := tsum_congr hlocal
    _ = ∫⁻ θ in ⋃ n, D n, f θ ∂B.riemannianVolume :=
      (lintegral_iUnion (MeasurableSet.disjointed hU) (disjoint_disjointed U) f).symm
    _ = _ := by rw [hcov, Measure.restrict_univ]

/-- The induced volume depends on the embedded link and is independent of the
choice of its regular embedded atlas. -/
theorem LinkAtlas.riemannianVolume_eq_for_other_atlas (A B : LinkAtlas l Γ) :
    A.riemannianVolume = B.riemannianVolume :=
  (A.riemannianVolume_eq_of_chart_inclusion (A.append B) (Fin.castAdd B.count)
    (fun i => (A.param_append_left B i).symm)).trans
    (B.riemannianVolume_eq_of_chart_inclusion (A.append B) (Fin.natAdd A.count)
      (fun i => (A.param_append_right B i).symm)).symm

/-- Two atlas representations of the same smooth normal section have exactly
the same covariant Sobolev norm. -/
theorem LinkAtlas.norm_smoothLinkJet_eq_for_other_atlas {s : ℕ}
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (vA : LinkJetL2 A s) (vB : LinkJetL2 B s)
    (hA : ∀ t : LinkJetIndex A s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (vA t) p = weightedJetComponent A u t p)
    (hB : ∀ t : LinkJetIndex B s, ∀ᵐ p ∂(volume : Measure (Vec l)),
      (vB t) p = weightedJetComponent B (A.rechartSmoothNormalSection B u) t p) :
    ‖vA‖ = ‖vB‖ := by
  let uB : SmoothNormalSection B :=
    A.rechartSmoothNormalSection B u
  obtain ⟨F, _, hF, hnormA⟩ :=
    A.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere u vA hA
  obtain ⟨G, _, hG, hnormB⟩ :=
    B.exists_norm_sq_smoothLinkJet_eq_lintegral_riemannianVolume hsphere uB vB hB
  have hpoint (j : Fin (s + 1)) (a : Fin j.val → Fin d) (θ : Γ) :
      F j a θ = G j a θ := by
    obtain ⟨i, hi⟩ := A.covers θ
    obtain ⟨b, hb⟩ := B.covers θ
    let x := A.param i
    let y := B.param b
    have heA : x (x.symm θ) = θ := x.right_inv hi
    have heB : y (y.symm θ) = θ := y.right_inv hb
    have hFa := hF j a i (x.symm θ) (x.map_target hi)
    have hGa := hG j a b (y.symm θ) (y.map_target hb)
    change F j a (x (x.symm θ)) = _ at hFa
    change G j a (y (y.symm θ)) = _ at hGa
    rw [heA] at hFa
    rw [heB] at hGa
    rw [hFa, hGa]
    exact A.linkFrameJet_eq_for_other_atlas B hsphere u i b
      (x.map_target hi) (y.map_target hb) (heA.trans heB.symm) j.val a
  have hnorm : ENNReal.ofReal (‖vA‖ ^ 2) = ENNReal.ofReal (‖vB‖ ^ 2) := by
    rw [hnormA, hnormB, A.riemannianVolume_eq_for_other_atlas B]
    simp only [hpoint]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
    ((ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hnorm)

/-- The smooth angular Sobolev norm defined by the covariant chart densities
is independent of the regular embedded atlas. -/
theorem LinkAtlas.linkSobolevNormSq_eq_for_other_atlas
    (A B : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1)
    (u : SmoothNormalSection A) (s : ℕ) :
    linkSobolevNormSq A s u =
      linkSobolevNormSq B s (A.rechartSmoothNormalSection B u) := by
  let uB := A.rechartSmoothNormalSection B u
  obtain ⟨JA, hJA, _⟩ := exists_coherent_smoothLinkSobolev A hsphere u
  obtain ⟨JB, hJB, _⟩ := exists_coherent_smoothLinkSobolev B hsphere uB
  calc
    _ = ‖(JA s).val‖ ^ 2 := (norm_sq_smoothLinkJet A u (JA s).val (hJA s)).symm
    _ = ‖(JB s).val‖ ^ 2 := congrArg (fun z : ℝ => z ^ 2)
      (A.norm_smoothLinkJet_eq_for_other_atlas B hsphere u (JA s).val (JB s).val (hJA s) (hJB s))
    _ = _ := norm_sq_smoothLinkJet B uB (JB s).val (hJB s)

end

end Schauder
