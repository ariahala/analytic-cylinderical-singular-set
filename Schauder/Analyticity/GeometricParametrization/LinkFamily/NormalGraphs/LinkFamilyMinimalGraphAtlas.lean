import Schauder.Analyticity.GeometricParametrization.LinkFamily.NormalGraphs.LinkFamilyChartCurvatureOverlap

/-! # From local spherical mean curvature to minimal graph links -/

namespace Schauder.Analyticity

open Set Filter
open scoped Topology

variable {d l : ℕ} {Γ : Set (Vec d)}

/-- A chart transition transports every finite order of regularity of a normal height. -/
theorem contDiffAt_height_on_overlap (A : LinkAtlas l Γ) (v : NormalSection Γ)
    {m : ℕ} {i j : Fin A.count} {p q : Vec l} (hp : p ∈ (A.param i).source)
    (hq : q ∈ (A.param j).source) (hpoint : A.param j q = A.param i p)
    (hv : ContDiffAt ℝ m (fun z => (v (A.param j z)).val) q) :
    ContDiffAt ℝ m (fun z => (v (A.param i z)).val) p := by
  let x := A.param i
  let y := A.param j
  have ht : x p ∈ y.target := hpoint ▸ y.map_source hq
  have hq' : y.symm (x p) = q := by rw [← hpoint, y.left_inv hq]
  have hτ : ContDiffAt ℝ m (fun z => y.symm (x z)) p := A.contDiffAt_transition hp ht m
  rw [← hq'] at hv
  apply (hv.comp p hτ).congr_of_eventuallyEq
  filter_upwards [x.continuousAt hp (y.open_target.mem_nhds ht)] with z hz
  change (v (x z)).val = (v (y (y.symm (x z)))).val
  rw [y.right_inv hz]

/-- Normalizing the sum of the base point and its height preserves spatial regularity. -/
theorem contDiffAt_graphChart_of_height (A : LinkAtlas l Γ) (v : NormalSection Γ)
    (hunit : range (linkDirection v) ⊆ Metric.sphere (0 : Vec d) 1)
    {i : Fin A.count} {p : Vec l} (hp : p ∈ (A.param i).source) (m : ℕ)
    (hv : ContDiffAt ℝ m (fun z => (v (A.param i z)).val) p) :
    ContDiffAt ℝ m (fun z => (linkNormalGraphChart A v i z).val) p := by
  let f (q : Vec l) := (A.param i q).val + (v (A.param i q)).val
  have hf : ContDiffAt ℝ m f p :=
    ((A.smooth_param i m).contDiffAt ((A.param i).open_source.mem_nhds hp)).add hv
  have hne : f p ≠ 0 := by
    intro hz
    have h := Metric.mem_sphere.mp (hunit (mem_range_self (A.param i p)))
    change dist (‖f p‖⁻¹ • f p) 0 = 1 at h
    simp [hz] at h
  exact ((hf.norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul hf

/-- Vanishing of the spherical mean curvature in one regular graph chart over
each point suffices for geometric minimality in every chart of the base atlas. -/
theorem isC2MinimalLinkGraph_of_sphericalChartMeanCurvature_eq_zero_on_cover
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (v : NormalSection Γ)
    (hEmbed : Topology.IsEmbedding (linkDirection v))
    (hcover : ∀ θ : Γ, ∃ (j : Fin A.count) (q : Vec l), q ∈ (A.param j).source ∧
      A.param j q = θ ∧ ContDiffAt ℝ 2 (fun z => (v (A.param j z)).val) q ∧
      Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v j z).val) q) ∧
      sphericalChartMeanCurvature (linkNormalGraphChart A v j) q = 0) :
    isC2MinimalLinkGraph A v := by
  have hunit : range (linkDirection v) ⊆ Metric.sphere (0 : Vec d) 1 := by
    rintro _ ⟨θ, rfl⟩
    exact linkDirection_mem_sphere v θ (hsphere θ)
  have hv (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      ContDiffAt ℝ 2 (fun z => (v (A.param i z)).val) p := by
    obtain ⟨j, q, hq, hθ, hj, -, -⟩ := hcover (A.param i p)
    exact contDiffAt_height_on_overlap A v (m := 2) hp hq hθ hj
  refine ⟨hEmbed, hunit, fun i => ⟨fun p hp => (hv i p hp).contDiffWithinAt, fun p hp => ?_⟩⟩
  obtain ⟨j, q, hq, hθ, hj, hregj, hzero⟩ := hcover (A.param i p)
  have hCi := contDiffAt_graphChart_of_height A v hunit hp 2 (hv i p hp)
  have hCj := contDiffAt_graphChart_of_height A v hunit hq 2 hj
  obtain ⟨L, hfirst, -⟩ := linkNormalGraphChart_transition_derivatives A v hq hp hθ hCi hregj
  have hregi : Function.Injective (fderiv ℝ (fun z => (linkNormalGraphChart A v i z).val) p) := by
    intro a b hab
    obtain ⟨a, rfl⟩ := L.surjective a
    obtain ⟨b, rfl⟩ := L.surjective b
    exact congrArg L (hregj ((hfirst a).trans (hab.trans (hfirst b).symm)))
  refine ⟨hregi, ?_⟩
  have hz := (sphericalChartMeanCurvature_val_eq_on_overlap A v hp hq hθ.symm
    hEmbed hCi hCj hregi hregj).trans (congrArg Subtype.val hzero)
  rw [coe_sphericalChartMeanCurvature] at hz
  exact hz

/-- For a smooth height, the image of a nonempty geometrically minimal
normal graph admits a smooth atlas with vanishing spherical curvature trace. -/
theorem exists_is_minimal_spherical_link_of_isC2MinimalLinkGraph (A : LinkAtlas l Γ)
    (hne : Γ.Nonempty) (v : SmoothNormalSection A) (h : isC2MinimalLinkGraph A v.val) :
    ∃ B : LinkAtlas l (range (linkDirection v.val)), is_minimal_spherical_link B := by
  let e (i : Fin A.count) := (A.param i).trans h.1.toHomeomorph.toOpenPartialHomeomorph
  have hsrc (i : Fin A.count) : (e i).source = (A.param i).source :=
    ((A.param i).trans_source h.1.toHomeomorph.toOpenPartialHomeomorph).trans
      (inter_eq_left.mpr fun _ _ => mem_univ _)
  let G : LinkAtlas l (range (linkDirection v.val)) :=
    { count := A.count
      param := e
      compact_link := by
        let _ : CompactSpace Γ := isCompact_iff_compactSpace.mp A.compact_link
        exact isCompact_range h.1.continuous
      covers := by
        rintro ⟨_, θ, rfl⟩
        obtain ⟨i, hi⟩ := A.covers θ
        let q := (A.param i).symm θ
        have hq : q ∈ (e i).source := (hsrc i).symm ▸ (A.param i).map_target hi
        have heq : e i q = ⟨linkDirection v.val θ, θ, rfl⟩ := by
          apply Subtype.ext
          change linkDirection v.val (A.param i ((A.param i).symm θ)) = _
          rw [(A.param i).right_inv hi]
        exact ⟨i, heq ▸ (e i).map_source hq⟩
      smooth_param := by
        intro i m p hp
        rw [hsrc] at hp
        exact (contDiffAt_graphChart_of_height A v.val h.2.1 hp m
          ((v.property i m).contDiffAt ((A.param i).open_source.mem_nhds hp))).contDiffWithinAt
      regular_param := fun i p hp => ((h.2.2 i).2 p (hsrc i ▸ hp)).1 }
  obtain ⟨θ, hθ⟩ := hne
  refine ⟨G, ⟨_, mem_range_self (⟨θ, hθ⟩ : Γ)⟩, h.2.1, fun i p => ?_⟩
  rw [G.linkMeanCurvatureTrace_eq_coord]
  exact ((h.2.2 i).2 p.val (hsrc i ▸ p.property)).2

end Schauder.Analyticity
