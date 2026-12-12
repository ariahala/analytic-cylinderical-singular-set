import Schauder.Geometry.Link.Spectral.LinkHighSobolevProjection

/-! The high-subtype estimate gives the exact ambient minimal-link estimate. -/

namespace Schauder

open Filter Metric Set
open scoped ENNReal NNReal Topology

open private superlinearEstimateAtExponent from Schauder.SuperlinearEstimate
open private rCylGradient_component rSqCylHessian_component
  from Schauder.Estimates.Superlinear.Spine.SuperlinearTraceLiftJets

variable {l d : ℕ} {Γ : Set (Vec d)}

private def piLpTwoMapIsometry {ι E F : Type*} [Fintype ι]
    [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]
    (T : E →ₗᵢ[ℝ] F) : PiLp 2 (fun _ : ι => E) →ₗᵢ[ℝ] PiLp 2 (fun _ : ι => F) where
  toFun u := WithLp.toLp 2 (fun i => T (u i))
  map_add' u v := by
    ext i : 1
    change T (u i + v i) = T (u i) + T (v i)
    exact map_add T _ _
  map_smul' a u := by
    ext i : 1
    change T (a • u i) = a • T (u i)
    exact map_smul T _ _
  norm_map' u := by
    change ‖WithLp.toLp 2 (fun i : ι => T (u i))‖ = ‖u‖
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖T (u i)‖ ^ 2 = ‖u i‖ ^ 2
    rw [T.norm_map]

private theorem cylSup_eq_of_eqOn_isometry {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]
    (T : E →ₗᵢ[ℝ] F) (R : ℝ) {u : Point n → E} {v : Point n → F}
    (h : EqOn v (T ∘ u) (cylinder n R)) : cylSup R v = cylSup R u := by
  have he (p : cylinder n R) : v p.val = T (u p.val) := h p.property
  simp only [cylSup, he, LinearIsometry.norm_map]

private theorem cylHolder_eq_of_eqOn_isometry {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]
    (T : E →ₗᵢ[ℝ] F) (α : ℝ≥0) (R : ℝ) {u : Point n → E} {v : Point n → F}
    (h : EqOn v (T ∘ u) (cylinder n R)) : cylHolder α R v = cylHolder α R u := by
  have he (p : cylinder n R) : v p.val = T (u p.val) := h p.property
  simp only [cylHolder, cylSup, he, ← map_sub, LinearIsometry.norm_map]

private theorem has_spine_value_of_eqOn_isometry {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [Module ℝ E] [NormedAddCommGroup F] [Module ℝ F]
    (T : E →ₗᵢ[ℝ] F) {R : ℝ} {u : Point n → E} {v : Point n → F} {y : Vec n} {a : E}
    (h : EqOn v (T ∘ u) (cylinder n R)) (hu : has_spine_value R u y a) :
    has_spine_value R v y (T a) := by
  have ht := T.continuous.continuousAt.tendsto.comp hu
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (s := cylinder n R) (a := (0, y))] with p hp
  exact (h hp).symm

private theorem contDiffOn_comp_clm {n : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : E →L[ℝ] F) {U : Set (Point n)} {q : Point n → E} (h : ContDiffOn ℝ 2 q U) :
    ContDiffOn ℝ 2 (T ∘ q) U :=
  T.contDiff.comp_contDiffOn h

set_option maxHeartbeats 900000 in
/-- An estimate on the completed high block gives the exact ambient
minimal-link estimate with the same constant. -/
theorem superlinearEstimateAtExponent_linkHigh_to_ambient (A : LinkAtlas l Γ)
    (k s radialDim n : ℕ) (α C : ℝ≥0) (γ : ℝ)
    (himage : ∀ {u : LinkSobolev A (s + 2)} {v : LinkSobolev A s},
      is_superlinear_section A k u → has_shifted_jacobi_image A k s u v → is_superlinear_section A k v)
    (h : superlinearEstimateAtExponent
      (E := ↥(linkHighSobolevSubspace A k s)) (E₁ := ↥(linkHighSobolevSubspace A k (s + 1)))
      (E₂ := ↥(linkHighSobolevSubspace A k (s + 2))) radialDim n α C γ
      (fun _ => True) (fun _ => True)
      (fun u v => lowerLinkHighSobolevCLM A k (show s ≤ s + 1 by omega) u = v)
      (fun u v => lowerLinkHighSobolevCLM A k (show s ≤ s + 2 by omega) u = v)
      (fun u v => has_shifted_jacobi_image A k s u.val v.val)) :
    superlinearEstimateAtExponent radialDim n α C γ
      (is_superlinear_section A k (s := s)) (is_superlinear_section A k (s := s + 2))
      (agrees_at_lower_order A (show s ≤ s + 1 by omega))
      (agrees_at_lower_order A (show s ≤ s + 2 by omega)) (has_shifted_jacobi_image A k s) := by
  intro hαγ q f hq hqd hsize hf hEq R z
  let S := linkHighSobolevSubspace A k s
  let S₁ := linkHighSobolevSubspace A k (s + 1)
  let S₂ := linkHighSobolevSubspace A k (s + 2)
  let U := cylinder n 1
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hRU : cylinder n R ⊆ U := by
    have hR : R ≤ 1 := by norm_num [R]
    exact Set.prod_mono (Set.Ioo_subset_Ioo le_rfl hR) (ball_subset_ball hR)
  let P := linkHighSobolevProjection A k s
  let qH := P ∘ q
  let fH := P ∘ f
  let T := S.subtypeₗᵢ
  let T₁ := S₁.subtypeₗᵢ
  let T₂ := S₂.subtypeₗᵢ
  let TG := piLpTwoMapIsometry (ι := Fin (n + 1)) T₁
  let TH := piLpTwoMapIsometry (ι := Fin (n + 1)) (piLpTwoMapIsometry (ι := Fin (n + 1)) T)
  have hqfix : EqOn q (T ∘ qH) U := fun p hp => (linkHighSobolevProjection_val_of_high A (hq p hp)).symm
  have hBase (p : Point n) (hp : p ∈ U) :
      (normalizedSuperlinearBase radialDim qH p).val = normalizedSuperlinearBase radialDim q p :=
    normalizedSuperlinearBase_linkHighSobolevProjection_val A radialDim hU hq hqd hp
  have hUdata (p : Point n) (hp : p ∈ U) :
      ∃ u : LinkSobolev A (s + 2),
        lowerLinkSobolevCLM A (show s ≤ s + 2 by omega) u = q p ∧
        has_shifted_jacobi_image A k s u (normalizedSuperlinearBase radialDim q p - f p) ∧
        is_superlinear_section A k u := by
    obtain ⟨u, hqu, hu⟩ := hEq p hp
    have hsame := (agrees_at_lower_order_iff A (show s ≤ s + 2 by omega) u (q p)).1 hqu
    have hhigh : is_superlinear_section A k u := by
      apply (is_superlinear_section_lowerLinkSobolevCLM_iff A k (show s ≤ s + 2 by omega) u).1
      rw [hsame]
      exact hq p hp
    exact ⟨u, hsame, hu, hhigh⟩
  have hfhigh (p : Point n) (hp : p ∈ U) : is_superlinear_section A k (f p) := by
    obtain ⟨u, _, him, hu⟩ := hUdata p hp
    have hbaseMem : normalizedSuperlinearBase radialDim q p ∈ S := by
      rw [← hBase p hp]
      exact (normalizedSuperlinearBase radialDim qH p).property
    have himMem : normalizedSuperlinearBase radialDim q p - f p ∈ S :=
      (mem_linkHighSobolevSubspace_iff A _).2 (himage hu him)
    apply (mem_linkHighSobolevSubspace_iff A _).1
    exact sub_sub_cancel (normalizedSuperlinearBase radialDim q p) (f p) ▸ S.sub_mem hbaseMem himMem
  have hffix : EqOn f (T ∘ fH) U := fun p hp => (linkHighSobolevProjection_val_of_high A (hfhigh p hp)).symm
  have hEqH (p : Point n) (hp : p ∈ U) :
      ∃ u : ↥S₂, lowerLinkHighSobolevCLM A k (show s ≤ s + 2 by omega) u = qH p ∧
        has_shifted_jacobi_image A k s u.val (normalizedSuperlinearBase radialDim qH p - fH p).val := by
    obtain ⟨u, hqu, him, hu⟩ := hUdata p hp
    let uH : ↥S₂ := ⟨u, (mem_linkHighSobolevSubspace_iff A u).2 hu⟩
    refine ⟨uH, Subtype.ext ?_, ?_⟩
    · rw [lowerLinkHighSobolevCLM_val]
      exact hqu.trans (hqfix hp)
    · change has_shifted_jacobi_image A k s u ((normalizedSuperlinearBase radialDim qH p - fH p).val)
      have hfval : (fH p).val = f p := (hffix hp).symm
      rw [Submodule.coe_sub, hBase p hp, hfval]
      exact him
  have hqdH : ContDiffOn ℝ 2 qH U :=
    @contDiffOn_comp_clm n (LinkSobolev A s) ↥S inferInstance (Submodule.normedSpace (linkSobolevSubspace A s))
      inferInstance (instNormedSpaceLinkHighSobolevSubspace A) P U q hqd
  have hsizeH : cylSup 1 qH < ⊤ := (cylSup_eq_of_eqOn_isometry T 1 hqfix).symm.trans_lt hsize
  have hfH := cylHolder_eq_of_eqOn_isometry T α 1 hffix
  obtain ⟨QH, GH, hQ, hG, hest, htrace, hGtrace, hHtrace⟩ :=
    h hαγ qH fH (fun _ _ => trivial) hqdH hsizeH (hfH.symm.trans_lt hf) hEqH
  let Q := T₂ ∘ QH
  let G := TG ∘ GH
  have hgrad (p : Point n) (hp : p ∈ cylinder n R) (i : Fin (n + 1)) :
      (rCylGradient qH p i).val = rCylGradient q p i := by
    rw [rCylGradient_component, rCylGradient_component, Submodule.coe_smul]
    exact congrArg (p.1 • ·) ((dirDeriv_linkHighSobolevProjection_val A hU hq hqd (hRU hp)).1 _)
  have hhess : EqOn (rSqCylHessian q) (TH ∘ rSqCylHessian qH) (cylinder n R) := by
    intro p hp
    ext i j : 2
    change rSqCylHessian q p i j = (rSqCylHessian qH p i j).val
    rw [rSqCylHessian_component, rSqCylHessian_component, Submodule.coe_smul]
    exact (congrArg ((p.1 ^ 2) • ·) ((dirDeriv_linkHighSobolevProjection_val A hU hq hqd (hRU hp)).2 _ _)).symm
  refine ⟨Q, G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply (agrees_at_lower_order_iff A (show s ≤ s + 2 by omega) (Q p) (q p)).2
    exact (congrArg Subtype.val (hQ p hp)).trans (hqfix (hRU hp)).symm
  · intro p hp i
    apply (agrees_at_lower_order_iff A (show s ≤ s + 1 by omega) (G p i) (rCylGradient q p i)).2
    exact (congrArg Subtype.val (hG p hp i)).trans (hgrad p hp i)
  · have hz : EqOn z (T ∘ fun p : Point n => p.1 • qH p) U := by
      intro p hp
      change p.1 • q p = T (p.1 • qH p)
      rw [map_smul]
      exact congrArg (p.1 • ·) (hqfix hp)
    rw [cylHolder_eq_of_eqOn_isometry T₂ α R (u := QH) (v := Q) (fun _ _ => rfl),
      cylHolder_eq_of_eqOn_isometry TG α R (u := GH) (v := G) (fun _ _ => rfl),
      cylHolder_eq_of_eqOn_isometry TH α R hhess, hfH, cylSup_eq_of_eqOn_isometry T 1 hz]
    exact hest
  · intro y hy
    obtain ⟨a, b, ha, hb, _, hab, hu⟩ := htrace y hy
    refine ⟨a.val, b.val,
      has_spine_value_of_eqOn_isometry T₂ (fun _ _ => rfl) ha,
      has_spine_value_of_eqOn_isometry T hffix hb,
      (mem_linkHighSobolevSubspace_iff A a.val).1 a.property, hab, ?_⟩
    intro a' ha' hab'
    let aH : ↥S₂ := ⟨a', (mem_linkHighSobolevSubspace_iff A _).2 ha'⟩
    exact congrArg Subtype.val (hu aH trivial hab')
  · intro y hy
    simpa only [map_zero] using has_spine_value_of_eqOn_isometry TG (fun _ _ => rfl) (hGtrace y hy)
  · intro y hy
    have hzero : TH 0 = 0 := rfl
    simpa only [hzero] using has_spine_value_of_eqOn_isometry TH hhess (hHtrace y hy)

end Schauder
