import Schauder.Analyticity.GeometricParametrization.TangentCylinderComparison.SimonHorizontalFamilyComparison

/-! # Affine interpolation of physical horizontal slice perturbations -/

namespace Schauder.Analyticity

open Set
open scoped ContDiff

noncomputable section

variable {l d n : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Interpolate the transverse heights at fixed physical horizontal coordinates. -/
def unitAnnulusInterpolateHeight (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d)
    (t : ℝ) (p : UnitAnnulusPhysicalBase Γ n) : Vec d :=
  (1 - t) • h₀ p + t • h₁ p

@[simp] theorem unitAnnulusInterpolateHeight_zero (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) :
    unitAnnulusInterpolateHeight h₀ h₁ 0 = h₀ := by
  funext p
  simp [unitAnnulusInterpolateHeight]

@[simp] theorem unitAnnulusInterpolateHeight_one (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d) :
    unitAnnulusInterpolateHeight h₀ h₁ 1 = h₁ := by
  funext p
  simp [unitAnnulusInterpolateHeight]

/-- The path derivative of the physical height is the signed endpoint difference. -/
theorem hasDerivAt_unitAnnulusInterpolateHeight (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d)
    (t : ℝ) (p : UnitAnnulusPhysicalBase Γ n) :
    HasDerivAt (fun s => unitAnnulusInterpolateHeight h₀ h₁ s p) (h₁ p - h₀ p) t := by
  have h :
      HasDerivAt (fun s => (1 - s) • h₀ p + s • h₁ p)
        ((-1 : ℝ) • h₀ p + (1 : ℝ) • h₁ p) t :=
    (((hasDerivAt_id t).const_sub 1).smul_const (h₀ p)).add
      ((hasDerivAt_id t).smul_const (h₁ p))
  rw [show h₁ p - h₀ p = (-1 : ℝ) • h₀ p + (1 : ℝ) • h₁ p by
    rw [neg_one_smul, one_smul, sub_eq_add_neg, add_comm]]
  exact h

private theorem norm_affineCombination_le {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (t : ℝ) {u v : Y} {B : ℝ}
    (hu : ‖u‖ ≤ B) (hv : ‖v‖ ≤ B) :
    ‖(1 - t) • u + t • v‖ ≤ (|1 - t| + |t|) * B := by
  calc
    _ ≤ ‖(1 - t) • u‖ + ‖t • v‖ := norm_add_le _ _
    _ = |1 - t| * ‖u‖ + |t| * ‖v‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ |1 - t| * B + |t| * B :=
      add_le_add (mul_le_mul_of_nonneg_left hu (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hv (abs_nonneg _))
    _ = _ := (add_mul _ _ _).symm

private theorem affineWeight_eq_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |1 - t| + |t| = 1 := by
  rw [abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, sub_add_cancel]

private theorem affineWeight_le_three {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 2) :
    |1 - t| + |t| ≤ 3 := by
  rcases le_or_gt t 0 with h | h
  · rw [abs_of_nonneg (by linarith only [h] : 0 ≤ 1 - t), abs_of_nonpos h]
    linarith only [ht.1]
  rcases le_or_gt t 1 with h' | h'
  · rw [affineWeight_eq_one ⟨h.le, h'⟩]
    norm_num
  · rw [abs_of_nonpos (sub_nonpos.mpr h'.le), abs_of_nonneg h.le]
    linarith only [ht.2]

/-- The fixed-chart expression of the height is smooth jointly in the path coordinate
and the physical horizontal chart coordinates. -/
theorem contDiffOn_unitAnnulusHorizontalChartField_interpolate {i : Fin A.count}
    {G : Set (ℝ × Vec l × Vec n)} {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {δ : ℝ}
    (h₀small : UnitAnnulusHorizontalChartSmall A i G h₀ δ)
    (h₁small : UnitAnnulusHorizontalChartSmall A i G h₁ δ) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × (ℝ × Vec l × Vec n) =>
        unitAnnulusHorizontalChartField A i (unitAnnulusInterpolateHeight h₀ h₁ p.1) p.2)
      (univ ×ˢ G) := by
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × (ℝ × Vec l × Vec n)) := Prod.continuousSMul
  change ContDiffOn ℝ ∞
    (fun p : ℝ × (ℝ × Vec l × Vec n) =>
      (1 - p.1) • unitAnnulusHorizontalChartField A i h₀ p.2 +
      p.1 • unitAnnulusHorizontalChartField A i h₁ p.2) _
  have hmaps : MapsTo Prod.snd ((univ : Set ℝ) ×ˢ G) G :=
    fun _ hx => hx.2
  have h₀' := h₀small.1.comp contDiff_snd.contDiffOn hmaps
  have h₁' := h₁small.1.comp contDiff_snd.contDiffOn hmaps
  exact ((contDiffOn_const.sub contDiff_fst.contDiffOn).smul h₀').add
    (contDiff_fst.contDiffOn.smul h₁')

/-- At a fixed path coordinate the value and first spatial derivative have the same
affine norm bound as the endpoint heights. -/
theorem UnitAnnulusHorizontalChartSmall.interpolate {i : Fin A.count}
    {G : Set (ℝ × Vec l × Vec n)} {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {δ : ℝ}
    (h₀small : UnitAnnulusHorizontalChartSmall A i G h₀ δ)
    (h₁small : UnitAnnulusHorizontalChartSmall A i G h₁ δ) (hG : IsOpen G) (t : ℝ) :
    UnitAnnulusHorizontalChartSmall A i G (unitAnnulusInterpolateHeight h₀ h₁ t)
      ((|1 - t| + |t|) * δ) := by
  let : ContinuousSMul ℝ (Vec l × Vec n) := Prod.continuousSMul
  let : ContinuousSMul ℝ (ℝ × Vec l × Vec n) := Prod.continuousSMul
  obtain ⟨hs₀, hv₀, hd₀⟩ := h₀small
  obtain ⟨hs₁, hv₁, hd₁⟩ := h₁small
  let u₀ := unitAnnulusHorizontalChartField A i h₀
  let u₁ := unitAnnulusHorizontalChartField A i h₁
  change ContDiffOn ℝ ∞ ((1 - t) • u₀ + t • u₁) G ∧
    (∀ x ∈ G, ‖(1 - t) • u₀ x + t • u₁ x‖ ≤ _) ∧
    ∀ x ∈ G, ‖fderiv ℝ ((1 - t) • u₀ + t • u₁) x‖ ≤ _
  refine ⟨(hs₀.const_smul (1 - t)).add (hs₁.const_smul t),
    fun x hx => norm_affineCombination_le t (hv₀ x hx) (hv₁ x hx), ?_⟩
  intro x hx
  have hf₀ := (hs₀.contDiffAt (hG.mem_nhds hx)).differentiableAt (by simp)
  have hf₁ := (hs₁.contDiffAt (hG.mem_nhds hx)).differentiableAt (by simp)
  rw [((hf₀.hasFDerivAt.const_smul (1 - t)).add (hf₁.hasFDerivAt.const_smul t)).fderiv]
  exact norm_affineCombination_le t (hd₀ x hx) (hd₁ x hx)

/-- On the closed interpolation interval the chartwise first-order bound is preserved. -/
theorem UnitAnnulusHorizontalChartSmall.interpolate_Icc {i : Fin A.count}
    {G : Set (ℝ × Vec l × Vec n)} {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {δ t : ℝ}
    (h₀small : UnitAnnulusHorizontalChartSmall A i G h₀ δ)
    (h₁small : UnitAnnulusHorizontalChartSmall A i G h₁ δ) (hG : IsOpen G)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    UnitAnnulusHorizontalChartSmall A i G (unitAnnulusInterpolateHeight h₀ h₁ t) δ := by
  simpa only [affineWeight_eq_one ht, one_mul] using h₀small.interpolate h₁small hG t

/-- A fixed open path interval containing both endpoints costs a factor of three in
the chartwise first-order bound. -/
theorem UnitAnnulusHorizontalChartSmall.interpolate_Ioo {i : Fin A.count}
    {G : Set (ℝ × Vec l × Vec n)} {h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d} {δ t : ℝ}
    (h₀small : UnitAnnulusHorizontalChartSmall A i G h₀ δ)
    (h₁small : UnitAnnulusHorizontalChartSmall A i G h₁ δ) (hG : IsOpen G)
    (hδ : 0 ≤ δ) (ht : t ∈ Ioo (-1 : ℝ) 2) :
    UnitAnnulusHorizontalChartSmall A i G (unitAnnulusInterpolateHeight h₀ h₁ t) (3 * δ) :=
  (h₀small.interpolate h₁small hG t).mono (mul_le_mul_of_nonneg_right (affineWeight_le_three ht) hδ)

section Holder

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- A linear contraction preserves the jet and two-point Hölder bounds. -/
theorem HorizontalHolderBound.comp_left_of_opNorm_le_one {G : Set X} {f : X → Y}
    {N : ℕ} {γ B : ℝ} (hf : HorizontalHolderBound G f N γ B) (L : Y →L[ℝ] Z)
    (hL : ‖L‖ ≤ 1) (hfs : ∀ x ∈ G, ContDiffAt ℝ ∞ f x) :
    HorizontalHolderBound G (L ∘ f) N γ B := by
  have hnorm (m : ContinuousMultilinearMap ℝ (fun _ : Fin N => X) Y) :
      ‖L.compContinuousMultilinearMap m‖ ≤ ‖m‖ :=
    (L.norm_compContinuousMultilinearMap_le m).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)
  refine ⟨fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · rw [L.iteratedFDeriv_comp_left (hfs x hx) (by simp)]
    exact ((L.norm_compContinuousMultilinearMap_le _).trans
      (mul_le_of_le_one_left (norm_nonneg _) hL)).trans (hf.1 j hj x hx)
  · rw [L.iteratedFDeriv_comp_left (hfs x hx) (by simp),
      L.iteratedFDeriv_comp_left (hfs y hy) (by simp)]
    have h :
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ N f x) -
          L.compContinuousMultilinearMap (iteratedFDeriv ℝ N f y) =
        L.compContinuousMultilinearMap (iteratedFDeriv ℝ N f x - iteratedFDeriv ℝ N f y) := by
      ext m
      exact (map_sub L _ _).symm
    rw [h]
    exact (hnorm _).trans (hf.2 x hx y hy)

/-- Affine interpolation preserves the jet and two-point Hölder bounds up to the
sum of absolute path weights. -/
theorem HorizontalHolderBound.interpolate {G : Set X} {f₀ f₁ : X → Y}
    {N : ℕ} {γ B : ℝ} (h₀ : HorizontalHolderBound G f₀ N γ B)
    (h₁ : HorizontalHolderBound G f₁ N γ B)
    (hs₀ : ∀ x ∈ G, ContDiffAt ℝ ∞ f₀ x) (hs₁ : ∀ x ∈ G, ContDiffAt ℝ ∞ f₁ x)
    (t : ℝ) :
    HorizontalHolderBound G ((1 - t) • f₀ + t • f₁) N γ ((|1 - t| + |t|) * B) := by
  have hjet (j : ℕ) (x : X) (hx : x ∈ G) :
      iteratedFDeriv ℝ j ((1 - t) • f₀ + t • f₁) x =
        (1 - t) • iteratedFDeriv ℝ j f₀ x + t • iteratedFDeriv ℝ j f₁ x := by
    have h₀j := (hs₀ x hx).of_le (show (j : ℕ∞ω) ≤ ∞ by simp)
    have h₁j := (hs₁ x hx).of_le (show (j : ℕ∞ω) ≤ ∞ by simp)
    change iteratedFDeriv ℝ j ((fun y => (1 - t) • f₀ y) + fun y => t • f₁ y) x = _
    rw [iteratedFDeriv_add_apply (h₀j.const_smul (1 - t)) (h₁j.const_smul t),
      iteratedFDeriv_const_smul_apply' h₀j, iteratedFDeriv_const_smul_apply' h₁j]
  refine ⟨fun j hj x hx => ?_, fun x hx y hy => ?_⟩
  · rw [hjet j x hx]
    exact norm_affineCombination_le t (h₀.1 j hj x hx) (h₁.1 j hj x hx)
  · rw [hjet N x hx, hjet N y hy, add_sub_add_comm, ← smul_sub, ← smul_sub, mul_assoc]
    exact norm_affineCombination_le t (h₀.2 x hx y hy) (h₁.2 x hx y hy)

end Holder

/-- The graph of the interpolated height is the affine interpolation of the full
endpoint graph parametrizations, including the common axial coordinate. -/
theorem unitAnnulusHorizontalGraph_interpolate (h₀ h₁ : UnitAnnulusPhysicalBase Γ n → Vec d)
    (t : ℝ) :
    unitAnnulusHorizontalGraph (unitAnnulusInterpolateHeight h₀ h₁ t) =
      (1 - t) • unitAnnulusHorizontalGraph h₀ + t • unitAnnulusHorizontalGraph h₁ := by
  funext p
  have hs (v : Vec d) : (1 - t) • v + t • v = v := by
    rw [← add_smul, sub_add_cancel, one_smul]
  refine Prod.ext ?_ ?_
  · change p.1 • p.2.1.val + ((1 - t) • h₀ p + t • h₁ p) =
      (1 - t) • (p.1 • p.2.1.val + h₀ p) + t • (p.1 • p.2.1.val + h₁ p)
    rw [smul_add, smul_add, add_add_add_comm, hs]
  · change p.2.2 = (1 - t) • p.2.2 + t • p.2.2
    rw [← add_smul, sub_add_cancel, one_smul]

/-- The transverse reference cone in the fixed horizontal chart. -/
def unitAnnulusReferenceChartField (A : LinkAtlas l Γ) (i : Fin A.count)
    (p : ℝ × Vec l × Vec n) : Vec d :=
  p.1 • (A.param i p.2.1).val

private theorem contDiffAt_unitAnnulusReferenceChartField (i : Fin A.count)
    {p : ℝ × Vec l × Vec n} (hp : p.2.1 ∈ (A.param i).source) :
    ContDiffAt ℝ ∞ (unitAnnulusReferenceChartField A i) p := by
  have hangle : ContDiffAt ℝ ∞ (fun q : Vec l => (A.param i q).val) p.2.1 :=
    (contDiffOn_infty.mpr (A.smooth_param i)).contDiffAt ((A.param i).open_source.mem_nhds hp)
  have hproj : ContDiffAt ℝ ∞ (fun q : ℝ × Vec l × Vec n => q.2.1) p :=
    contDiffAt_snd.fst
  have hlink : ContDiffAt ℝ ∞ (fun q : ℝ × Vec l × Vec n => (A.param i q.2.1).val) p :=
    hangle.comp p (f := fun q : ℝ × Vec l × Vec n => q.2.1)
      (g := fun q : Vec l => (A.param i q).val) hproj
  exact contDiffAt_fst.smul hlink

private theorem tangentHorizontalGraph_eq_unitAnnulusHorizontalGraph
    (L : Vec n →L[ℝ] Vec d) (Θ : Γ → Vec d) :
    tangentHorizontalGraph L Θ = unitAnnulusHorizontalGraph (tangentHorizontalHeight L Θ) :=
  funext (tangentHorizontalGraph_eq L Θ)

private theorem contDiffOn_unitAnnulusHorizontalGraphChart {i : Fin A.count}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {G : Set (ℝ × Vec l × Vec n)} {δ : ℝ}
    (hs : UnitAnnulusHorizontalChartSmall A i G h δ)
    (hsource : ∀ p ∈ G, p.2.1 ∈ (A.param i).source) :
    ContDiffOn ℝ ∞ (simonHorizontalGraphChart A i (unitAnnulusHorizontalGraph h)) G := by
  let : ContinuousSMul ℝ (Vec d × Vec n) := Prod.continuousSMul
  change ContDiffOn ℝ ∞ (fun p : ℝ × Vec l × Vec n =>
    (unitAnnulusReferenceChartField A i p + unitAnnulusHorizontalChartField A i h p, p.2.2)) G
  have href : ContDiffOn ℝ ∞ (unitAnnulusReferenceChartField A i) G :=
    fun _ hp => (contDiffAt_unitAnnulusReferenceChartField i (hsource _ hp)).contDiffWithinAt
  exact (href.add hs.1).prodMk contDiff_snd.snd.contDiffOn

private theorem witnessHorizontalDomain_mem_source {C : AnnularChartCover A} {i : Fin C.count}
    {p : ℝ × Vec l × Vec n} (hp : p ∈ witnessHorizontalDomain C i) :
    p.2.1 ∈ (A.param (C.index i)).source :=
  C.good i |>.2 <| Metric.ball_subset_closedBall <|
    Metric.ball_subset_ball (by linarith only [(C.good i).1]) hp.2.1

/-- The reference cone has uniform spatial jet bounds on the fixed horizontal domains.
The constants are chosen on the compact chart cores, before the witness is fixed. -/
theorem AnnularChartCover.exists_referenceHorizontalChart_jet_bound
    (C : AnnularChartCover A) (n : ℕ) :
    ∃ M : ℕ → ℝ, (∀ N, 0 ≤ M N) ∧
      ∀ (i : Fin C.count) (N j : ℕ), j ≤ N → ∀ p ∈ witnessHorizontalDomain (n := n) C i,
        ‖iteratedFDeriv ℝ j (unitAnnulusReferenceChartField A (C.index i)) p‖ ≤ M N := by
  classical
  let K (i : Fin C.count) := unitAnnulusClosedChartCore (n := n) C i (1 / 3) 3 2
  have hJ (N : ℕ) (i : Fin C.count) (j : Fin (N + 1)) :
      ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ K i,
        ‖iteratedFDeriv ℝ j.val (unitAnnulusReferenceChartField A (C.index i)) p‖ ≤ D := by
    have hK : IsCompact (K i) := isCompact_unitAnnulusClosedChartCore C i _ _ _
    obtain ⟨D, hD⟩ := hK.exists_bound_of_continuousOn
      (f := iteratedFDeriv ℝ j.val (unitAnnulusReferenceChartField A (C.index i))) (by
        intro p hp
        have hsource := (unitAnnulusClosedChartCore_pos_source C i (by norm_num) hp).2
        have href := contDiffAt_unitAnnulusReferenceChartField (C.index i) hsource
        exact (href.continuousAt_iteratedFDeriv (by simp)).continuousWithinAt)
    exact ⟨max 0 D, le_max_left _ _, fun p hp => (hD p hp).trans (le_max_right _ _)⟩
  choose D hD hbound using hJ
  let M (N : ℕ) := ∑ i, ∑ j, D N i j
  refine ⟨M, fun N => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hD N i j)), ?_⟩
  intro i N j hj p hp
  let s : Fin (N + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hpK : p ∈ K i := ⟨Ioo_subset_Icc_self hp.1,
    Metric.ball_subset_closedBall hp.2.1, Metric.ball_subset_closedBall hp.2.2⟩
  exact (hbound N i s p hpK).trans <|
    (Finset.single_le_sum (fun j _ => hD N i j) (Finset.mem_univ s)).trans
      (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => hD N i j)) (Finset.mem_univ i))

private theorem unitAnnulusHorizontalChartField_jet_bound_of_graph
    {i : Fin A.count} {G : Set (ℝ × Vec l × Vec n)} {h : UnitAnnulusPhysicalBase Γ n → Vec d}
    {N : ℕ} {γ B M δ : ℝ} (hG : IsOpen G) (hsource : ∀ p ∈ G, p.2.1 ∈ (A.param i).source)
    (hs : UnitAnnulusHorizontalChartSmall A i G h δ)
    (hb : HorizontalHolderBound G (simonHorizontalGraphChart A i (unitAnnulusHorizontalGraph h)) N γ B)
    (href : ∀ j ≤ N, ∀ p ∈ G, ‖iteratedFDeriv ℝ j (unitAnnulusReferenceChartField A i) p‖ ≤ M)
    (j : ℕ) (hj : j ≤ N) (p : ℝ × Vec l × Vec n) (hp : p ∈ G) :
    ‖iteratedFDeriv ℝ j (unitAnnulusHorizontalChartField A i h) p‖ ≤ B + M := by
  let g := simonHorizontalGraphChart A i (unitAnnulusHorizontalGraph h)
  let F := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  have hg (q : ℝ × Vec l × Vec n) (hq : q ∈ G) : ContDiffAt ℝ ∞ g q :=
    (contDiffOn_unitAnnulusHorizontalGraphChart hs hsource).contDiffAt (hG.mem_nhds hq)
  have hfg := hb.comp_left_of_opNorm_le_one F (ContinuousLinearMap.norm_fst_le _ _ _) hg
  have he : unitAnnulusHorizontalChartField A i h = F ∘ g - unitAnnulusReferenceChartField A i := by
    funext q
    change unitAnnulusHorizontalChartField A i h q =
      unitAnnulusReferenceChartField A i q + unitAnnulusHorizontalChartField A i h q -
        unitAnnulusReferenceChartField A i q
    rw [add_sub_cancel_left]
  have hjTop : (j : ℕ∞ω) ≤ ∞ := by simp
  rw [he, iteratedFDeriv_sub_apply
    ((F.contDiff.contDiffAt.comp p (hg p hp)).of_le hjTop)
    ((contDiffAt_unitAnnulusReferenceChartField i (hsource p hp)).of_le hjTop)]
  exact (norm_sub_le _ _).trans (add_le_add (hfg.1 j hj p hp) (href j hj p hp))

/-- Subtracting the fixed reference graph from the projected full parametrization
gives spatial jet bounds for both physical height fields. -/
theorem HorizontalSimonHolderComparison.height_jet_bound {C : AnnularChartCover A}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d}
    {B : ℕ → ℝ} {errorSize δ M : ℝ} (hcomp : HorizontalSimonHolderComparison C h L Θ B errorSize)
    (i : Fin C.count)
    (hw : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ)
    (ht : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (tangentHorizontalHeight L Θ) δ)
    (N : ℕ) (href : ∀ j ≤ N, ∀ p ∈ witnessHorizontalDomain (n := n) C i,
      ‖iteratedFDeriv ℝ j (unitAnnulusReferenceChartField A (C.index i)) p‖ ≤ M)
    (j : ℕ) (hj : j ≤ N) (p : ℝ × Vec l × Vec n) (hp : p ∈ witnessHorizontalDomain C i) :
    ‖iteratedFDeriv ℝ j (unitAnnulusHorizontalChartField A (C.index i) h) p‖ ≤ B N + M ∧
      ‖iteratedFDeriv ℝ j
        (unitAnnulusHorizontalChartField A (C.index i) (tangentHorizontalHeight L Θ)) p‖ ≤ B N + M := by
  obtain ⟨hwB, htB, _⟩ := hcomp N (1 / 2) (by norm_num) (by norm_num) i
  rw [tangentHorizontalGraph_eq_unitAnnulusHorizontalGraph L Θ] at htB
  exact ⟨unitAnnulusHorizontalChartField_jet_bound_of_graph (isOpen_witnessHorizontalDomain C i)
    (fun _ => witnessHorizontalDomain_mem_source) hw hwB href j hj p hp,
    unitAnnulusHorizontalChartField_jet_bound_of_graph (isOpen_witnessHorizontalDomain C i)
      (fun _ => witnessHorizontalDomain_mem_source) ht htB href j hj p hp⟩

/-- The horizontal height difference inherits the full graph comparison with the
same Hölder constant, by applying the first projection to the aligned difference. -/
theorem HorizontalSimonHolderComparison.height_sub {C : AnnularChartCover A}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d}
    {B : ℕ → ℝ} {errorSize δ : ℝ} (hcomp : HorizontalSimonHolderComparison C h L Θ B errorSize)
    (i : Fin C.count)
    (hw : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ)
    (ht : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (tangentHorizontalHeight L Θ) δ)
    (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) :
    HorizontalHolderBound (witnessHorizontalDomain C i)
      (unitAnnulusHorizontalChartField A (C.index i) h -
        unitAnnulusHorizontalChartField A (C.index i) (tangentHorizontalHeight L Θ))
      N γ (B N * errorSize) := by
  let S := witnessHorizontalDomain (n := n) C i
  let f := simonHorizontalGraphChart A (C.index i) (unitAnnulusHorizontalGraph h)
  let g := simonHorizontalGraphChart A (C.index i) (tangentHorizontalGraph L Θ)
  have hg := tangentHorizontalGraph_eq_unitAnnulusHorizontalGraph L Θ
  have hfs : ContDiffOn ℝ ∞ f S :=
    contDiffOn_unitAnnulusHorizontalGraphChart hw (fun _ => witnessHorizontalDomain_mem_source)
  have hgs : ContDiffOn ℝ ∞ g S := by
    dsimp only [g]
    rw [hg]
    exact contDiffOn_unitAnnulusHorizontalGraphChart ht (fun _ => witnessHorizontalDomain_mem_source)
  let F := ContinuousLinearMap.fst ℝ (Vec d) (Vec n)
  have he : unitAnnulusHorizontalChartField A (C.index i) h -
      unitAnnulusHorizontalChartField A (C.index i) (tangentHorizontalHeight L Θ) = F ∘ (f - g) := by
    funext p
    dsimp only [g, f]
    rw [hg]
    change _ = (p.1 • (A.param (C.index i) p.2.1).val + h (p.1, A.param (C.index i) p.2.1, p.2.2)) -
      (p.1 • (A.param (C.index i) p.2.1).val +
        tangentHorizontalHeight L Θ (p.1, A.param (C.index i) p.2.1, p.2.2))
    rw [add_sub_add_left_eq_sub]
    rfl
  rw [he]
  exact (hcomp N γ hγ hγ₁ i).2.2.comp_left_of_opNorm_le_one F
    (ContinuousLinearMap.norm_fst_le _ _ _)
    (fun _ hp => (hfs.sub hgs).contDiffAt ((isOpen_witnessHorizontalDomain C i).mem_nhds hp))

/-- Uniform spatial jet and Hölder bounds for the interpolated full graph on each
common horizontal chart. -/
theorem HorizontalSimonHolderComparison.interpolate {C : AnnularChartCover A}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d}
    {B : ℕ → ℝ} {errorSize δ : ℝ} (hcomp : HorizontalSimonHolderComparison C h L Θ B errorSize)
    (i : Fin C.count)
    (hw : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ)
    (ht : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (tangentHorizontalHeight L Θ) δ)
    (N : ℕ) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1) (t : ℝ) :
    HorizontalHolderBound (witnessHorizontalDomain C i)
      (simonHorizontalGraphChart A (C.index i)
        (unitAnnulusHorizontalGraph (unitAnnulusInterpolateHeight (tangentHorizontalHeight L Θ) h t)))
      N γ ((|1 - t| + |t|) * B N) := by
  let S := witnessHorizontalDomain (n := n) C i
  let f := simonHorizontalGraphChart A (C.index i) (unitAnnulusHorizontalGraph h)
  let g := simonHorizontalGraphChart A (C.index i) (tangentHorizontalGraph L Θ)
  have hg := tangentHorizontalGraph_eq_unitAnnulusHorizontalGraph L Θ
  have hfs : ContDiffOn ℝ ∞ f S :=
    contDiffOn_unitAnnulusHorizontalGraphChart hw (fun _ => witnessHorizontalDomain_mem_source)
  have hgs : ContDiffOn ℝ ∞ g S := by
    dsimp only [g]
    rw [hg]
    exact contDiffOn_unitAnnulusHorizontalGraphChart ht (fun _ => witnessHorizontalDomain_mem_source)
  have heq :
      simonHorizontalGraphChart A (C.index i)
        (unitAnnulusHorizontalGraph (unitAnnulusInterpolateHeight (tangentHorizontalHeight L Θ) h t)) =
      (1 - t) • g + t • f := by
    rw [unitAnnulusHorizontalGraph_interpolate]
    dsimp only [g, f]
    rw [hg]
    rfl
  rw [heq]
  have hS : IsOpen S := isOpen_witnessHorizontalDomain C i
  obtain ⟨hwb, htb, _⟩ := hcomp N γ hγ hγ₁ i
  exact htb.interpolate hwb (fun _ hx => hgs.contDiffAt (hS.mem_nhds hx))
    (fun _ hx => hfs.contDiffAt (hS.mem_nhds hx)) t


/-- Uniform spatial graph bounds on the open path interval used for a passive
path variable in the local implicit-function theorem. -/
theorem HorizontalSimonHolderComparison.interpolate_Ioo {C : AnnularChartCover A}
    {h : UnitAnnulusPhysicalBase Γ n → Vec d} {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d}
    {B : ℕ → ℝ} {errorSize δ : ℝ} (hcomp : HorizontalSimonHolderComparison C h L Θ B errorSize)
    (i : Fin C.count)
    (hw : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ)
    (ht : UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
      (tangentHorizontalHeight L Θ) δ)
    (N : ℕ) (hB : 0 ≤ B N) {γ : ℝ} (hγ : 0 < γ) (hγ₁ : γ < 1)
    {t : ℝ} (htPath : t ∈ Ioo (-1 : ℝ) 2) :
    HorizontalHolderBound (witnessHorizontalDomain C i)
      (simonHorizontalGraphChart A (C.index i)
        (unitAnnulusHorizontalGraph (unitAnnulusInterpolateHeight (tangentHorizontalHeight L Θ) h t)))
      N γ (3 * B N) := by
  have hb := hcomp.interpolate i hw ht N hγ hγ₁ t
  have hle : (|1 - t| + |t|) * B N ≤ 3 * B N :=
    mul_le_mul_of_nonneg_right (affineWeight_le_three htPath) hB
  exact ⟨fun j hj p hp => (hb.1 j hj p hp).trans hle,
    fun p hp q hq => (hb.2 p hp q hq).trans <|
      mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg dist_nonneg _)⟩

/-- The witness height used in the physical patch also has uniform jets along with
the tangent height and the small signed difference. The reference-graph bounds
are fixed for the chart cover before extracting the witness. -/
theorem HasHorizontalSimonComparison.exists_height_jet_bounds {C : AnnularChartCover A}
    {L : Vec n →L[ℝ] Vec d} {Θ : Γ → Vec d} {o : Vec d × Vec n}
    {S Reg : Set (Vec d × Vec n)} {ρ E δ errorSize : ℝ} {B M : ℕ → ℝ}
    (hcomp : HasHorizontalSimonComparison C L Θ o S Reg ρ E δ B errorSize)
    (href : ∀ (i : Fin C.count) (N j : ℕ), j ≤ N →
      ∀ p ∈ witnessHorizontalDomain (n := n) C i,
        ‖iteratedFDeriv ℝ j (unitAnnulusReferenceChartField A (C.index i)) p‖ ≤ M N) :
    ∃ h : UnitAnnulusPhysicalBase Γ n → Vec d,
      IsHorizontalSimonPatch A Θ L o S Reg ρ E h ∧
      (∀ i, UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i) h δ ∧
        UnitAnnulusHorizontalChartSmall A (C.index i) (witnessHorizontalDomain C i)
          (tangentHorizontalHeight L Θ) δ) ∧
      HorizontalSimonHolderComparison C h L Θ B errorSize ∧
      ∀ (i : Fin C.count) (N j : ℕ), j ≤ N → ∀ p ∈ witnessHorizontalDomain C i,
        let u₀ := unitAnnulusHorizontalChartField A (C.index i) (tangentHorizontalHeight L Θ)
        let u₁ := unitAnnulusHorizontalChartField A (C.index i) h
        ‖iteratedFDeriv ℝ j u₀ p‖ ≤ B N + M N ∧
          ‖iteratedFDeriv ℝ j u₁ p‖ ≤ B N + M N ∧
          ‖iteratedFDeriv ℝ j (u₁ - u₀) p‖ ≤ B N * errorSize := by
  obtain ⟨h, hpatch, hsmall, hholder⟩ := hcomp
  refine ⟨h, hpatch, hsmall, hholder, ?_⟩
  intro i N j hj p hp
  have hw := (hsmall i).1
  have ht := (hsmall i).2
  obtain ⟨hwJ, htJ⟩ := hholder.height_jet_bound i hw ht N (href i N) j hj p hp
  have hdiff := hholder.height_sub i hw ht N (γ := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨htJ, hwJ, hdiff.1 j hj p hp⟩

end

end Schauder.Analyticity
