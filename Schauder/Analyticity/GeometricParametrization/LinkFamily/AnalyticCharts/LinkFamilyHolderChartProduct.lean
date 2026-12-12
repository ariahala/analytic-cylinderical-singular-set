import TauCeti.Analysis.Holder.OpenSet
import TauCeti.Analysis.Holder.JetBounds
import TauCeti.Analysis.Normed.Operator.Holder
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Continuous bilinear operations on higher Hölder charts

The local Leibniz induction follows the supported-product estimate in
`TauCeti.Analysis.Holder.Leibniz` by the Tau Ceti contributors (Apache-2.0).
-/

namespace Schauder.Analyticity

open Set TopologicalSpace TauCeti
open scoped NNReal ContDiff Topology

universe u

set_option synthInstance.maxSize 1024 in
set_option synthInstance.maxHeartbeats 100000 in
set_option maxHeartbeats 1300000 in
private theorem holderOnWith_iteratedFDeriv_bilinear
    {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (k : ℕ) (B : E →L[ℝ] F →L[ℝ] G) {s : Set X} (hs : IsOpen s)
    {f : X → E} {g : X → F} {M N H K α : ℝ≥0}
    (hf : ContDiffOn ℝ k f s) (hg : ContDiffOn ℝ k g s)
    (hfb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i f x‖ ≤ M)
    (hgb : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i g x‖ ≤ N)
    (hfH : ∀ i ≤ k, HolderOnWith H α (iteratedFDeriv ℝ i f) s)
    (hgH : ∀ i ≤ k, HolderOnWith K α (iteratedFDeriv ℝ i g) s) :
    HolderOnWith (2 ^ k * ‖B‖₊ * (M * K + N * H)) α
      (iteratedFDeriv ℝ k (fun x => B (f x) (g x))) s := by
  induction k generalizing E F G with
  | zero =>
    simp only [pow_zero, one_mul, holderOnWith_iteratedFDeriv_zero_iff]
    exact B.holderOnWith_comp₂
      (holderOnWith_iteratedFDeriv_zero_iff.mp (hfH 0 le_rfl))
      (holderOnWith_iteratedFDeriv_zero_iff.mp (hgH 0 le_rfl))
      (by simpa only [norm_iteratedFDeriv_zero] using hfb 0 le_rfl)
      (by simpa only [norm_iteratedFDeriv_zero] using hgb 0 le_rfl)
  | succ k ih =>
    have hf' : ContDiffOn ℝ k (fderiv ℝ f) s := hf.fderiv_of_isOpen hs (by simp)
    have hg' : ContDiffOn ℝ k (fderiv ℝ g) s := hg.fderiv_of_isOpen hs (by simp)
    have hf₀ : ContDiffOn ℝ k f s := hf.of_le (by simp)
    have hg₀ : ContDiffOn ℝ k g s := hg.of_le (by simp)
    have hfb' : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fderiv ℝ f) x‖ ≤ M := by
      intro i hi x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hfb (i + 1) (by omega) x hx
    have hgb' : ∀ i ≤ k, ∀ x ∈ s, ‖iteratedFDeriv ℝ i (fderiv ℝ g) x‖ ≤ N := by
      intro i hi x hx
      rw [norm_iteratedFDeriv_fderiv]
      exact hgb (i + 1) (by omega) x hx
    have hfH' : ∀ i ≤ k, HolderOnWith H α (iteratedFDeriv ℝ i (fderiv ℝ f)) s :=
      fun i hi => holderOnWith_iteratedFDeriv_succ_iff.mp (hfH (i + 1) (by omega))
    have hgH' : ∀ i ≤ k, HolderOnWith K α (iteratedFDeriv ℝ i (fderiv ℝ g)) s :=
      fun i hi => holderOnWith_iteratedFDeriv_succ_iff.mp (hgH (i + 1) (by omega))
    let R (x : X) := B.precompR X (f x) (fderiv ℝ g x)
    let L (x : X) := B.precompL X (fderiv ℝ f x) (g x)
    have hR := ih (B.precompR X) (f := f) (g := fderiv ℝ g)
      hf₀ hg' (fun i hi => hfb i (by omega)) hgb' (fun i hi => hfH i (by omega)) hgH'
    have hL := ih (B.precompL X) (f := fderiv ℝ f) (g := g)
      hf' hg₀ hfb' (fun i hi => hgb i (by omega)) hfH' (fun i hi => hgH i (by omega))
    have hRd : ContDiffOn ℝ k R s :=
      (B.precompR X).isBoundedBilinearMap.contDiff.comp_contDiffOn (hf₀.prodMk hg')
    have hLd : ContDiffOn ℝ k L s :=
      (B.precompL X).isBoundedBilinearMap.contDiff.comp_contDiffOn (hf'.prodMk hg₀)
    rw [holderOnWith_iteratedFDeriv_succ_iff]
    refine ((hR.add hL).mono_const ?_).congr ?_
    · calc
        _ ≤ 2 ^ k * ‖B‖₊ * (M * K + N * H) + 2 ^ k * ‖B‖₊ * (M * K + N * H) := by
          gcongr
          · exact_mod_cast B.norm_precompR_le X
          · exact_mod_cast B.norm_precompL_le X
        _ = _ := by ring
    · intro x hx
      change iteratedFDeriv ℝ k R x + iteratedFDeriv ℝ k L x = _
      rw [← iteratedFDeriv_add_apply ((hRd x hx).contDiffAt (hs.mem_nhds hx))
        ((hLd x hx).contDiffAt (hs.mem_nhds hx))]
      rw [← iteratedFDerivWithin_of_isOpen k hs hx, ← iteratedFDerivWithin_of_isOpen k hs hx]
      apply iteratedFDerivWithin_congr _ hx
      intro y hy
      exact (B.fderiv_of_bilinear ((hf.differentiableOn (by simp) y hy).differentiableAt
        (hs.mem_nhds hy)) ((hg.differentiableOn (by simp) y hy).differentiableAt
        (hs.mem_nhds hy))).symm

private theorem holderOnWith_chart_derivative {X F : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω : Opens X} (hconv : Convex ℝ (Ω : Set X)) {k : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω F) {i : ℕ} (hi : i ≤ k) :
    HolderOnWith (3 * ‖f‖₊) α (iteratedFDeriv ℝ i f.extend) Ω := by
  rcases hi.eq_or_lt with rfl | hi
  · apply f.holderOnWith_iteratedFDeriv_extend.mono_const
    have h := f.nnHolderNorm_iteratedFDeriv_le
    have h' : nnHolderNorm α (f.iteratedFDeriv (Fin.last _)) ≤ ‖f‖₊ := by
      exact_mod_cast h
    exact h'.trans (by
      calc
        ‖f‖₊ = 1 * ‖f‖₊ := (one_mul _).symm
        _ ≤ 3 * ‖f‖₊ := by gcongr; norm_num)
  · have hb (j : ℕ) (hj : j ≤ k) : ∀ x ∈ (Ω : Set X), ‖iteratedFDeriv ℝ j f.extend x‖ ≤ ‖f‖₊ :=
      fun x hx => f.norm_iteratedFDeriv_extend_le hj ⟨x, hx⟩
    convert f.contDiffOn_extend.holderOnWith_iteratedFDeriv_of_lt Ω.isOpen hconv hi hα
      (hb i hi.le) (hb (i + 1) hi) using 1
    ring

section ChartProduct

variable {X E F G : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  {Ω : Opens X} {k : ℕ} {α : ℝ≥0}

private theorem chartProduct_derivative_bound (B : E →L[ℝ] F →L[ℝ] G)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) {j : ℕ} (hj : j ≤ k)
    (x : Ω) :
    ‖iteratedFDeriv ℝ j (fun y => B (f.extend y) (g.extend y)) x‖ ≤
      ‖B‖ * 2 ^ k * ‖f‖ * ‖g‖ := by
  have h := B.norm_iteratedFDerivWithin_le_of_bilinear f.contDiffOn_extend g.contDiffOn_extend
    Ω.isOpen.uniqueDiffOn x.2 (n := j) (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j Ω.isOpen x.2] at h
  refine h.trans ?_
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖f‖ * ‖g‖ := by
      gcongr with i hi
      · rw [iteratedFDerivWithin_of_isOpen i Ω.isOpen x.2]
        exact f.norm_iteratedFDeriv_extend_le (by have := Finset.mem_range.mp hi; omega) x
      · rw [iteratedFDerivWithin_of_isOpen (j - i) Ω.isOpen x.2]
        exact g.norm_iteratedFDeriv_extend_le ((Nat.sub_le j i).trans hj) x
    _ = ‖B‖ * 2 ^ j * ‖f‖ * ‖g‖ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hsum : (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
        exact_mod_cast Nat.sum_range_choose j
      rw [hsum]
      ring
    _ ≤ _ := by gcongr; norm_num

private theorem chartProduct_top_holder (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) :
    HolderWith (6 * 2 ^ k * ‖B‖₊ * ‖f‖₊ * ‖g‖₊) α
      (fun x : Ω => iteratedFDeriv ℝ k (fun y => B (f.extend y) (g.extend y)) x) := by
  have h := holderOnWith_iteratedFDeriv_bilinear k B Ω.isOpen f.contDiffOn_extend
    g.contDiffOn_extend (M := ‖f‖₊) (N := ‖g‖₊) (H := 3 * ‖f‖₊) (K := 3 * ‖g‖₊)
    (fun i hi x hx => f.norm_iteratedFDeriv_extend_le hi ⟨x, hx⟩)
    (fun i hi x hx => g.norm_iteratedFDeriv_extend_le hi ⟨x, hx⟩)
    (fun _ hi => holderOnWith_chart_derivative hconv hα f hi)
    (fun _ hi => holderOnWith_chart_derivative hconv hα g hi)
  have he : 2 ^ k * ‖B‖₊ * (‖f‖₊ * (3 * ‖g‖₊) + ‖g‖₊ * (3 * ‖f‖₊)) =
      6 * 2 ^ k * ‖B‖₊ * ‖f‖₊ * ‖g‖₊ := by ring
  rw [he] at h
  exact fun x y => h x x.2 y y.2

private noncomputable def chartProduct (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) : CkHolderSpaceOn k α Ω G :=
  CkHolderSpaceOn.ofContDiffOn (fun x => B (f.extend x) (g.extend x))
    (B.isBoundedBilinearMap.contDiff.comp_contDiffOn (f.contDiffOn_extend.prodMk g.contDiffOn_extend))
    (fun _ hi => ⟨_, chartProduct_derivative_bound B f g hi⟩)
    (chartProduct_top_holder B hconv hα f g).memHolder

@[simp]
private theorem chartProduct_apply (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) (x : Ω) :
    chartProduct B hconv hα f g x = B (f x) (g x) := by
  simp [chartProduct]

private theorem norm_chartProduct_le (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) :
    ‖chartProduct B hconv hα f g‖ ≤ (k + 7) * 2 ^ k * ‖B‖ * ‖f‖ * ‖g‖ := by
  refine (CkHolderSpaceOn.norm_le_sum_add_of_norm_iteratedFDeriv_le_of_holderWith
    (f := chartProduct B hconv hα f g) (M := fun _ => ‖B‖ * 2 ^ k * ‖f‖ * ‖g‖)
    (K := 6 * 2 ^ k * ‖B‖₊ * ‖f‖₊ * ‖g‖₊)
    (fun _ => by positivity) (fun i x => ?_) ?_).trans ?_
  · simpa only [chartProduct, CkHolderSpaceOn.iteratedFDeriv_ofContDiffOn] using
      chartProduct_derivative_bound B f g (by omega : i.val ≤ k) x
  · have he : (⇑((chartProduct B hconv hα f g).iteratedFDeriv (Fin.last k))) =
        (fun x : Ω => iteratedFDeriv ℝ k (fun y => B (f.extend y) (g.extend y)) x) := by
      funext x
      unfold chartProduct
      exact CkHolderSpaceOn.iteratedFDeriv_ofContDiffOn _ _ _ _ (Fin.last k) x
    rw [he]
    exact chartProduct_top_holder B hconv hα f g
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_ofNat, coe_nnNorm]
    push_cast
    ring_nf
    rfl

/-- A continuous bilinear operation lifts pointwise to higher Hölder functions on a convex chart. -/
noncomputable def holderChartBilinearL (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1) :
    CkHolderSpaceOn k α Ω E →L[ℝ] CkHolderSpaceOn k α Ω F →L[ℝ] CkHolderSpaceOn k α Ω G :=
  (LinearMap.mk₂ ℝ (chartProduct B hconv hα)
    (fun _ _ _ => CkHolderSpaceOn.ext fun _ => by simp)
    (fun _ _ _ => CkHolderSpaceOn.ext fun _ => by simp)
    (fun _ _ _ => CkHolderSpaceOn.ext fun _ => by simp)
    (fun _ _ _ => CkHolderSpaceOn.ext fun _ => by simp)).mkContinuous₂
    ((k + 7) * 2 ^ k * ‖B‖) (norm_chartProduct_le B hconv hα)

/-- At every chart point the lifted operation is the original bilinear operation. -/
@[simp]
theorem holderChartBilinearL_apply (B : E →L[ℝ] F →L[ℝ] G)
    (hconv : Convex ℝ (Ω : Set X)) (hα : α ≤ 1)
    (f : CkHolderSpaceOn k α Ω E) (g : CkHolderSpaceOn k α Ω F) (x : Ω) :
    holderChartBilinearL B hconv hα f g x = B (f x) (g x) :=
  chartProduct_apply B hconv hα f g x

end ChartProduct
end Schauder.Analyticity
