import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients
import TauCeti.Analysis.Holder.JetBounds

/-! # Smooth composition of Hölder chart jets -/

namespace Schauder.Analyticity

open Filter Set
open scoped ContDiff NNReal Topology

noncomputable section

open private exists_holderOnWith_of_contDiffAt exists_holderOnWith_comp_of_contDiffAt
  holderOnWith_prodMk from Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyMinimalGraphSpatialCoefficients

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pairing two local Hölder differential fields preserves their highest
Hölder order, with the maximum of the two constants. -/
theorem holderOnWith_iteratedFDeriv_prodMk
    {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {K : Set E} {n : ℕ}
    {f : E → F} {g : E → G}
    (hf : ∀ p ∈ K, ContDiffAt ℝ n f p) (hg : ∀ p ∈ K, ContDiffAt ℝ n g p)
    {A B β : ℝ≥0}
    (hA : HolderOnWith A β (iteratedFDeriv ℝ n f) K)
    (hB : HolderOnWith B β (iteratedFDeriv ℝ n g) K) :
    HolderOnWith (max A B) β (iteratedFDeriv ℝ n (fun p => (f p, g p))) K := by
  let L := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin n => E) F G
  have h := L.isometry.comp_holderOnWith (holderOnWith_prodMk hA hB)
  refine h.congr fun p hp => ?_
  exact (iteratedFDeriv_prodMk (hf p hp) (hg p hp) le_rfl).symm

/-- Smooth outer composition preserves a local (C^{n,β}) bound on a compact
set. The top derivative is estimated in the full Hölder exponent. -/
theorem exists_holderOnWith_iteratedFDeriv_comp_smooth
    {U K : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {β : ℝ≥0} (hβ : 0 < β) (hβ₁ : β ≤ 1) (n : ℕ) :
    ∀ {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      [NormedAddCommGroup G] [NormedSpace ℝ G] {f : E → F} {g : F → G}
      (_hf : ContDiffOn ℝ n f U) (_hg : ∀ p ∈ U, ContDiffAt ℝ ∞ g (f p))
      {H : ℝ≥0} (_hH : HolderOnWith H β (iteratedFDeriv ℝ n f) K),
      ∃ B, HolderOnWith B β (iteratedFDeriv ℝ n (g ∘ f)) K := by
  induction n with
  | zero =>
    intro F G _ _ _ _ f g hf hg H hH
    have hh := TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mp hH
    obtain ⟨B, hB⟩ := exists_holderOnWith_comp_of_contDiffAt hK hβ hh
      (fun p hp => (hg p (hKU hp)).of_le (by simp))
    exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_zero_iff.mpr hB⟩
  | succ n ih =>
    intro F G _ _ _ _ f g hf hg H hH
    have hfAt (p : E) (hp : p ∈ U) : ContDiffAt ℝ (n + 1 : ℕ) f p :=
      hf.contDiffAt (hU.mem_nhds hp)
    have hfle : ContDiffOn ℝ n f U := hf.of_le (by exact_mod_cast n.le_succ)
    obtain ⟨D, hD⟩ := exists_holderOnWith_of_contDiffAt hK
      (f := iteratedFDeriv ℝ n f)
      (fun p hp => (hfAt p (hKU hp)).iteratedFDeriv_right (by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact_mod_cast (show 1 + n ≤ n + 1 by omega))) hβ₁
    have hsmooth (p : E) (hp : p ∈ U) : ContDiffAt ℝ ∞ (fderiv ℝ g) (f p) :=
      (hg p hp).fderiv_right (m := ∞) (by simp)
    obtain ⟨D', hD'⟩ := ih hfle hsmooth hD
    have hCdg : ContDiffOn ℝ n (fderiv ℝ g ∘ f) U := by
      intro p hp
      exact (((hsmooth p hp).of_le (by simp)).comp p
        (hfle.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
    have hCdf : ContDiffOn ℝ n (fderiv ℝ f) U :=
      hf.fderiv_of_isOpen hU (by simp)
    let pair (p : E) : (F →L[ℝ] G) × (E →L[ℝ] F) := (fderiv ℝ g (f p), fderiv ℝ f p)
    have hpair : ContDiffOn ℝ n pair U := hCdg.prodMk hCdf
    have hP : HolderOnWith (max D' H) β (iteratedFDeriv ℝ n pair) K :=
      holderOnWith_iteratedFDeriv_prodMk
        (fun p hp => hCdg.contDiffAt (hU.mem_nhds (hKU hp)))
        (fun p hp => hCdf.contDiffAt (hU.mem_nhds (hKU hp))) hD'
        (TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp hH)
    let comp : ((F →L[ℝ] G) × (E →L[ℝ] F)) → (E →L[ℝ] G) := fun x => x.1.comp x.2
    have hcomp : ContDiff ℝ ∞ comp := contDiff_fst.clm_comp contDiff_snd
    obtain ⟨B, hB⟩ := ih hpair (fun _ _ => hcomp.contDiffAt) hP
    refine ⟨B, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mpr (hB.congr fun p hp => ?_)⟩
    have he : comp ∘ pair =ᶠ[𝓝 p] fderiv ℝ (g ∘ f) := by
      filter_upwards [hU.mem_nhds (hKU hp)] with q hq
      have hgd := (hg q hq).differentiableAt (by simp)
      have hfd := (hfAt q hq).differentiableAt (by exact_mod_cast n.succ_ne_zero)
      exact (hgd.hasFDerivAt.comp q hfd.hasFDerivAt).fderiv.symm
    exact (he.iteratedFDeriv ℝ n).eq_of_nhds

/-- The order-`m` derivative of a `C^m` map has the stated Hölder exponent
on every compact subset of the open chart. -/
def HasLocalHolderJet {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (β : ℝ≥0) (m : ℕ)
    (U : Set E) (f : E → F) : Prop :=
  ContDiffOn ℝ m f U ∧ ∀ K ⊆ U, IsCompact K →
    ∃ B, HolderOnWith B β (iteratedFDeriv ℝ m f) K

namespace HasLocalHolderJet

variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {β : ℝ≥0} {n m : ℕ} {U : Set E} {f : E → F} {g : E → G}

theorem of_le (hf : HasLocalHolderJet β n U f) (hU : IsOpen U) (hβ : β ≤ 1) (hm : m ≤ n) :
    HasLocalHolderJet β m U f := by
  obtain h | hm := hm.eq_or_lt
  · subst m
    exact hf
  · refine ⟨hf.1.of_le (by exact_mod_cast hm.le), fun K hKU hK => ?_⟩
    exact exists_holderOnWith_of_contDiffAt hK (f := iteratedFDeriv ℝ m f)
      (fun p hp => (hf.1.contDiffAt (hU.mem_nhds (hKU hp))).iteratedFDeriv_right (by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact_mod_cast (show 1 + m ≤ n by omega))) hβ

theorem fderiv (hf : HasLocalHolderJet β (n + 1) U f) (hU : IsOpen U) :
    HasLocalHolderJet β n U (fderiv ℝ f) := by
  refine ⟨hf.1.fderiv_of_isOpen hU (by simp), fun K hKU hK => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 K hKU hK
  exact ⟨B, TauCeti.holderOnWith_iteratedFDeriv_succ_iff.mp hB⟩

theorem prodMk (hf : HasLocalHolderJet β n U f) (hg : HasLocalHolderJet β n U g)
    (hU : IsOpen U) :
    HasLocalHolderJet β n U (fun p => (f p, g p)) := by
  refine ⟨hf.1.prodMk hg.1, fun K hKU hK => ?_⟩
  obtain ⟨A, hA⟩ := hf.2 K hKU hK
  obtain ⟨B, hB⟩ := hg.2 K hKU hK
  exact ⟨max A B, holderOnWith_iteratedFDeriv_prodMk
    (fun p hp => hf.1.contDiffAt (hU.mem_nhds (hKU hp)))
    (fun p hp => hg.1.contDiffAt (hU.mem_nhds (hKU hp))) hA hB⟩

theorem comp_smooth {g : F → G} (hf : HasLocalHolderJet β n U f) (hU : IsOpen U)
    (hβ : 0 < β) (hβ₁ : β ≤ 1) (hg : ∀ p ∈ U, ContDiffAt ℝ ∞ g (f p)) :
    HasLocalHolderJet β n U (g ∘ f) := by
  refine ⟨fun p hp => ?_, fun K hKU hK => ?_⟩
  · exact (((hg p hp).of_le (by simp)).comp p (hf.1.contDiffAt (hU.mem_nhds hp))).contDiffWithinAt
  · obtain ⟨B, hB⟩ := hf.2 K hKU hK
    exact exists_holderOnWith_iteratedFDeriv_comp_smooth hU hK hKU hβ hβ₁ n hf.1 hg hB

theorem linear_comp (hf : HasLocalHolderJet β n U f) (hU : IsOpen U) (L : F →L[ℝ] G) :
    HasLocalHolderJet β n U (L ∘ f) := by
  refine ⟨L.contDiff.comp_contDiffOn hf.1, fun K hKU hK => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 K hKU hK
  let T := ContinuousLinearMap.compContinuousMultilinearMapL ℝ
    (fun _ : Fin n => E) F G L
  have h := T.lipschitzWith.holderWith.comp_holderOnWith hB
  refine ⟨‖T‖₊ * B, ?_⟩
  rw [one_mul, NNReal.coe_one, NNReal.rpow_one] at h
  refine h.congr fun p hp => ?_
  exact (L.iteratedFDeriv_comp_left (hf.1.contDiffAt (hU.mem_nhds (hKU hp))) le_rfl).symm

theorem congr {g : E → F} (hf : HasLocalHolderJet β n U f) (hU : IsOpen U) (heq : EqOn f g U) :
    HasLocalHolderJet β n U g := by
  refine ⟨hf.1.congr (fun _ hp => (heq hp).symm), fun K hKU hK => ?_⟩
  obtain ⟨B, hB⟩ := hf.2 K hKU hK
  refine ⟨B, hB.congr fun p hp => ?_⟩
  have h : f =ᶠ[𝓝 p] g := by
    filter_upwards [hU.mem_nhds (hKU hp)] with q hq
    exact heq hq
  exact (h.iteratedFDeriv ℝ n).eq_of_nhds

theorem add {g : E → F} (hf : HasLocalHolderJet β n U f) (hg : HasLocalHolderJet β n U g)
    (hU : IsOpen U) : HasLocalHolderJet β n U (fun p => f p + g p) :=
  (hf.prodMk hg hU).linear_comp hU (ContinuousLinearMap.fst ℝ F F + ContinuousLinearMap.snd ℝ F F)

theorem sub {g : E → F} (hf : HasLocalHolderJet β n U f) (hg : HasLocalHolderJet β n U g)
    (hU : IsOpen U) : HasLocalHolderJet β n U (fun p => f p - g p) :=
  (hf.prodMk hg hU).linear_comp hU (ContinuousLinearMap.fst ℝ F F - ContinuousLinearMap.snd ℝ F F)

theorem smul {a : E → ℝ} (ha : HasLocalHolderJet β n U a) (hf : HasLocalHolderJet β n U f)
    (hU : IsOpen U) (hβ : 0 < β) (hβ₁ : β ≤ 1) :
    HasLocalHolderJet β n U (fun p => a p • f p) :=
  (ha.prodMk hf hU).comp_smooth (g := fun w : ℝ × F => w.1 • w.2)
    hU hβ hβ₁ (fun _ _ => contDiff_smul.contDiffAt)

theorem of_succ (hf : ContDiffOn ℝ (n + 1 : ℕ) f U) (hU : IsOpen U) (hβ : β ≤ 1) :
    HasLocalHolderJet β n U f := by
  refine ⟨hf.of_le (by exact_mod_cast n.le_succ), fun K hKU hK => ?_⟩
  exact exists_holderOnWith_of_contDiffAt hK (f := iteratedFDeriv ℝ n f)
    (fun p hp => (hf.contDiffAt (hU.mem_nhds (hKU hp))).iteratedFDeriv_right (by
      rw [← Nat.cast_one, ← Nat.cast_add]
      exact_mod_cast (show 1 + n ≤ n + 1 by omega))) hβ

theorem sum {ι : Type} (s : Finset ι) {f : ι → E → F}
    (hf : ∀ i ∈ s, HasLocalHolderJet β n U (f i)) (hU : IsOpen U) (hβ : β ≤ 1) :
    HasLocalHolderJet β n U (fun p => ∑ i ∈ s, f i p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (of_succ (contDiffOn_const (c := (0 : F))) hU hβ :
      HasLocalHolderJet β n U fun _ => (0 : F))
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => hf j (Finset.mem_insert_of_mem hj)) hU

end HasLocalHolderJet

end

end Schauder.Analyticity
