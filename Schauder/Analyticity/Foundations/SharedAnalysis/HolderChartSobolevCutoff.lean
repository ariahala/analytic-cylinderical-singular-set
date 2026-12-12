import TauCeti.Analysis.Holder.Localization
import TauCeti.Analysis.Holder.OpenSet
import TauCeti.Analysis.Sobolev.BesselPotential.NormEquivalence
import TauCeti.Analysis.Sobolev.Wkp.Classical
import TauCeti.MeasureTheory.Function.LpSeminorm.Support

/-! # A supported cutoff from local Hölder fields to Sobolev fields -/

namespace Schauder.Analyticity

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped BesselPotentialSpace ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private theorem exists_wkp_classical_of_compact_derivative_bound {k : ℕ} {f : E → ℝ}
    (hf : ContDiff ℝ k f) {K : Set E} (hK : IsCompact K) (hfs : tsupport f ⊆ K)
    {M : ℝ} (hM : 0 ≤ M) (hDeriv : ∀ j ≤ k, ∀ x, ‖iteratedFDeriv ℝ j f x‖ ≤ M) :
    ∃ u : Wkp (volume : Measure E) ⊤ 2 k,
      (Wkp.value k u : E → ℝ) =ᵐ[volume] f ∧
      ‖u‖ ≤ ((k : ℝ) + 1) * ((volume K) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal * M := by
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hfs
  have hcont {j : ℕ} (hj : j ≤ k) : Continuous (iteratedFDeriv ℝ j f) :=
    hf.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hmem {j : ℕ} (hj : j ≤ k) : MemLp (iteratedFDeriv ℝ j f) 2 (volume : Measure E) :=
    (hcont hj).memLp_of_hasCompactSupport (hfc.iteratedFDeriv j)
  obtain ⟨u,hu⟩ := Wkp.exists_value_ae_eq_of_contDiffOn (mu := volume) (Omega := ⊤) (p := 2)
    k hf.contDiffOn (fun j hj => by simpa using hmem (j := j) hj)
  have hnorm := Wkp.norm_le_sum_lpNorm_iteratedFDeriv_of_contDiffOn k u hf.contDiffOn hu
  have hfin : ((volume : Measure E) K) ^ (2 : ℝ≥0∞).toReal⁻¹ ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hK.measure_lt_top.ne
  let V := (((volume : Measure E) K) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  refine ⟨u,by simpa using hu,?_⟩
  calc
    ‖u‖ ≤ ∑ j ∈ Finset.range (k + 1), lpNorm (iteratedFDeriv ℝ j f) 2 volume := by
      simpa using hnorm
    _ ≤ ∑ _j ∈ Finset.range (k + 1), V * M := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have he := eLpNorm_le_of_ae_bound_of_support_subset (μ := (volume : Measure E)) (p := 2)
        (hcont hj').aestronglyMeasurable ((support_iteratedFDeriv_subset j).trans hfs)
        (.of_forall (hDeriv j hj'))
      have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin ENNReal.ofReal_ne_top) he
      simpa only [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] using hreal
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, V]
      ring

/-- Multiplication by a compactly supported cutoff inside any open chart,
followed by extension to the ambient space, gives a bounded map from the
scalar `C^{k,α}` chart space to whole-space `W^{k,2}`. -/
theorem exists_holderChartCutoffToWkp {k : ℕ} {α : ℝ≥0} (Ω : Opens E) {χ : E → ℝ}
    (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) :
    ∃ T : CkHolderSpaceOn k α Ω ℝ →L[ℝ] Wkp (volume : Measure E) ⊤ 2 k,
      ∀ f, (Wkp.value k (T f) : E → ℝ) =ᵐ[volume] (fun x => χ x • f.extend x) := by
  let F (f : CkHolderSpaceOn k α Ω ℝ) (x : E) := χ x • f.extend x
  have hF (f : CkHolderSpaceOn k α Ω ℝ) : ContDiff ℝ k (F f) :=
    f.contDiffOn_extend.contDiff_smul_of_tsupport_subset Ω.isOpen hχ.contDiffOn hχΩ
  have hsupp (f : CkHolderSpaceOn k α Ω ℝ) : tsupport (F f) ⊆ tsupport χ :=
    tsupport_smul_subset_left _ _
  choose! c hc using fun j (hj : j ≤ k) =>
    (hχ.continuous_iteratedFDeriv (by exact_mod_cast hj)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv j)
  let N := ∑ j ∈ Finset.range (k + 1), c j
  have hc₀ (j : ℕ) (hj : j ∈ Finset.range (k + 1)) : 0 ≤ c j :=
    (norm_nonneg _).trans (hc j (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) 0)
  have hN : 0 ≤ N := Finset.sum_nonneg hc₀
  let N₀ : ℝ≥0 := ⟨N,hN⟩
  have hjet (f : CkHolderSpaceOn k α Ω ℝ) (j : ℕ) (hj : j ≤ k) (x : E) :
      ‖iteratedFDeriv ℝ j (F f) x‖ ≤ (2 : ℝ) ^ k * N * ‖f‖ := by
    have h := TauCeti.norm_iteratedFDeriv_cutoff_smul_le (M := ‖f‖₊) (N := N₀)
      f.contDiffOn_extend hχ Ω.isOpen hχΩ hj (fun i hi y hy => f.norm_iteratedFDeriv_extend_le hi ⟨y,hy⟩)
      (fun i hi y => (hc i hi y).trans
        (Finset.single_le_sum hc₀ (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))) x
    exact h.trans (by
      change (2 : ℝ) ^ j * N * ‖f‖ ≤ _
      gcongr
      norm_num)
  let V := (((volume : Measure E) (tsupport χ)) ^ (2 : ℝ≥0∞).toReal⁻¹).toReal
  let L := ((k : ℝ) + 1) * V * ((2 : ℝ) ^ k * N)
  have hL : 0 ≤ L := by dsimp [L,V]; positivity
  have hex (f : CkHolderSpaceOn k α Ω ℝ) : ∃ u : Wkp (volume : Measure E) ⊤ 2 k,
      (Wkp.value k u : E → ℝ) =ᵐ[volume] F f ∧ ‖u‖ ≤ L * ‖f‖ := by
    obtain ⟨u,hu,hnorm⟩ := exists_wkp_classical_of_compact_derivative_bound (hF f) hχc (hsupp f)
      (by positivity : 0 ≤ (2 : ℝ) ^ k * N * ‖f‖) (hjet f)
    refine ⟨u,hu,hnorm.trans_eq ?_⟩
    change ((k : ℝ) + 1) * V * ((2 : ℝ) ^ k * N * ‖f‖) = L * ‖f‖
    rw [← mul_assoc]
  choose U hU hUnorm using hex
  have hFadd (f g : CkHolderSpaceOn k α Ω ℝ) : F (f + g) = F f + F g := by
    funext x
    by_cases hx : x ∈ (Ω : Set E)
    · let y : Ω := ⟨x,hx⟩
      change χ x • (f + g).extend y = χ x • f.extend y + χ x • g.extend y
      simp only [CkHolderSpaceOn.extend_apply, CkHolderSpaceOn.coe_add, Pi.add_apply, smul_add]
    · have hχ₀ := image_eq_zero_of_notMem_tsupport (fun h => hx (hχΩ h))
      simp [F, hχ₀]
  have hFsmul (c : ℝ) (f : CkHolderSpaceOn k α Ω ℝ) : F (c • f) = c • F f := by
    funext x
    by_cases hx : x ∈ (Ω : Set E)
    · let y : Ω := ⟨x,hx⟩
      change χ x • (c • f).extend y = c • (χ x • f.extend y)
      simp only [CkHolderSpaceOn.extend_apply, CkHolderSpaceOn.coe_smul, Pi.smul_apply]
      exact smul_comm (χ x) c (f y)
    · have hχ₀ := image_eq_zero_of_notMem_tsupport (fun h => hx (hχΩ h))
      simp [F, hχ₀]
  let T : CkHolderSpaceOn k α Ω ℝ →ₗ[ℝ] Wkp (volume : Measure E) ⊤ 2 k :=
    { toFun := U
      map_add' := fun f g => Wkp.ext k (by
        rw [Wkp.value_add]
        apply Lp.ext
        filter_upwards [ae_restrict_of_ae (hU (f + g)), ae_restrict_of_ae (hU f), ae_restrict_of_ae (hU g),
          Lp.coeFn_add (Wkp.value k (U f)) (Wkp.value k (U g))] with x hfg hf hg hLp
        rw [hfg, hLp, Pi.add_apply, hf, hg, hFadd, Pi.add_apply])
      map_smul' := fun c f => Wkp.ext k (by
        rw [RingHom.id_apply, Wkp.value_smul]
        apply Lp.ext
        filter_upwards [ae_restrict_of_ae (hU (c • f)), ae_restrict_of_ae (hU f),
          Lp.coeFn_smul c (Wkp.value k (U f))] with x hcf hf hLp
        rw [hcf, hLp, Pi.smul_apply, hf, hFsmul, Pi.smul_apply]) }
  exact ⟨T.mkContinuous L hUnorm, hU⟩

/-- A compactly supported cutoff inside an open chart sends a scalar
`C^{k,α}` coefficient to a complexified coefficient in `H^k` by a bounded
real-linear map. Its `W^{k,2}` factor has the cutoff product as its value
almost everywhere. -/
theorem exists_holderChartCutoffToBessel_viaWkp {k : ℕ} {α : ℝ≥0} (Ω : Opens E) {χ : E → ℝ}
    (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) :
    ∃ (T : CkHolderSpaceOn k α Ω ℝ →L[ℝ] Wkp (volume : Measure E) ⊤ 2 k)
      (S : CkHolderSpaceOn k α Ω ℝ →L[ℝ] H^{(k : ℝ)}(E)),
      S = (Wkp.toBesselPotentialSpace (p := 2) (by norm_num) (by simp) k).comp T ∧
        ∀ f, (Wkp.value k (T f) : E → ℝ) =ᵐ[volume] (fun x => χ x • f.extend x) := by
  obtain ⟨T,hT⟩ := exists_holderChartCutoffToWkp (α := α) Ω hχ hχc hχΩ
  exact ⟨T,_,rfl,hT⟩

private theorem wkpTwoGtOne : 1 < (2 : ℝ≥0∞) := by norm_num
private theorem wkpTwoNeTop : (2 : ℝ≥0∞) ≠ ⊤ := by simp

private theorem ae_wkpToBesselTwo (k : ℕ) (u : Wkp (volume : Measure E) ⊤ 2 k) :
    (fun x => BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k)
      (Wkp.toBesselPotentialSpace wkpTwoGtOne wkpTwoNeTop k u) x) =ᵐ[volume]
        fun x => (Wkp.value k u x : ℂ) := by
  have h := Wkp.coeFn_inclusionLp_toBesselPotentialSpace wkpTwoGtOne wkpTwoNeTop k u
  filter_upwards [h] with x hx
  exact hx

/-- The pointwise representative of the localized `H^k` chart field is
almost everywhere the complexification of the cutoff product. -/
theorem exists_holderChartCutoffToBessel {k : ℕ} {α : ℝ≥0} (Ω : Opens E) {χ : E → ℝ}
    (hχ : ContDiff ℝ k χ) (hχc : HasCompactSupport χ) (hχΩ : tsupport χ ⊆ Ω) :
    ∃ T : CkHolderSpaceOn k α Ω ℝ →L[ℝ] H^{(k : ℝ)}(E),
      ∀ f, (fun x => BesselPotentialSpace.inclusionLp (Nat.cast_nonneg k) (T f) x) =ᵐ[volume]
        fun x => ((χ x • f.extend x : ℝ) : ℂ) := by
  obtain ⟨T,hT⟩ := exists_holderChartCutoffToWkp (α := α) Ω hχ hχc hχΩ
  refine ⟨(Wkp.toBesselPotentialSpace wkpTwoGtOne wkpTwoNeTop k).comp T,?_⟩
  intro f
  rw [ContinuousLinearMap.comp_apply]
  exact (ae_wkpToBesselTwo k (T f)).trans ((hT f).mono fun _ h => congrArg Complex.ofReal h)

end Schauder.Analyticity
