import Schauder.Geometry.Link.Spectral.LinkJacobiResolventDistribution

/-! The local Jacobi differential expression acting on distributions. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv InnerProductSpace ENNReal

noncomputable section

variable {l d : ℕ}

/-- The complex scalar distribution of an ambient coordinate on a chart. -/
def linkChartCoordDistribution (Ω : Opens (Vec l)) (f : Vec l → Vec d) (j : Fin d) :
    𝓓'(Ω, ℂ) :=
  Distribution.ofFun Ω (fun p => ((f p j : ℝ) : ℂ)) volume ⊤

private theorem chartPartial_contDiffOn {Ω : Opens (Vec l)} (f : Vec l → Vec d)
    (hf : ContDiffOn ℝ ∞ f Ω) (q : Fin l) :
    ContDiffOn ℝ ∞ (chartPartial q f) Ω := by
  rw [contDiffOn_infty]
  intro m p hp
  have hpN := Ω.isOpen.mem_nhds hp
  have h := ((contDiffOn_infty.mp hf (m + 1)).contDiffAt hpN).fderiv_right (m := m) (by simp)
  exact (h.clm_apply contDiffAt_const).contDiffWithinAt

private theorem lineDeriv_linkChartCoordDistribution {Ω : Opens (Vec l)} (f : Vec l → Vec d)
    (hf : ContDiffOn ℝ ∞ f Ω) (q : Fin l) (j : Fin d) :
    ∂_{EuclideanSpace.single q (1 : ℝ)} (linkChartCoordDistribution Ω f j) =
      linkChartCoordDistribution Ω (chartPartial q f) j := by
  let L : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  change ∂_{EuclideanSpace.single q (1 : ℝ)} (Distribution.ofFun Ω (fun p => L (f p)) volume ⊤) =
    Distribution.ofFun Ω (fun p => L (chartPartial q f p)) volume ⊤
  have hcf : ContDiffOn ℝ 1 (fun p => L (f p)) Ω :=
    L.contDiff.comp_contDiffOn (hf.of_le (by simp))
  rw [lineDerivOp_ofFun_of_contDiffOn hcf]
  apply Distribution.ofFun_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l))) Ω.isOpen.measurableSet]
    with p hp
  have hfd := ((hf.differentiableOn (by simp) p hp).differentiableAt (Ω.isOpen.mem_nhds hp)).hasFDerivAt
  exact congrArg (fun L' : Vec l →L[ℝ] ℂ => L' (EuclideanSpace.single q 1))
    (L.hasFDerivAt.comp p hfd).fderiv

private theorem ofFun_congr_of_eqOn {Ω : Opens (Vec l)} {f g : Vec l → ℂ}
    (h : EqOn f g Ω) : Distribution.ofFun Ω f volume ⊤ = Distribution.ofFun Ω g volume ⊤ := by
  apply Distribution.ofFun_congr_ae
  filter_upwards [ae_restrict_mem (μ := (volume : Measure (Vec l))) Ω.isOpen.measurableSet] with p hp
  exact h hp

private theorem continuousOn_sum_fun {Ω : Opens (Vec l)} {ι : Type*} (S : Finset ι)
    (f : ι → Vec l → ℂ) (hf : ∀ i ∈ S, ContinuousOn (f i) Ω) :
    ContinuousOn (∑ i ∈ S, f i) Ω := by
  have heq : (∑ i ∈ S, f i) = fun p => ∑ i ∈ S, f i p := by
    funext p
    simp only [Finset.sum_apply]
  rw [heq]
  exact continuousOn_finsetSum _ hf

private theorem ofFun_sum {Ω : Opens (Vec l)} {ι : Type*} (S : Finset ι) (f : ι → Vec l → ℂ)
    (hf : ∀ i ∈ S, ContinuousOn (f i) Ω) :
    Distribution.ofFun Ω (∑ i ∈ S, f i) volume ⊤ =
      ∑ i ∈ S, Distribution.ofFun Ω (f i) volume ⊤ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hfS : ∀ b ∈ S, ContinuousOn (f b) Ω := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    rw [Distribution.ofFun_add ((hf i (Finset.mem_insert_self ..)).locallyIntegrableOn
      Ω.isOpen.measurableSet) ((continuousOn_sum_fun _ _ hfS).locallyIntegrableOn
      Ω.isOpen.measurableSet), ih hfS]

private theorem ofFun_sub {Ω : Opens (Vec l)} {f g : Vec l → ℂ}
    (hf : ContinuousOn f Ω) (hg : ContinuousOn g Ω) :
    Distribution.ofFun Ω (f - g) volume ⊤ =
      Distribution.ofFun Ω f volume ⊤ - Distribution.ofFun Ω g volume ⊤ := by
  rw [sub_eq_add_neg, Distribution.ofFun_add (hf.locallyIntegrableOn Ω.isOpen.measurableSet)
    (hg.neg.locallyIntegrableOn Ω.isOpen.measurableSet), Distribution.ofFun_neg, ← sub_eq_add_neg]

variable {Ω : Opens (Vec l)}
  {a : (Fin 2 → Fin l) → Vec l → ℝ}
  {b : Fin d → Fin l → Fin d → Vec l → ℝ}
  {c : Fin d → Fin d → Vec l → ℝ}
  (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
  (hc : ∀ j k, ContDiff ℝ ∞ (c j k))

/-- The local weighted Jacobi system, with its lower-order terms moved to the left. -/
def linkJacobiChartDistribution (T : Fin d → 𝓓'(Ω, ℂ)) (j : Fin d) : 𝓓'(Ω, ℂ) :=
  let e (q : Fin l) : Vec l := EuclideanSpace.single q 1
  (∑ I : Fin 2 → Fin l, Distribution.smulLeftCLM (ha I) (∂_{e (I 0)} (∂_{e (I 1)} (T j)))) -
    (∑ q : Fin l, ∑ k : Fin d, Distribution.smulLeftCLM (hb j q k) (∂_{e q} (T k))) -
    (∑ k : Fin d, Distribution.smulLeftCLM (hc j k) (T k))

theorem continuous_linkJacobiChartDistribution_eval (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    Continuous (fun u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω) =>
      linkJacobiChartDistribution ha hb hc (linkChartCoordDistribution Ω u) j φ) := by
  unfold linkJacobiChartDistribution
  simp only [sub_apply, sum_apply, Distribution.smulLeftCLM_apply,
    Distribution.lineDerivOp_apply_apply, linkChartCoordDistribution]
  apply Continuous.sub (Continuous.sub _ _) _
  · exact continuous_finsetSum _ fun _ _ => continuous_linkChart_distributionValue j _
  · exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun k _ =>
      continuous_linkChart_distributionValue k _
  · exact continuous_finsetSum _ fun k _ => continuous_linkChart_distributionValue k _

private theorem ofFun_sum_smul_coord {ι : Type*} [Fintype ι]
    (B : ι → Vec l → ℝ) (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (F : ι → Vec l → Vec d) (hF : ∀ i, ContDiffOn ℝ ∞ (F i) Ω)
    (k : ι → Fin d) :
    (∑ i, Distribution.smulLeftCLM (hB i) (linkChartCoordDistribution Ω (F i) (k i))) =
      Distribution.ofFun Ω (∑ i, fun p => B i p • ((F i p (k i) : ℝ) : ℂ)) volume ⊤ := by
  have hcoord (i : ι) : ContDiffOn ℝ 0 (fun p => ((F i p (k i) : ℝ) : ℂ)) Ω :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) (k i))).contDiff.comp_contDiffOn
      ((hF i).of_le (by simp))
  rw [ofFun_sum Finset.univ (fun i p => B i p • ((F i p (k i) : ℝ) : ℂ))
    (fun i _ => (hB i).continuous.continuousOn.smul (hcoord i).continuousOn)]
  exact Finset.sum_congr rfl fun i _ => smulLeftCLM_ofFun_of_contDiffOn (hB i) (hcoord i)

theorem linkJacobiChartDistribution_eq_ofFun_of_smooth (j : Fin d)
    (f : Vec l → Vec d) (hf : ContDiffOn ℝ ∞ f Ω) (g : Vec l → ℝ)
    (h : ∀ p ∈ Ω, (∑ I : Fin 2 → Fin l, a I p * chartPartial (I 0) (chartPartial (I 1) f) p j) -
      (∑ q : Fin l, ∑ k : Fin d, b j q k p * chartPartial q f p k) -
      (∑ k : Fin d, c j k p * f p k) = g p) :
    linkJacobiChartDistribution ha hb hc (linkChartCoordDistribution Ω f) j =
      Distribution.ofFun Ω (fun p => (g p : ℂ)) volume ⊤ := by
  let f₁ (q : Fin l) := chartPartial q f
  let f₂ (I : Fin 2 → Fin l) := chartPartial (I 0) (f₁ (I 1))
  have hf₁ (q : Fin l) : ContDiffOn ℝ ∞ (f₁ q) Ω := chartPartial_contDiffOn f hf q
  have hf₂ (I : Fin 2 → Fin l) : ContDiffOn ℝ ∞ (f₂ I) Ω :=
    chartPartial_contDiffOn _ (hf₁ (I 1)) (I 0)
  have hder₂ (I : Fin 2 → Fin l) :
      ∂_{EuclideanSpace.single (I 0) (1 : ℝ)}
        (∂_{EuclideanSpace.single (I 1) (1 : ℝ)} (linkChartCoordDistribution Ω f j)) =
        linkChartCoordDistribution Ω (f₂ I) j := by
    rw [lineDeriv_linkChartCoordDistribution f hf (I 1) j]
    exact lineDeriv_linkChartCoordDistribution (f₁ (I 1)) (hf₁ (I 1)) (I 0) j
  unfold linkJacobiChartDistribution
  simp_rw [hder₂, lineDeriv_linkChartCoordDistribution f hf]
  have hCoord (F : Vec l → Vec d) (hF : ContinuousOn F Ω) (k : Fin d) :
      ContinuousOn (fun p => ((F p k : ℝ) : ℂ)) Ω :=
    (Complex.ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) k)).continuous.comp_continuousOn hF
  have hB :
      (∑ q : Fin l, ∑ k : Fin d, Distribution.smulLeftCLM (hb j q k)
        (linkChartCoordDistribution Ω (f₁ q) k)) =
        Distribution.ofFun Ω (∑ q : Fin l, ∑ k : Fin d,
          fun p => b j q k p • ((f₁ q p k : ℝ) : ℂ)) volume ⊤ := by
    rw [ofFun_sum Finset.univ (fun q => ∑ k : Fin d,
      fun p => b j q k p • ((f₁ q p k : ℝ) : ℂ))
      (fun q _ => continuousOn_sum_fun _ _ (fun k _ =>
        (hb j q k).continuous.continuousOn.smul (hCoord _ (hf₁ q).continuousOn k)))]
    exact Finset.sum_congr rfl fun q _ =>
      ofFun_sum_smul_coord (b j q) (hb j q) (fun _ => f₁ q) (fun _ => hf₁ q) id
  have hC : (∑ k : Fin d, Distribution.smulLeftCLM (hc j k) (linkChartCoordDistribution Ω f k)) =
      Distribution.ofFun Ω (∑ k : Fin d, fun p => c j k p • ((f p k : ℝ) : ℂ)) volume ⊤ :=
    ofFun_sum_smul_coord (c j) (hc j) (fun _ => f) (fun _ => hf) (fun k => k)
  have haSum := continuousOn_sum_fun Finset.univ (fun I p => a I p • ((f₂ I p j : ℝ) : ℂ))
    (fun I _ => (ha I).continuous.continuousOn.smul (hCoord _ (hf₂ I).continuousOn j))
  have hbSum := continuousOn_sum_fun Finset.univ (fun q => ∑ k : Fin d,
      fun p => b j q k p • ((f₁ q p k : ℝ) : ℂ))
    (fun q _ => continuousOn_sum_fun Finset.univ (fun k p => b j q k p • ((f₁ q p k : ℝ) : ℂ))
      (fun k _ => (hb j q k).continuous.continuousOn.smul (hCoord _ (hf₁ q).continuousOn k)))
  have hcSum := continuousOn_sum_fun Finset.univ (fun k p => c j k p • ((f p k : ℝ) : ℂ))
    (fun k _ => (hc j k).continuous.continuousOn.smul (hCoord _ hf.continuousOn k))
  rw [ofFun_sum_smul_coord a ha f₂ hf₂ (fun _ => j), hB, hC,
    ← ofFun_sub haSum hbSum, ← ofFun_sub (haSum.sub hbSum) hcSum]
  apply ofFun_congr_of_eqOn
  intro p hp
  simp only [Finset.sum_apply, Pi.sub_apply, id_eq, ← Complex.coe_smul, smul_eq_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sub]
  exact congrArg Complex.ofReal (h p hp)

end

end Schauder
