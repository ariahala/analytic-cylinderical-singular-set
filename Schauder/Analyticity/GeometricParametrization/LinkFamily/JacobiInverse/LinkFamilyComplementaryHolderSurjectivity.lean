import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyComplementarySmoothDataHolder
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyHolderSmoothApproximation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyHolderSmoothComplementaryApproximation
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySmoothSequenceLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilyUniformHeightLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyProjectedJacobiJetLimit
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilySmoothHeightComplement
import Schauder.Analyticity.GeometricParametrization.LinkFamily.JacobiInverse.LinkFamilyProjectedJacobiFDeriv

/-! # The general-data complementary solution of the shifted Jacobi equation -/

namespace Schauder.Analyticity

open Filter Metric Set TauCeti
open scoped ContDiff NNReal Topology

variable {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ} {α : ℝ≥0}

set_option maxHeartbeats 2200000 in
/-- The shifted Jacobi operator on the degree-one complement has a uniformly
bounded Hölder solution for every complementary Hölder datum. The conclusion
uses the actual pointwise two-jet formula of the global curvature derivative. -/
theorem AnnularChartCover.exists_holderHeight_complement_of_projectedJacobi
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : k = l + 1)
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : linkNormalHolderCurvatureSpace C α,
      holderCurvatureDegreeOneL C α k f = 0 →
      ∃ V : linkNormalHolderHeightSpace C α,
        holderHeightDegreeOneL C hα₁.le k V = 0 ∧ ‖V‖ ≤ B * ‖f‖ ∧
        ∀ (j : Fin C.count) (p : C.curvatureChartCore j),
          let hp : (p : Vec l) ∈ (A.param (C.index j)).source :=
            (C.good j).2 (closedBall_subset_closedBall
              (le_mul_of_one_le_left (C.good j).1.le (by norm_num)) p.property)
          projectedNormalGraphCurvatureLinearizationOfJet A (holderHeightSection C V)
            (C.index j) ⟨p.val, hp⟩ = f.val j p := by
  obtain ⟨R, hR, hApprox⟩ := C.exists_smooth_holderCurvatureApproximation hsphere hα hα₁.le
  obtain ⟨s, W, S, _, hS, hWeak, hSolve⟩ :=
    exists_linkDegreeOneComplement_shiftedJacobi_smoothDataHolder_bound C hsphere k hα hα₁
  let P := holderCurvatureComplementL C hsphere hα₁.le k
  let Q : linkNormalHolderCurvatureSpace C α →L[ℝ] linkNormalHolderCurvatureSpace C α :=
    (holderCurvatureDegreeOneL C α k).ker.subtypeL.comp P
  let D := 1 + S * (‖Q‖ * R)
  have hD₀ : 0 ≤ S * (‖Q‖ * R) := mul_nonneg hS.le (mul_nonneg Q.opNorm_nonneg hR.le)
  have hD : 0 < D := add_pos_of_pos_of_nonneg zero_lt_one hD₀
  refine ⟨4 * D, mul_pos (by norm_num) hD, ?_⟩
  intro f hf
  obtain ⟨F, hFbound, hFlim⟩ := hApprox f
  obtain ⟨G, _, hGproj, hGbound, hGlim⟩ :=
    exists_smooth_complementary_approx_of_tendstoUniformly C hsphere hα₁.le k f hf F R hFbound hFlim
  let g (n : ℕ) := holderHeightToCurvatureL C hα₁.le (smoothLinkHolderHeight C hα₁.le (G n))
  have hgrep (n : ℕ) (j : Fin C.count) (p : C.curvatureChartCore j) :
      ((G n).val (A.param (C.index j) p)).val = (g n).val j p := by
    rw [holderHeightToCurvatureL_apply, smoothLinkHolderHeight_apply]
    rfl
  have hgeval (n : ℕ) (θ : Γ) : holderCurvatureEvalL C α θ (g n) = ((G n).val θ).val := by
    rw [holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection,
      holderHeightSection_smoothLinkHolderHeight]
  have hgunif : TendstoUniformly (fun n θ => holderCurvatureEvalL C α θ (g n))
      (fun θ => holderCurvatureEvalL C α θ f) atTop := by
    simpa only [hgeval] using hGlim
  have hgangular := tendsto_holderCurvatureJetL_of_tendstoUniformly C hgunif
  choose a U ha hU hUcomplement hUeq hUnorm using fun n => hSolve (g n) (G n) (hGproj n) (hgrep n)
  have hAmbient (n : ℕ) : (a n).val.val = holderCurvatureJetL C α (g n) := by
    rw [holderCurvatureJetL_eq_smoothLinkSobolev C hsphere (g n) (G n) (hgrep n), ha n]
  have haCauchy : CauchySeq a := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hgangular.cauchySeq ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change dist (a m).val.val (a n).val.val < ε
    rw [hAmbient m, hAmbient n]
    exact hN m hm n hn
  let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
  have hUangular (n : ℕ) : smoothLinkSobolev A hsphere 0 (U n) = L (W (a n)) := by
    rw [← hU n]
    exact (lowerLinkSobolevCLM_smoothLinkSobolev A hsphere (Nat.zero_le 1) (U n)).symm
  have hUCauchy : CauchySeq (fun n => smoothLinkSobolev A hsphere 0 (U n)) := by
    have h := (L.uniformContinuous.comp W.uniformContinuous).comp_cauchySeq haCauchy
    change CauchySeq (fun n => L (W (a n))) at h
    simpa only [hUangular] using h
  let R₀ : ℝ≥0 := (D * ‖f‖).toNNReal
  have hR₀ : (R₀ : ℝ) = D * ‖f‖ := Real.coe_toNNReal _ (mul_nonneg hD.le (norm_nonneg f))
  have hbound (n : ℕ) : ‖smoothLinkHolderHeight C hα₁.le (U n)‖ ≤ R₀ := by
    rw [hR₀]
    calc
      _ ≤ S * ‖g n‖ := hUnorm n
      _ ≤ S * ((‖Q‖ * R) * ‖f‖) := mul_le_mul_of_nonneg_left (hGbound n) hS.le
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by dsimp only [D]; linarith) (norm_nonneg f)
  obtain ⟨V, hVnorm, hVjets⟩ := C.exists_holderHeight_of_cauchySeq_smoothLinkSobolev_zero
    hsphere hα hα₁.le U R₀ hbound hUCauchy
  let Vn (n : ℕ) := smoothLinkHolderHeight C hα₁.le (U n)
  have hVcomp : holderHeightDegreeOneL C hα₁.le k V = 0 := by
    let T := holderHeightToCurvatureL C hα₁.le
    let J := holderCurvatureJetL C α
    let π := (linkDegreeOneSubspace A k).orthogonalProjectionOnto
    have hVal := C.tendstoUniformly_holderHeightSection_of_zero_jet Vn V (fun j => hVjets j 0)
    have hU := tendsto_holderCurvatureJetL_of_tendstoUniformly C
      (f := fun n => T (Vn n)) (g := T V) (by
        simpa only [T, holderCurvatureEvalL_heightToCurvature_eq_holderHeightSection] using hVal)
    have hLim : Tendsto (fun n => π (J (T (Vn n)))) atTop
        (𝓝 (holderHeightDegreeOneL C hα₁.le k V)) := (π.continuous.tendsto _).comp hU
    refine tendsto_nhds_unique_of_eventuallyEq hLim tendsto_const_nhds (Eventually.of_forall fun n => ?_)
    exact holderHeightDegreeOneL_smoothLinkHolderHeight_eq_zero_of_mem_orderZeroComplement
      C hsphere hα₁.le k (U n) (hUcomplement n)
  have hVbounded : ‖V‖ ≤ (4 * D) * ‖f‖ := by
    rw [hR₀, ← mul_assoc] at hVnorm
    exact hVnorm
  refine ⟨V, hVcomp, hVbounded, ?_⟩
  intro j p hp
  let q : C.heightChartOpens j := C.coreToHeight j p
  let p₀ : (A.param (C.index j)).source := ⟨p.val, hp⟩
  let Uj (n : ℕ) (x : Vec l) := ((U n).val (A.param (C.index j) x)).val
  let Vj (x : Vec l) := (holderHeightSection C V (A.param (C.index j) x)).val
  have hUg (n : ℕ) : ∀ x : C.heightChartOpens j, Uj n x = (Vn n).val j x :=
    fun x => (smoothLinkHolderHeight_apply C hα₁.le (U n) j x).symm
  have hVg : ∀ x : C.heightChartOpens j, Vj x = V.val j x := holderHeightSection_apply C V j
  have hVdiff : ContDiffAt ℝ 2 Vj p.val :=
    ((V.val j).contDiffOn hVg).contDiffAt ((C.heightChartOpens j).isOpen.mem_nhds q.property)
  have hUdiff (n : ℕ) : ContDiffAt ℝ 2 (Uj n) p.val :=
    ((U n).property (C.index j) 2).contDiffAt ((A.param (C.index j)).open_source.mem_nhds hp)
  have hjet (m : Fin 3) : Tendsto (fun n => iteratedFDeriv ℝ (m : ℕ) (Uj n) p.val)
      atTop (𝓝 (iteratedFDeriv ℝ (m : ℕ) Vj p.val)) := by
    have h := (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp (hVjets j m)).tendsto_at q
    have hEq (n : ℕ) : iteratedFDeriv ℝ (m : ℕ) (Uj n) p.val = ((Vn n).val j).iteratedFDeriv m q :=
      ((Vn n).val j).iteratedFDeriv_eq (hUg n) m q
    have hEqV : iteratedFDeriv ℝ (m : ℕ) Vj p.val = (V.val j).iteratedFDeriv m q :=
      (V.val j).iteratedFDeriv_eq hVg m q
    simpa only [hEq, hEqV] using h
  have hval : Tendsto (fun n => Uj n p.val) atTop (𝓝 (Vj p.val)) := by
    let E := continuousMultilinearCurryFin0 ℝ (Vec l) (Vec d)
    have h := (E.continuous.tendsto _).comp (hjet 0)
    exact h
  have hOperator := tendsto_projectedNormalGraphCurvatureLinearizationOfJet A (C.index j) p₀
    (fun n => (U n).val) (holderHeightSection C V) hUdiff hVdiff hval (hjet 1) (hjet 2)
  have hForcing : Tendsto (fun n => ((G n).val (A.param (C.index j) p)).val) atTop
      (𝓝 (f.val j p)) := by
    have h := hGlim.tendsto_at (A.param (C.index j) p)
    simpa only [holderCurvatureEvalL_chart] using h
  refine tendsto_nhds_unique_of_eventuallyEq hOperator hForcing (Eventually.of_forall fun n => ?_)
  change projectedNormalGraphCurvatureLinearizationOfJet A (U n).val (C.index j) p₀ =
    ((G n).val (A.param (C.index j) p)).val
  rw [projectedNormalGraphCurvatureLinearizationOfJet_eq_shiftedJacobi A hsphere (U n)]
  have hdim : (l : ℝ) = (k : ℝ) - 1 := by rw [hk, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [hdim]
  exact hUeq n (C.index j) p₀

set_option maxHeartbeats 850000 in
/-- The actual complementary Hölder curvature derivative has a uniformly
bounded preimage for every complementary forcing. -/
theorem AnnularChartCover.exists_norm_le_preimage_holderComplementaryCurvatureDerivative
    (C : AnnularChartCover A) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k : ℕ) (hk : k = l + 1)
    (hα : 0 < α) (hα₁ : α < 1)
    (M : linkNormalHolderHeightSpace C α → linkNormalHolderCurvatureSpace C α)
    {ε : ℝ} (hε : 0 < ε) (hM : AnalyticAt ℝ M 0)
    (hGeo : RepresentsProjectedLinkCurvature C ε M) :
    ∃ B : ℝ, 0 < B ∧ ∀ f : (holderCurvatureDegreeOneL C α k).ker,
      ∃ V : (holderHeightDegreeOneL C hα₁.le k).ker,
        holderComplementaryCurvatureDerivative C hsphere hα₁.le k M V = f ∧
        ‖V.val‖ ≤ B * ‖f.val‖ := by
  obtain ⟨B, hB, hsolve⟩ := C.exists_holderHeight_complement_of_projectedJacobi
    hsphere k hk hα hα₁
  refine ⟨B, hB, fun f => ?_⟩
  obtain ⟨V, hVcomp, hVnorm, hVeq⟩ := hsolve f.val f.property
  let X : (holderHeightDegreeOneL C hα₁.le k).ker := ⟨V, hVcomp⟩
  refine ⟨X, ?_, hVnorm⟩
  exact holderComplementaryCurvatureDerivative_apply_eq_of_projectedJacobi_chart
    C hsphere hα₁.le k M hε hM hGeo X f hVeq

end Schauder.Analyticity
