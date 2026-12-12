import TauCeti.Analysis.Distribution.SmulLeft
import TauCeti.Analysis.Sobolev.WeakDeriv.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Schauder.Geometry.Link.Charts.LinkCharts

/-! Distributional differentiation and evaluation of the link chart functions. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv InnerProductSpace ENNReal

variable {l : ℕ} {Ω : Opens (Vec l)}
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem lineDerivOp_ofFun_of_contDiffOn {f : Vec l → F}
    (hf : ContDiffOn ℝ 1 f Ω) (v : Vec l) :
    ∂_{v} (Distribution.ofFun Ω f volume ⊤) =
      Distribution.ofFun Ω (fun x => fderiv ℝ f x v) volume ⊤ := by
  have hw := hf.hasWeakFDerivOn_fderiv.hasWeakLineDerivOn v (μ := volume)
  ext φ
  rw [Distribution.lineDerivOp_apply_apply, Distribution.ofFun_apply hw.locallyIntegrableOn,
    Distribution.ofFun_apply hw.locallyIntegrableOn_deriv]
  have htest (p : Vec l) : (- ∂_{v} φ) p = - lineDeriv ℝ (φ : Vec l → ℝ) p v := by
    change -(TestFunction.lineDerivCLM ℝ v φ : 𝓓(Ω, ℝ)) p = _
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp)]
  simp only [htest, neg_smul, integral_neg,
    hw.integral_lineDeriv_smul_eq_neg_integral_smul φ, neg_neg]

theorem smulLeftCLM_ofFun_of_contDiffOn {f : Vec l → F} {g : Vec l → ℝ}
    (hg : ContDiff ℝ ∞ g) (hf : ContDiffOn ℝ 0 f Ω) :
    Distribution.smulLeftCLM hg (Distribution.ofFun Ω f volume ⊤) =
      Distribution.ofFun Ω (fun x => g x • f x) volume ⊤ := by
  have hfi : LocallyIntegrableOn f Ω (volume : Measure (Vec l)) :=
    hf.continuousOn.locallyIntegrableOn Ω.isOpen.measurableSet
  have hgfi : LocallyIntegrableOn (fun x => g x • f x) Ω (volume : Measure (Vec l)) :=
    (hg.continuous.continuousOn.smul hf.continuousOn).locallyIntegrableOn Ω.isOpen.measurableSet
  ext φ
  rw [Distribution.smulLeftCLM_apply, Distribution.ofFun_apply hfi, Distribution.ofFun_apply hgfi]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change (TestFunction.smulLeftCLM hg φ p) • f p = φ p • g p • f p
    rw [TestFunction.smulLeftCLM_apply, smul_eq_mul, mul_comm (g p) (φ p), mul_smul]

private theorem locallyIntegrableOn_complex_ofLp {d : ℕ}
    (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) (j : Fin d) :
    LocallyIntegrableOn (fun p => ((u p j : ℝ) : ℂ)) Ω volume := by
  apply locallyIntegrableOn_of_locallyIntegrable_restrict
  let c : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  exact (c.comp_memLp u).locallyIntegrable (by norm_num)

theorem continuous_linkChart_distributionValue {d : ℕ} (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    Continuous (fun u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω) =>
      Distribution.ofFun Ω (fun p => ((u p j : ℝ) : ℂ)) volume ⊤ φ) := by
  let f (p : Vec l) : Vec d := φ p • EuclideanSpace.single j 1
  have hfm : MemLp f 2 ((volume : Measure (Vec l)).restrict Ω) :=
    (φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.smul_right)
  let g := hfm.toLp f
  have hval (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) :
      Distribution.ofFun Ω (fun p => ((u p j : ℝ) : ℂ)) volume ⊤ φ = (⟪u, g⟫_ℝ : ℂ) := by
    rw [Distribution.ofFun_apply (locallyIntegrableOn_complex_ofLp u j),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Vec l)))
        (fun p hp => by change φ p • ((u p j : ℝ) : ℂ) = 0; simp [φ.zero_on_compl hp]), L2.inner_def,
      ← integral_complex_ofReal]
    apply integral_congr_ae
    filter_upwards [hfm.coeFn_toLp] with p hp
    change φ p • ((u p j : ℝ) : ℂ) = (⟪u p, g p⟫_ℝ : ℂ)
    rw [hp, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [f, smul_eq_mul]
  simp_rw [hval]
  exact Complex.continuous_ofReal.comp (continuous_id.inner continuous_const)

end Schauder
