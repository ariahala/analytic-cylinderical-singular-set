import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartTransfer
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartDifferential
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartPairing
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartCoefficients
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventDistribution
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventCore

/-! Weak angular Jacobi equations give coupled elliptic systems on link charts. -/

namespace Schauder

open MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions LineDeriv InnerProductSpace ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private theorem eq_add_of_sub_sub_eq_zero {G : Type*} [AddCommGroup G] {a b c : G}
    (h : a - b - c = 0) : a = b + c := by
  rwa [sub_sub, sub_eq_zero] at h

private theorem linkChartCoordDistribution_smul_eval (Ω : Opens (Vec l))
    (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
    (ρ : Vec l → ℝ) (hρ : ContinuousOn ρ Ω) (j : Fin d) (φ : 𝓓(Ω, ℝ)) :
    linkChartCoordDistribution Ω (fun p => ρ p • u p) j φ =
      ((∫ p in Ω, ρ p * ⟪u p, φ p • EuclideanSpace.single j 1⟫_ℝ : ℝ) : ℂ) := by
  let c : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hInt : LocallyIntegrableOn (fun p => c (u p)) Ω volume := by
    apply locallyIntegrableOn_of_locallyIntegrable_restrict
    exact (c.comp_memLp u).locallyIntegrable (by norm_num)
  have hWeight : LocallyIntegrableOn (fun p => (((ρ p • u p) j : ℝ) : ℂ)) Ω volume := by
    have heq : (fun p => (((ρ p • u p) j : ℝ) : ℂ)) = fun p => ρ p • c (u p) := by
      funext p
      exact map_smul c (ρ p) (u p)
    rw [heq]
    exact hInt.continuousOn_smul Ω.isOpen.isLocallyClosed hρ
  unfold linkChartCoordDistribution
  rw [Distribution.ofFun_apply hWeight,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Vec l)))
      (fun p hp => by
        change φ p • (((ρ p • u p) j : ℝ) : ℂ) = 0
        simp [φ.zero_on_compl hp]), ← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p => by
    change φ p • (((ρ p • u p) j : ℝ) : ℂ) =
      ((ρ p * ⟪u p, φ p • EuclideanSpace.single j 1⟫_ℝ : ℝ) : ℂ)
    have hcast : φ p • (((ρ p • u p) j : ℝ) : ℂ) =
        ((φ p * (ρ p • u p) j : ℝ) : ℂ) := by simp
    rw [hcast]
    apply congrArg Complex.ofReal
    simp [PiLp.smul_apply, smul_eq_mul, real_inner_smul_right,
      EuclideanSpace.inner_single_right] <;> ring

/-- The weak shifted Jacobi equation on the smooth core gives the chart
system with the density-weighted restriction of its order-zero datum.
The chart restriction and coefficients work for every solution and datum. -/
theorem LinkAtlas.exists_linkJacobi_inhomogeneous_weak_chart_system
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (Ω : Opens (Vec l)) (hc : IsCompact (closure (Ω : Set (Vec l))))
    (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
    (shift κ : ℝ) :
    let L := lowerLinkSobolevCLM A (Nat.zero_le 1)
    let jCore := shiftedJacobiCoreDomain A hsphere shift
    let tCore := shiftedJacobiCoreImage A hsphere shift
    let ρ (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
    ∃ (P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
      (a : (Fin 2 → Fin l) → Vec l → ℝ) (b : Fin d → Fin l → Fin d → Vec l → ℝ)
      (c : Fin d → Fin d → Vec l → ℝ)
      (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
      (hz : ∀ j k, ContDiff ℝ ∞ (c j k)),
      (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
        =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
      (∀ I p, p ∈ Ω → a I p = ρ p *
        (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1)) ∧
      ∀ (u f : LinkSobolev A 0),
        (∀ w : shiftedJacobiSmoothCore A hsphere shift,
          κ * ⟪u, L (jCore w)⟫_ℝ - ⟪u, tCore w⟫_ℝ = ⟪f, L (jCore w)⟫_ℝ) →
        ∀ j : Fin d,
          linkJacobiChartDistribution ha hb hz (linkChartCoordDistribution Ω (P u)) j =
            linkChartCoordDistribution Ω (fun p => ρ p • P f p) j := by
  intro L jCore tCore ρ
  obtain ⟨P, hP, hPair⟩ := A.exists_linkSobolev_zero_chartPairing hsphere i Ω Ω.isOpen hc hsource
  obtain ⟨a, b, c, ha, hb, hz, haeq, hcoef⟩ :=
    A.exists_smooth_weighted_jacobi_chart_coefficients hsphere i _ hc hsource shift κ
  refine ⟨P, a, b, c, ha, hb, hz, hP, fun I p hp => haeq I p (subset_closure hp), ?_⟩
  intro u f hweak j
  let T (f : Vec l → Vec d) := linkChartCoordDistribution Ω f
  let S (f : Vec l → Vec d) := linkJacobiChartDistribution ha hb hz (T f) j
  apply ContinuousLinearMap.ext
  intro φ
  let ψ (p : Vec l) : Vec d := φ p • EuclideanSpace.single j 1
  have hsupp : tsupport ψ ⊆ Ω := (tsupport_smul_subset_left _ _).trans φ.tsupport_subset
  obtain ⟨W, hW, hWzero⟩ := A.exists_smoothNormalSection_chart_test hsphere i ψ
    (φ.contDiff.smul contDiff_const) φ.hasCompactSupport.smul_right (hsupp.trans (subset_closure.trans hsource))
  obtain ⟨Z, hZ⟩ := A.exists_shiftedJacobi_smoothSection hsphere shift W
  let w : shiftedJacobiSmoothCore A hsphere shift :=
    ⟨(smoothLinkSobolev A hsphere 1 W, smoothLinkSobolev A hsphere 0 Z), W, Z, hZ, rfl⟩
  have hpull (Y : SmoothNormalSection A) :
      ⟪smoothLinkSobolev A hsphere 0 Y, smoothLinkSobolev A hsphere 0 W⟫_ℝ =
        ∫ p in Ω, Real.sqrt (linkChartMetric (A.param i) p).det *
          ⟪(Y.val (A.param i p)).val, ψ p⟫_ℝ := by
    rw [hPair ψ (φ.continuous.smul continuous_const) hsupp W
      (fun p hp => hW p (hsource (subset_closure hp))) hWzero]
    apply integral_congr_ae
    filter_upwards [hP Y] with p hp
    rw [hp]
  have hQ (v : LinkSobolev A 0) :
      S (P v) φ =
        (κ * ⟪v, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
          ⟪v, smoothLinkSobolev A hsphere 0 Z⟫_ℝ : ℝ) := by
    refine (denseRange_smoothLinkSobolev A hsphere 0).induction_on
      (p := fun x => S (P x) φ =
        ((κ * ⟪x, smoothLinkSobolev A hsphere 0 W⟫_ℝ -
          ⟪x, smoothLinkSobolev A hsphere 0 Z⟫_ℝ : ℝ) : ℂ)) v ?_ fun U => ?_
    · refine isClosed_eq ((continuous_linkJacobiChartDistribution_eval ha hb hz j φ).comp P.continuous) ?_
      have hcont (Y : SmoothNormalSection A) :
          Continuous (fun v : LinkSobolev A 0 => ⟪v, smoothLinkSobolev A hsphere 0 Y⟫_ℝ) :=
        continuous_id.inner continuous_const
      exact Complex.continuous_ofReal.comp (((hcont W).const_mul κ).sub (hcont Z))
    let Uchart (p : Vec l) := (U.val (A.param i p)).val
    have hTf (k : Fin d) : T (P (smoothLinkSobolev A hsphere 0 U)) k = T Uchart k := by
      apply Distribution.ofFun_congr_ae
      filter_upwards [hP U] with p hp
      exact congrArg (fun v : Vec d => ((v k : ℝ) : ℂ)) hp
    have hmatch : S (P (smoothLinkSobolev A hsphere 0 U)) = S Uchart :=
      congrArg (fun D => linkJacobiChartDistribution ha hb hz D j) (funext hTf)
    rw [hmatch]
    exact linkJacobiChartDistribution_eval_smooth A hsphere i Ω hc hsource shift κ ha hb hz
      U W Z hZ j φ hpull (fun V hV p hp => hcoef U V hV p (subset_closure hp) j)
  have h := hweak w
  change κ * ⟪u, lowerLinkSobolevCLM A (Nat.zero_le 1)
      (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ -
    ⟪u, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ =
      ⟪f, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ at h
  rw [shiftedJacobiCoreDomain_apply, shiftedJacobiCoreImage_apply] at h
  dsimp only [w] at h
  rw [lowerLinkSobolevCLM_smoothLinkSobolev] at h
  have hρ : ContinuousOn ρ Ω := (A.continuousOn_chartDensity i).mono (subset_closure.trans hsource)
  have hPairF := hPair ψ (φ.continuous.smul continuous_const) hsupp W
    (fun p hp => hW p (hsource (subset_closure hp))) hWzero f
  calc
    S (P u) φ = (⟪f, smoothLinkSobolev A hsphere 0 W⟫_ℝ : ℂ) :=
      (hQ u).trans (congrArg Complex.ofReal h)
    _ = _ := (congrArg Complex.ofReal hPairF).trans
      (linkChartCoordDistribution_smul_eval Ω (P f) ρ hρ j φ).symm

/-- Distributional chart equations for any order-zero jet satisfying the weak
Jacobi eigen-equation on the smooth core. -/
theorem LinkAtlas.exists_linkJacobi_weak_chart_system
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (i : Fin A.count)
    (Ω : Opens (Vec l)) (hc : IsCompact (closure (Ω : Set (Vec l))))
    (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
    (shift κ : ℝ) (u : LinkSobolev A 0)
    (hweak : ∀ w : shiftedJacobiSmoothCore A hsphere shift,
      ⟪u, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ = κ *
        ⟪u, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ) :
    ∃ (P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω))
      (a : (Fin 2 → Fin l) → Vec l → ℝ) (b : Fin d → Fin l → Fin d → Vec l → ℝ)
      (c : Fin d → Fin d → Vec l → ℝ)
      (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
      (hz : ∀ j k, ContDiff ℝ ∞ (c j k)),
      (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
        =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
      (∀ I p, p ∈ Ω → a I p = Real.sqrt (linkChartMetric (A.param i) p).det *
        (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1)) ∧
      ∀ j : Fin d,
        let T := linkChartCoordDistribution Ω (P u)
        let e (q : Fin l) : Vec l := EuclideanSpace.single q 1
        (∑ I : Fin 2 → Fin l, Distribution.smulLeftCLM (ha I) (∂_{e (I 0)} (∂_{e (I 1)} (T j)))) =
          (∑ q : Fin l, ∑ k : Fin d, Distribution.smulLeftCLM (hb j q k) (∂_{e q} (T k))) +
          (∑ k : Fin d, Distribution.smulLeftCLM (hz j k) (T k)) := by
  obtain ⟨P, a, b, c, ha, hb, hz, hP, hA, hSystem⟩ :=
    A.exists_linkJacobi_inhomogeneous_weak_chart_system hsphere i Ω hc hsource shift κ
  refine ⟨P, a, b, c, ha, hb, hz, hP, hA, fun j => ?_⟩
  have hForce := hSystem u 0 (fun w => by rw [hweak w, sub_self, inner_zero_left]) j
  let ρ (p : Vec l) := Real.sqrt (linkChartMetric (A.param i) p).det
  have hZero : linkChartCoordDistribution Ω (fun p => ρ p • P 0 p) j = 0 := by
    unfold linkChartCoordDistribution
    rw [← Distribution.ofFun_zero (Ω := Ω) (F := ℂ) (μ := volume) (n := ⊤)]
    apply Distribution.ofFun_congr_ae
    rw [map_zero]
    filter_upwards [Lp.coeFn_zero (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)] with p hp
    change (0 : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) p = (0 : Vec d) at hp
    change (((ρ p • (0 : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) p) j : ℝ) : ℂ) = 0
    simp only [hp, smul_zero, PiLp.zero_apply, Complex.ofReal_zero]
  exact eq_add_of_sub_sub_eq_zero (hForce.trans hZero)

end

end Schauder
