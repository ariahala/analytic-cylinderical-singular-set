import Schauder.Geometry.Link.Spectral.LinkJacobiResolventWeakChart
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventPrincipalSymbol
import Schauder.Analysis.Sobolev.CoupledEllipticRegularity
import Schauder.Analysis.Sobolev.SmoothLocalSobolevRepresentative
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! Interior smoothness of the local value of a weak Jacobi mode. -/

namespace Schauder

open TauCeti Set Metric MeasureTheory TopologicalSpace
open scoped ContDiff Distributions LineDeriv SchwartzMap InnerProductSpace ENNReal

noncomputable section

variable {l d : ℕ} {Γ : Set (Vec d)}

private abbrev JacobiWeakLowerIndex (l d : ℕ) := (Fin l × Fin d) ⊕ Fin d

private def jacobiWeakLowerOrder : JacobiWeakLowerIndex l d → ℕ
  | .inl _ => 1
  | .inr _ => 0

private def jacobiWeakLowerDir :
    (I : JacobiWeakLowerIndex l d) → Fin (jacobiWeakLowerOrder I) → Vec l
  | .inl (q, _) => fun _ => EuclideanSpace.single q 1
  | .inr _ => Fin.elim0

/-- The local values of a weak Jacobi mode have smooth versions on a
neighborhood of every point of every chart source. -/
theorem LinkAtlas.exists_smooth_local_value_of_weak_jacobi_mode
    (A : LinkAtlas l Γ) (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (shift κ : ℝ)
    (u : LinkSobolev A 0)
    (hweak : ∀ w : shiftedJacobiSmoothCore A hsphere shift,
      ⟪u, shiftedJacobiCoreImage A hsphere shift w⟫_ℝ = κ *
        ⟪u, lowerLinkSobolevCLM A (Nat.zero_le 1) (shiftedJacobiCoreDomain A hsphere shift w)⟫_ℝ)
    (i : Fin A.count) (x : Vec l) (hx : x ∈ (A.param i).source) :
    ∃ Ω : Opens (Vec l), x ∈ Ω ∧ (Ω : Set (Vec l)) ⊆ (A.param i).source ∧
      ∃ P : LinkSobolev A 0 →L[ℝ] Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω),
        (∀ U : SmoothNormalSection A, P (smoothLinkSobolev A hsphere 0 U)
          =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => (U.val (A.param i p)).val) ∧
        ∃ g : Vec l → Vec d, ContDiffOn ℝ ∞ g Ω ∧ P u =ᵐ[(volume : Measure (Vec l)).restrict Ω] g := by
  obtain ⟨r, hr, hrsource⟩ := nhds_basis_closedBall.mem_iff.mp ((A.param i).open_source.mem_nhds hx)
  let Ω : Opens (Vec l) := ⟨ball x r, isOpen_ball⟩
  have hxΩ : x ∈ Ω := mem_ball_self hr
  have hc : IsCompact (closure (Ω : Set (Vec l))) :=
    (isCompact_closedBall x r).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source :=
    closure_ball_subset_closedBall.trans hrsource
  obtain ⟨P, a, b, c, ha, hb, hzero, hP, hA, hEq⟩ :=
    A.exists_linkJacobi_weak_chart_system hsphere i Ω hc hsource shift κ u hweak
  let T := linkChartCoordDistribution Ω (P u)
  let coord (j : Fin d) : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj j)
  have hm (j : Fin d) :
      MemLp ((Ω : Set (Vec l)).indicator (fun p => coord j (P u p))) 2 (volume : Measure (Vec l)) :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2
      ((coord j).comp_memLp (P u))
  let F (j : Fin d) := (hm j).toLp _
  have hF (j : Fin d) : F j =ᵐ[(volume : Measure (Vec l)).restrict Ω] fun p => coord j (P u p) := by
    filter_upwards [ae_restrict_of_ae (hm j).coeFn_toLp,
      ae_restrict_mem (μ := (volume : Measure (Vec l))) Ω.isOpen.measurableSet] with p hp hΩ
    simpa only [Set.indicator_of_mem hΩ] using hp
  have hTD (j : Fin d) : TemperedDistribution.toDistribution Ω (F j : 𝓢'(Vec l, ℂ)) = T j := by
    rw [TemperedDistribution.toDistribution_toTemperedDistribution]
    exact Distribution.ofFun_congr_ae (hF j)
  let e (q : Fin l) : Vec l := EuclideanSpace.single q 1
  let B (j : Fin d) : JacobiWeakLowerIndex l d → Vec l → ℝ :=
    Sum.elim (fun q => b j q.1 q.2) (c j)
  let comp : JacobiWeakLowerIndex l d → Fin d := Sum.elim Prod.snd id
  have hB (j : Fin d) (I : JacobiWeakLowerIndex l d) : ContDiff ℝ ∞ (B j I) := by
    cases I with
    | inl q => exact hb j q.1 q.2
    | inr k => exact hzero j k
  have hsys (j : Fin d) :
      (∑ I : Fin 2 → Fin l, (1 : ℂ) • Distribution.smulLeftCLM (ha I) (∂^{e ∘ I} (T j))) =
        ∑ I : JacobiWeakLowerIndex l d, Distribution.smulLeftCLM (hB j I)
          (∂^{jacobiWeakLowerDir I} (T (comp I))) := by
    have htwo (I : Fin 2 → Fin l) :
        (∂^{e ∘ I} (T j)) = ∂_{e (I 0)} (∂_{e (I 1)} (T j)) := rfl
    have hfirst (q : Fin l) (k : Fin d) :
        Distribution.smulLeftCLM (hB j (.inl (q, k)))
          (∂^{jacobiWeakLowerDir (.inl (q, k))} (T (comp (.inl (q, k))))) =
        Distribution.smulLeftCLM (hb j q k) (∂_{e q} (T k)) := rfl
    have hlast (k : Fin d) :
        Distribution.smulLeftCLM (hB j (.inr k))
          (∂^{jacobiWeakLowerDir (l := l) (.inr k)} (T (comp (.inr k)))) =
        Distribution.smulLeftCLM (hzero j k) (T k) := rfl
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [one_smul, htwo, hfirst, hlast]
    exact hEq j
  have hreg (y : Vec l) (hy : y ∈ Ω) (s : ℝ) (j : Fin d) :
      (TemperedDistribution.toDistribution Ω (F j : 𝓢'(Vec l, ℂ))).IsLocallySobolevAt s y := by
    rw [hTD]
    have hbase (j : Fin d) : (T j).IsLocallySobolevAt 0 y := by
      rw [← hTD]
      exact (TemperedDistribution.memSobolev_zero_iff.mpr ⟨F j, rfl⟩).isLocallySobolevAt_toDistribution hy
    exact isLocallySobolevAt_of_coupled_elliptic_system T hy hbase Finset.univ (fun _ => 1)
      ha (fun I j => e (I j)) (fun _ _ => le_rfl)
      (fun ξ hξ => by
        simpa only [one_mul] using weighted_jacobi_principal_symbol_ne_zero
          A i _ hc hsource y (subset_closure hy) a (fun I => hA I y hy) ξ hξ)
      Finset.univ comp hB jacobiWeakLowerDir (fun I _ => by cases I <;> simp [jacobiWeakLowerOrder])
      hsys j s
  have hrad : 0 < r / 2 := half_pos hr
  have hclosed : closedBall x (r / 2) ⊆ Ω := closedBall_subset_ball (half_lt_self hr)
  let V : Opens (Vec l) := ⟨ball x (r / 2), isOpen_ball⟩
  have hV : (V : Set (Vec l)) ⊆ Ω := ball_subset_closedBall.trans hclosed
  choose g hg hrep using fun j : Fin d =>
    TauCeti.exists_smooth_ae_eq_ball_of_forall_isLocallySobolevAt Ω (F j)
      (fun y hy s => hreg y hy s j) hclosed
  let G (p : Vec l) : Vec d := WithLp.toLp 2 (fun j => (g j p).re)
  have hG : ContDiff ℝ ∞ G :=
    (contDiff_piLp 2).mpr fun j => Complex.reCLM.contDiff.comp (hg j)
  have hμ : (volume : Measure (Vec l)).restrict V ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ hV
  have hle : (volume : Measure (Vec l)).restrict V ≤
      (1 : ℝ≥0∞) • volume.restrict Ω := by simpa only [one_smul] using hμ
  have h₁ : (1 : ℝ≥0∞) ≠ ⊤ := by simp
  let L : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω) →L[ℝ]
      Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict V) :=
    Lp.LpToLpOfMeasureLeSMul h₁ hle
  have hL (v : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) :
      L v =ᵐ[(volume : Measure (Vec l)).restrict V] v :=
    Lp.coeFn_LpToLpOfMeasureLeSMul h₁ hle v
  refine ⟨V, mem_ball_self hrad, hV.trans (subset_closure.trans hsource), L.comp P,
    fun U => (hL _).trans (ae_mono hμ (hP U)), G, hG.contDiffOn, ?_⟩
  refine (hL (P u)).trans ?_
  have hcoord (j : Fin d) : ∀ᵐ p ∂((volume : Measure (Vec l)).restrict V), (P u p) j = G p j := by
    filter_upwards [ae_mono hμ (hF j), hrep j] with p hp hgp
    exact congrArg Complex.re (hp.symm.trans hgp)
  filter_upwards [ae_all_iff.mpr hcoord] with p hp
  exact PiLp.ext (fun j => hp j)

end

end Schauder
