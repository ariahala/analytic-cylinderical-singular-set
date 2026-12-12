import Schauder.Geometry.Link.Spectral.LinkJacobiResolventChartDifferential
import Schauder.Geometry.Link.Spectral.LinkJacobiResolventPrincipalSymbol

/-!
# Local higher-order Sobolev regularity for the forced Jacobi equation

The common scalar elliptic principal part raises the local Sobolev order of
every component by one until the lower-order coupling has the forcing's
regularity. The solution then gains two orders over the forcing.
-/

namespace Schauder.Analyticity

open MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff Distributions ENNReal LineDeriv SchwartzMap

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- An `L²` function on a chart gives a distribution of local Sobolev order zero. -/
theorem isLocallySobolevAt_zero_of_memLp_restrict {Ω : Opens (Vec l)}
    {g : Vec l → ℂ} (hg : MemLp g 2 ((volume : Measure (Vec l)).restrict Ω))
    {x : Vec l} (hx : x ∈ Ω) :
    (Distribution.ofFun Ω g volume ⊤).IsLocallySobolevAt 0 x := by
  have hg₀ : MemLp ((Ω : Set (Vec l)).indicator g) 2 (volume : Measure (Vec l)) :=
    (memLp_indicator_iff_restrict Ω.isOpen.measurableSet.nullMeasurableSet).2 hg
  let G := hg₀.toLp ((Ω : Set (Vec l)).indicator g)
  have hG : TemperedDistribution.toDistribution Ω (G : 𝓢'(Vec l, ℂ)) =
      Distribution.ofFun Ω g volume ⊤ := by
    rw [TemperedDistribution.toDistribution_toTemperedDistribution]
    apply Distribution.ofFun_congr_ae
    filter_upwards [ae_restrict_of_ae hg₀.coeFn_toLp,
      ae_restrict_mem (μ := volume) Ω.isOpen.measurableSet] with p hp hpΩ
    simpa only [Set.indicator_of_mem hpΩ] using hp
  rw [← hG]
  exact (TemperedDistribution.memSobolev_zero_iff.mpr ⟨G, rfl⟩).isLocallySobolevAt_toDistribution hx

section

variable (A : LinkAtlas l Γ) (i : Fin A.count) (Ω : Opens (Vec l))
  (hc : IsCompact (closure (Ω : Set (Vec l))))
  (hsource : closure (Ω : Set (Vec l)) ⊆ (A.param i).source)
  {a : (Fin 2 → Fin l) → Vec l → ℝ} {b : Fin d → Fin l → Fin d → Vec l → ℝ}
  {c : Fin d → Fin d → Vec l → ℝ}
  (ha : ∀ I, ContDiff ℝ ∞ (a I)) (hb : ∀ j q k, ContDiff ℝ ∞ (b j q k))
  (hz : ∀ j k, ContDiff ℝ ∞ (c j k))
  (hPrincipal : ∀ I p, p ∈ Ω → a I p = Real.sqrt (linkChartMetric (A.param i) p).det *
    (linkChartMetric (A.param i) p)⁻¹ (I 0) (I 1))

include A i hc hsource hPrincipal

set_option maxHeartbeats 600000 in
/-- A solution of the distributional Jacobi chart equation that is locally
`L²` at a point gains two derivatives over the density-weighted forcing there. -/
theorem isLocallySobolevAt_add_two_of_linkJacobi_chart_forcing
    {T F : Fin d → 𝓓'(Ω, ℂ)}
    (hEq : ∀ j, linkJacobiChartDistribution ha hb hz T j = F j)
    {x : Vec l} (hx : x ∈ Ω) (hBase : ∀ j, (T j).IsLocallySobolevAt 0 x)
    (m : ℕ) (hForcing : ∀ j, (F j).IsLocallySobolevAt (m : ℝ) x)
    (j : Fin d) : (T j).IsLocallySobolevAt ((m : ℝ) + 2) x := by
  let e (q : Fin l) : Vec l := EuclideanSpace.single q 1
  let first (j : Fin d) : 𝓓'(Ω, ℂ) :=
    ∑ q : Fin l, ∑ k : Fin d, Distribution.smulLeftCLM (hb j q k) (∂_{e q} (T k))
  let zeroth (j : Fin d) : 𝓓'(Ω, ℂ) :=
    ∑ k : Fin d, Distribution.smulLeftCLM (hz j k) (T k)
  have hSystem (j : Fin d) :
      (∑ I : Fin 2 → Fin l, (1 : ℂ) • Distribution.smulLeftCLM (ha I)
        (∂^{e ∘ I} (T j))) = F j + zeroth j + first j := by
    have hTwo (I : Fin 2 → Fin l) :
        ∂^{e ∘ I} (T j) = ∂_{e (I 0)} (∂_{e (I 1)} (T j)) := rfl
    have h := congrArg (fun z : 𝓓'(Ω, ℂ) => z + zeroth j + first j) (hEq j)
    simpa only [hTwo, one_smul, linkJacobiChartDistribution, sub_add_cancel, first, zeroth, e]
      using h
  have hSymbol (ξ : Vec l) (hξ : ξ ≠ 0) :
      constCoeffPrincipalSymbol Finset.univ (fun I => (1 : ℂ) * (a I x : ℂ))
        (fun (I : Fin 2 → Fin l) => e ∘ I) 2 ξ ≠ 0 := by
    simpa only [one_mul, e, Function.comp_def] using weighted_jacobi_principal_symbol_ne_zero A i
      (closure Ω) hc hsource x (subset_closure hx) a (fun I => hPrincipal I x hx) ξ hξ
  have hStep (s : ℝ) (hs : s - 1 ≤ (m : ℝ)) (hU : ∀ k, (T k).IsLocallySobolevAt s x)
      (j : Fin d) : (T j).IsLocallySobolevAt (s + 1) x := by
    have hSum {ι : Type} [Fintype ι] (g : ι → 𝓓'(Ω, ℂ))
        (hg : ∀ i, (g i).IsLocallySobolevAt (s - 1) x) :
        (∑ i, g i).IsLocallySobolevAt (s - 1) x :=
      Finset.sum_induction _ (fun S : 𝓓'(Ω, ℂ) => S.IsLocallySobolevAt (s - 1) x)
        (fun _ _ => Distribution.IsLocallySobolevAt.add)
        (Distribution.isLocallySobolevAt_zero_iff.mpr hx) (fun i _ => hg i)
    have hFirst : (first j).IsLocallySobolevAt (s - 1) x :=
      hSum _ fun q => hSum _ fun k => ((hU k).lineDerivOp (e q)).smulLeftCLM (hb j q k)
    have hZeroth : (zeroth j).IsLocallySobolevAt (s - 1) x :=
      hSum _ fun k => ((hU k).mono (sub_le_self _ zero_le_one)).smulLeftCLM (hz j k)
    have hRight := (((hForcing j).mono hs).add hZeroth).add hFirst
    have hLeft : (∑ I : Fin 2 → Fin l, (1 : ℂ) • Distribution.smulLeftCLM (ha I)
        (∂^{e ∘ I} (T j))).IsLocallySobolevAt (s - 1) x := (hSystem j).symm ▸ hRight
    have hReg : (T j).IsLocallySobolevAt (s - 1 + ((2 : ℕ) : ℝ)) x :=
      Distribution.IsLocallySobolevAt.of_sum_smul_smulLeftCLM_iteratedLineDerivOp
        (Ω := Ω) (t := Finset.univ) (c := fun _ => 1) (k := fun _ => 2)
        (m := fun I => e ∘ I) (M := 2) (T := T j) (x := x) (s := s - 1)
        ha (fun _ _ => le_rfl) hSymbol hLeft
    have hOrder : s - 1 + ((2 : ℕ) : ℝ) = s + 1 := by norm_num <;> ring
    exact hOrder ▸ hReg
  have hUp (n : ℕ) (hn : n ≤ m + 2) : ∀ j, (T j).IsLocallySobolevAt (n : ℝ) x := by
    induction n with
    | zero => simpa only [Nat.cast_zero] using hBase
    | succ n ih =>
      have hnm : (n : ℝ) ≤ (m : ℝ) + 1 := by
        exact_mod_cast (show n ≤ m + 1 by omega)
      simpa only [Nat.cast_succ] using
        hStep n (sub_le_iff_le_add.mpr hnm) (ih (Nat.le_of_succ_le hn))
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hUp (m + 2) le_rfl j

/-- The finite-order gain for chart solutions represented by `L²` vectors. -/
theorem isLocallySobolevAt_add_two_of_linkJacobi_chart_forcing_lp
    (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) {F : Fin d → 𝓓'(Ω, ℂ)}
    (hEq : ∀ j, linkJacobiChartDistribution ha hb hz (linkChartCoordDistribution Ω u) j = F j)
    {x : Vec l} (hx : x ∈ Ω) (m : ℕ) (hForcing : ∀ j, (F j).IsLocallySobolevAt (m : ℝ) x)
    (j : Fin d) : (linkChartCoordDistribution Ω u j).IsLocallySobolevAt ((m : ℝ) + 2) x := by
  let coord (k : Fin d) : Vec d →L[ℝ] ℂ := Complex.ofRealCLM.comp (EuclideanSpace.proj k)
  have hBase (k : Fin d) : (linkChartCoordDistribution Ω u k).IsLocallySobolevAt 0 x :=
    isLocallySobolevAt_zero_of_memLp_restrict ((coord k).comp_memLp u) hx
  exact isLocallySobolevAt_add_two_of_linkJacobi_chart_forcing A i Ω hc hsource ha hb hz
    hPrincipal hEq hx hBase m hForcing j

/-- An `L²` chart solution has every local Sobolev order at a point where the
density-weighted forcing has every local Sobolev order. -/
theorem isLocallySobolevAt_of_linkJacobi_chart_forcing_all_orders
    (u : Lp (Vec d) 2 ((volume : Measure (Vec l)).restrict Ω)) {F : Fin d → 𝓓'(Ω, ℂ)}
    (hEq : ∀ j, linkJacobiChartDistribution ha hb hz (linkChartCoordDistribution Ω u) j = F j)
    {x : Vec l} (hx : x ∈ Ω) (hForcing : ∀ (s : ℝ) (j : Fin d), (F j).IsLocallySobolevAt s x)
    {s : ℝ} (j : Fin d) : (linkChartCoordDistribution Ω u j).IsLocallySobolevAt s x := by
  obtain ⟨m, hm⟩ := exists_nat_ge s
  exact (isLocallySobolevAt_add_two_of_linkJacobi_chart_forcing_lp A i Ω hc hsource ha hb hz
    hPrincipal u hEq hx m (hForcing m) j).mono (hm.trans (le_add_of_nonneg_right (by norm_num)))

end

end Schauder.Analyticity
