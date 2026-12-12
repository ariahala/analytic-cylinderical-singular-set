import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHighSourceTaylorCancellation
import Schauder.Analyticity.ProjectedSystem.Translation.SimonWeakTranslationGeometricJet
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonCovariantAreaUniformTaylor

/-! # Uniform immersion on the closed chart cores for small represented jets -/

namespace Schauder.Analyticity

open BesselPotentialSpace Filter Metric Module Set
open scoped BesselPotentialSpace ContDiff Topology

noncomputable section

variable {l d k n m : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
  {ι : Type*} [Fintype ι] {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {U : Set (linkDegreeOneSubspace A k)}
  {v : linkDegreeOneSubspace A k → NormalSection Γ}

local notation "𝒥" => SimonAreaFirstJet (linkDegreeOneSubspace A k) n d l

set_option maxSynthPendingDepth 5
set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 2200000
set_option cleanup.letToHave false

private theorem covariant_density_eq_raw_shear (hk : k = l+1) (i : Fin A.count) (x : Vec l) (z : 𝒥) :
    simonCovariantAreaFirstJetDensity A v hk i x z =
      simonAreaFirstJetDensity A v hk i x (simonTranslationChartShear A i x z) := rfl

private theorem eventually_positive_on_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} (hK : IsCompact K) (y : Y) (f : X → Y → ℝ)
    (hf : ∀ x ∈ K, ContinuousAt f.uncurry (x,y)) (hpos : ∀ x ∈ K, 0 < f x y) :
    ∀ᶠ z in 𝓝 y, ∀ x ∈ K, 0 < f x z := by
  apply hK.eventually_forall_of_forall_eventually (P := fun z x => 0 < f x z)
  intro x hx
  have he : Tendsto (fun t : Y × X => f t.2 t.1) (𝓝 (y,x)) (𝓝 (f x y)) :=
    (hf x hx).tendsto.comp (continuous_swap.tendsto (y,x))
  exact he (lt_mem_nhds (hpos x hx))

/-- Uniform smallness of the Sobolev chart jet places the label in the model
domain and makes the physical chart density positive on every closed core. -/
theorem HasSimonGaugeModelGeometry.exists_small_representedJet_regular
    (hg : HasSimonGaugeModelGeometry A hs k n U v) (D : AnnularChartCover A)
    (hk : k = l+1) (hU : IsOpen U) (h₀ : 0 ∈ U) (hv : v 0 = 0)
    (hm : finrank ℝ (Vec l) < 2*(m:ℝ)) (ξ : ι → 𝒥) :
    ∃ δ > (0:ℝ), ∀ (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
      (H : Point n → C(Γ,Vec d)) (p : Point n) (u : SimonFluxChartInputs D ι m),
      ‖u‖ < δ → RepresentsTranslationJet D hm ξ u
        (fun i x => simonTranslationCovariantTrialJet A a b H p (D.index i) x) →
      b p ∈ U ∧ ∀ i x, x ∈ closedBall (D.center i) (D.radius i) →
        0 < simonAreaFirstJetDensity A v hk (D.index i) x
          (simonPhysicalFieldJet A a b H p (D.index i) x) := by
  classical
  obtain ⟨_,_,_,_,hDir,hTr,_⟩ := hg
  let J (i : Fin D.count) (x : Vec l) (z : 𝒥) := simonCovariantAreaFirstJetDensity A v hk (D.index i) x z
  have hnear (i : Fin D.count) : ∀ᶠ z in 𝓝 (0 : 𝒥), ∀ x ∈ closedBall (D.center i) (D.radius i), 0 < J i x z := by
    apply eventually_positive_on_compact (isCompact_closedBall _ _) (0 : 𝒥) (J i)
    · intro x hx
      exact (contDiffAt_simonCovariantAreaFirstJetDensity (n := n) hs hU h₀ v hv hk (D.index i)
        (hDir _) (hTr _) (closedBall_subset_simonAngularSource D i hx)).continuousAt
    · intro x hx
      change 0 < simonAreaFirstJetDensity A v hk (D.index i) x
        (simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A (D.index i) x 0)
      rw [map_zero,simonAreaFirstJetDensity_zero hs v hv n hk _ (closedBall_subset_simonAngularSource D i hx)]
      exact zero_lt_one
  have hlabel : ∀ᶠ z in 𝓝 (0 : 𝒥), z.1 ∈ U := continuous_fst.continuousAt (hU.mem_nhds h₀)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff_ball.mp (hlabel.and (eventually_all.mpr hnear))
  obtain ⟨K,hK,hB⟩ := exists_norm_chartBesselJet_le hm (Nat.cast_nonneg m) ξ
  have hden : 0 < 1+K := by positivity
  refine ⟨r/(1+K),div_pos hr hden,?_⟩
  intro a b H p u hu hrep
  let z (i : Fin D.count) (x : Vec l) := simonTranslationCovariantTrialJet A a b H p (D.index i) x
  have hz (i : Fin D.count) (x : Vec l) (hx : x ∈ closedBall (D.center i) (D.radius i)) : z i x ∈ ball 0 r := by
    apply mem_ball_zero_iff.mpr
    rw [show z i x = _ from (hrep i x hx).2.symm]
    calc
      _ ≤ K * ‖u i‖ := hB (u i) x
      _ ≤ K * ‖u‖ := mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) hK
      _ ≤ ‖u‖ * (1+K) := by rw [mul_comm K]; gcongr; linarith
      _ < r := (lt_div_iff₀ hden).mp hu
  constructor
  · by_cases hi : Nonempty (Fin D.count)
    · let i := Classical.choice hi
      exact (hball _ (hz i (D.center i) (mem_closedBall_self (D.good i).1.le))).1
    · have he : b p = 0 := by
        apply Subtype.ext
        apply PiLp.ext
        intro t
        exact (hi ⟨(D.covers (A.param t.2.1 0)).choose⟩).elim
      rwa [he]
  · intro i x hx
    let S := simonTranslationChartShear (E := ↥(linkDegreeOneSubspace A k)) (n := n) A (D.index i) x
    let raw := simonPhysicalFieldJet A a b H p (D.index i) x
    have hpos : 0 < J i x (z i x) := (hball _ (hz i x hx)).2 i x hx
    have he := covariant_density_eq_raw_shear (A := A) (v := v) hk (D.index i) x (z i x)
    have hjet : S (z i x) = raw := S.apply_symm_apply raw
    exact hpos.trans_eq (he.trans (congrArg (simonAreaFirstJetDensity A v hk (D.index i) x) hjet))

end
end Schauder.Analyticity
