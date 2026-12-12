import Schauder.Geometry.Link.Spectral.LinkSpectrum
import Schauder.Geometry.Link.Jacobi.LinkJacobiLinear

namespace Schauder

open MeasureTheory
open scoped ContDiff ENNReal

variable {l d : ℕ} {Γ : Set (Vec d)}

/-- The zero order-zero jet is represented by a smooth solution of the link
eigen-equation at every real eigenvalue parameter. -/
theorem zero_mem_linkEigenJets (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (μ : ℝ) :
    (0 : LinkJetL2 A 0) ∈ linkEigenJets A μ := by
  let u : SmoothNormalSection A := by
    refine ⟨fun _ => 0, ?_⟩
    intro i m
    change ContDiffOn ℝ m (fun _ : Vec l => (0 : Vec d)) (A.param i).source
    exact contDiffOn_const
  have hval (θ : Γ) :
      (u.val θ).val = (0 : ℝ) • (u.val θ).val + (0 : ℝ) • (u.val θ).val := by
    change (0 : Vec d) = (0 : ℝ) • (0 : Vec d) + (0 : ℝ) • (0 : Vec d)
    simp only [zero_smul, add_zero]
  have hJ (i : Fin A.count) (p : (A.param i).source) :
      linkJacobiAt A u i p = 0 := by
    simpa only [zero_smul, add_zero] using
      A.linkJacobiAt_linear_combination hsphere u u u 0 0 hval i p
  have hframe (x : Vec l → Γ) (a : Fin 0 → Fin d) (p : Vec l) :
      linkFrameJet x u.val 0 a p = (u.val (x p)).val := by
    simp [linkFrameJet, linkChartJet]
  have hweighted (t : LinkJetIndex A 0) (p : Vec l) :
      weightedJetComponent A u t p = 0 := by
    rcases t with ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    unfold weightedJetComponent
    by_cases hp : p ∈ A.integrationCell i
    · simp only [Set.indicator_of_mem hp]
      let weight : ℝ := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
      change weight • linkFrameJet (A.param i) u.val 0 a p = 0
      rw [hframe]
      exact smul_zero weight
    · simp only [Set.indicator_of_notMem hp]
  refine ⟨u, ?_, ?_⟩
  · intro i p
    change -(linkJacobiAt A u i p) = μ • (0 : Vec d)
    rw [hJ i p, neg_zero, smul_zero]
  · intro t
    rw [PiLp.zero_apply]
    have hzero :
        ⇑(0 : Lp (Vec d) 2 (volume : Measure (Vec l))) =ᵐ[volume] 0 := by
      apply Lp.coeFn_zero
    filter_upwards [hzero] with p hp
    exact hp.trans (hweighted t p).symm

/-- The order-zero jets of smooth solutions at a fixed eigenvalue parameter
are closed under real linear combinations. -/
theorem linear_combination_mem_linkEigenJets (A : LinkAtlas l Γ)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (μ : ℝ)
    (v z : LinkJetL2 A 0) (hv : v ∈ linkEigenJets A μ) (hz : z ∈ linkEigenJets A μ)
    (s t : ℝ) : s • v + t • z ∈ linkEigenJets A μ := by
  rcases hv with ⟨u, hu, hv⟩
  rcases hz with ⟨w, hw, hz⟩
  let b : SmoothNormalSection A := by
    refine ⟨fun θ => s • u.val θ + t • w.val θ, ?_⟩
    intro i m
    exact ((u.property i m).const_smul s).add ((w.property i m).const_smul t)
  have hval (θ : Γ) :
      (b.val θ).val = s • (u.val θ).val + t • (w.val θ).val := rfl
  have hframe (x : Vec l → Γ) (c : SmoothNormalSection A)
      (a : Fin 0 → Fin d) (p : Vec l) :
      linkFrameJet x c.val 0 a p = (c.val (x p)).val := by
    simp [linkFrameJet, linkChartJet]
  have hweighted (q : LinkJetIndex A 0) (p : Vec l) :
      weightedJetComponent A b q p =
        s • weightedJetComponent A u q p + t • weightedJetComponent A w q p := by
    rcases q with ⟨j, i, a⟩
    have hj : j = 0 := Fin.eq_zero j
    subst j
    unfold weightedJetComponent
    by_cases hp : p ∈ A.integrationCell i
    · simp only [Set.indicator_of_mem hp]
      let weight : ℝ := Real.sqrt (Real.sqrt (linkChartMetric (A.param i) p).det)
      change weight • linkFrameJet (A.param i) b.val 0 a p =
        s • (weight • linkFrameJet (A.param i) u.val 0 a p) +
          t • (weight • linkFrameJet (A.param i) w.val 0 a p)
      rw [hframe (A.param i) b a p, hframe (A.param i) u a p,
        hframe (A.param i) w a p, hval, smul_add, smul_comm weight s,
        smul_comm weight t]
    · simp only [Set.indicator_of_notMem hp, smul_zero, add_zero]
  refine ⟨b, ?_, ?_⟩
  · intro i p
    change -(linkJacobiAt A b i p) = μ • (b.val ((A.param i) p.val)).val
    rw [A.linkJacobiAt_linear_combination hsphere u w b s t hval i p]
    simp only [neg_add, ← smul_neg, hu i p, hw i p, hval, smul_add]
    rw [smul_comm s μ, smul_comm t μ]
  · intro q
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply]
    filter_upwards [Lp.coeFn_add (s • v q) (t • z q), Lp.coeFn_smul s (v q),
      Lp.coeFn_smul t (z q), hv q, hz q] with p hadd hs ht hpv hpz
    simp only [Pi.add_apply] at hadd
    simp only [Pi.smul_apply] at hs ht
    calc
      ((s • v q) + (t • z q)) p = (s • v q) p + (t • z q) p := hadd
      _ = s • weightedJetComponent A u q p + t • weightedJetComponent A w q p := by
        rw [hs, ht, hpv, hpz]
      _ = weightedJetComponent A b q p := (hweighted q p).symm

end Schauder
