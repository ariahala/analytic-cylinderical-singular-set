import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxOnCover
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonAngularFluxMixedNorm
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonPhysicalAngularFluxInputs

/-! # Angular flux bounds for an arbitrary normalized triple -/

namespace Schauder.Analyticity

open Metric Module Set
open scoped BesselPotentialSpace ContDiff ENNReal NNReal

noncomputable section

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

private theorem simonBaseCoordinate_coordDir (j m : Fin (n+1)) :
    simonBaseCoordinate n j (coordDir n m) = if j = m then 1 else 0 := by
  induction j using Fin.cases <;> induction m using Fin.cases <;>
    simp [simonBaseCoordinate, coordDir, radialDir, tangentDir, PiLp.single_apply, eq_comm]

/-- The covariant area jet of a triple with smooth angular representatives.
Here `u` represents the divided height, and `w j` represents its radius-weighted
base derivative. The undivided height derivative contains the radial product term. -/
def simonAngularFluxTripleJet (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d) (u : SmoothNormalSection A)
    (w : Fin (n+1) → SmoothNormalSection A) (i : Fin A.count) (x : Vec l) :
    SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l :=
  let θ := A.param i x
  let η := (u.val θ).val
  let N := (sphericalNormalFiber Γ θ).starProjection
  (g.1, g.2.1, g.2.2, η,
    ∑ j, (simonBaseCoordinate n j).smulRight (((w j).val θ).val + (coordDir n j).1 • η),
    N.comp (fderiv ℝ (fun y => (u.val (A.param i y)).val) x))

set_option maxHeartbeats 600000 in
/-- The fixed coordinate operator recovers the full pointwise jet on smooth angular
representatives of the two height lifts. In particular all coordinates are real. -/
theorem AnnularChartCover.angularFluxInputCLM_eval_triple (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (g : SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d) (u : SmoothNormalSection A)
    (w : Fin (n+1) → SmoothNormalSection A) (i : Fin D.count) {x : Vec l}
    (hx : x ∈ closedBall (D.center i) (D.radius i)) (a : SimonFluxCoordinate b₀ n d l) :
    (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x
      (D.angularFluxInputCLM hsphere k n s e hm
        (g,smoothLinkSobolev A hsphere (s+2) u,fun j => smoothLinkSobolev A hsphere (s+1) (w j)) i a)) =
      (simonFluxJetCoordinates e (simonAngularFluxTripleJet g u w (D.index i) x) a : ℂ) := by
  classical
  have h := (D.exists_angularFluxInputCLM hsphere k n s e hm).choose_spec g u w i x hx
  rcases a with a | (a | (⟨j,a⟩ | ⟨j,a⟩))
  · exact h.1 a
  · exact h.2.1 a
  · refine (h.2.2.1 j a).trans ?_
    let θ := A.param (D.index i) x
    let f (m : Fin (n+1)) : Vec d := ((w m).val θ).val + (coordDir n m).1 • (u.val θ).val
    have hBase : (∑ m, (simonBaseCoordinate n m).smulRight (f m)) (coordDir n j) = f j := by
      simp only [sum_apply, ContinuousLinearMap.smulRight_apply, simonBaseCoordinate_coordDir,
        ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    change (f j a : ℂ) = (((∑ m, (simonBaseCoordinate n m).smulRight (f m)) (coordDir n j)) a : ℂ)
    rw [hBase]
  · exact h.2.2.2 j a

private theorem cylHolder_clm_le_ofReal {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (α : ℝ≥0) (R : ℝ) {u : Point n → X} {B : ℝ}
    (h : cylHolder α R u ≤ ENNReal.ofReal B) :
    cylHolder α R (fun p => T (u p)) ≤ ENNReal.ofReal (‖T‖ * B) := by
  refine (cylHolder_comp_clm_le T (B := ‖T‖₊) le_rfl α R u).trans ?_
  change (‖T‖₊ : ℝ≥0∞) * cylHolder α R u ≤ ENNReal.ofReal ((‖T‖₊ : ℝ) * B)
  rw [ENNReal.ofReal_mul (‖T‖₊).coe_nonneg, ENNReal.ofReal_coe_nnreal]
  exact mul_le_mul_right h _

private theorem exists_tripleChartScale {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (C : ℝ≥0) :
    ∃ L : ℝ, 0 < L ∧ ∀ {N : ℕ} (α : ℝ≥0) (R : ℝ) (B : ℝ≥0) (f : Point N → X),
      cylHolder α R f ≤ ((C * B : ℝ≥0) : ℝ≥0∞) →
      cylHolder α R (fun p => T (f p)) ≤ ENNReal.ofReal (L * (B : ℝ)) := by
  refine ⟨max 1 (‖T‖ * (C : ℝ)),zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro N α R B f hf
  have hRaw : cylHolder α R f ≤ ENNReal.ofReal ((C : ℝ) * (B : ℝ)) :=
    hf.trans_eq (ENNReal.ofReal_coe_nnreal (p := C * B)).symm
  refine (cylHolder_clm_le_ofReal T α R hRaw).trans ?_
  apply ENNReal.ofReal_le_ofReal
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) B.2

private theorem norm_le_of_tripleHolder {X : Type*} [NormedAddCommGroup X]
    {α : ℝ≥0} {R B : ℝ} {u : Point n → X} {p : Point n} (hp : p ∈ cylinder n R)
    (hB : 0 ≤ B) (h : cylHolder α R u ≤ ENNReal.ofReal B) : ‖u p‖ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).mp
  exact (le_iSup (fun q : cylinder n R => ENNReal.ofReal ‖u q.val‖) ⟨p,hp⟩).trans
    ((le_self_add : cylSup R u ≤ cylHolder α R u).trans h)

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- The mixed `X` norm controls the entire angular flux at order `s+1`, and its
nonlinear remainder quadratically, for every small triple. The hypotheses on `Q`
and `G` identify lifted height derivatives. The constants are uniform in the
base cylinder radius and stationarity is unnecessary. -/
theorem SimonAngularFluxEstimate.exists_mixedBounds_for_triples (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l + 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (hξ : ∀ z, ∑ a, simonFluxJetCoordinates e z a • ξ a = z)
    (F : SimonAngularFluxEstimate D v hk hm ξ) :
    ∃ K ≥ 0, ∃ δ > 0, ∀ (α : ℝ≥0) (R : ℝ) (B : ℝ≥0), (B : ℝ) < δ →
      ∀ (zH : Point n → LinkSobolev A s) (z₀ : Point n → Vec d) (z₁ : Point n → ↥(linkDegreeOneSubspace A k))
        (U : Point n → LinkTensorSobolev A 1 s)
        (M : Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
        (H : Point n → LinkTensorSobolev A 2 s) (Q : Point n → LinkSobolev A (s+2))
        (G : Point n → Fin (n+1) → LinkSobolev A (s+1)),
        cylMinimalXOn A k α 1 (cylinder n R) zH z₀ z₁ U M H ≤ (B : ℝ≥0∞) →
        ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH p) (cylinder n R) →
        (∀ p ∈ cylinder n R,
          lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q p) = p.1⁻¹ • zH p) →
        (∀ p ∈ cylinder n R, H p = linkTensorDerivativeCLM A hsphere 2 s (Q p) +
          metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) zH p)) →
        (∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G p j) =
          rCylGradient (fun y => y.1⁻¹ • zH y) p j) →
        (∀ p ∈ cylinder n R, ∀ j, M p j = linkTensorDerivativeCLM A hsphere 1 s (G p j)) →
        let low (p : Point n) := (z₁ p, fderiv ℝ z₀ p, p.1 • fderiv ℝ z₁ p)
        let u (p : Point n) := D.angularFluxInputCLM hsphere k n s e hm (low p,Q p,G p)
        cylHolder α R u ≤ ENNReal.ofReal (K * (B : ℝ)) ∧
        (∀ p ∈ cylinder n R, ‖u p‖ < F.radius) ∧
        cylHolder α R (fun p => F.full (u p)) ≤ ENNReal.ofReal (K * (B : ℝ)) ∧
        cylHolder α R (fun p => F.remainder (u p)) ≤ ENNReal.ofReal (K * (B : ℝ)^2) ∧
        ∀ p ∈ cylinder n R, ∀ χ : SmoothNormalSection A, ∀ w : Fin (n+1) → SmoothNormalSection A,
          Q p = smoothLinkSobolev A hsphere (s+2) χ →
          (∀ j, G p j = smoothLinkSobolev A hsphere (s+1) (w j)) →
          ∀ i a b x, x ∈ closedBall (D.center i) (D.radius i) →
          let j := simonAngularFluxTripleJet (low p) χ w (D.index i) x
          let J := fderiv ℝ (simonCovariantAreaFirstJetDensity (n := n) A v hk (D.index i) x)
          (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (F.full (u p) i (a,b))).re =
            simonAngularFluxComponent A (D.index i) x (J j) a b ∧
          (chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (F.remainder (u p) i (a,b))).re =
            simonAngularFluxComponent A (D.index i) x (J j - J 0 - fderiv ℝ J 0 j) a b := by
  let T := D.angularFluxInputCLM hsphere k n s e hm
  obtain ⟨L,hL,hT⟩ := exists_tripleChartScale (X := SimonFluxSobolevInput A k n s)
    (Y := Fin D.count → SimonFluxCoordinate b₀ n d l → H^{((s+1 : ℕ) : ℝ)}(Vec l))
    T (simonAngularFluxInputConstant A k n s)
  let K : ℝ := max L (max (F.bound * L) (F.bound * L^2))
  have hLK : L ≤ K := le_max_left _ _
  have hKF : F.bound * L ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKR : F.bound * L^2 ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K,hL.le.trans hLK,F.radius/L,div_pos F.radius_pos hL,?_⟩
  intro α R B hSmall zH z₀ z₁ U M H Q G hX hq hQ hH hG hM low u
  have hLB : 0 ≤ L * (B : ℝ) := mul_nonneg hL.le B.2
  have hRange : L * (B : ℝ) < F.radius := (mul_comm L _).trans_lt ((lt_div_iff₀ hL).mp hSmall)
  have hRecovery := cylHolder_angularFluxInput_le_of_cylMinimalXOn hsphere hs α R hX hq hQ hH hG hM
  have hu : cylHolder α R u ≤ ENNReal.ofReal (L * (B : ℝ)) :=
    hT α R B (fun p => (low p,Q p,G p)) hRecovery
  have hpSmall (p : Point n) (hp : p ∈ cylinder n R) : ‖u p‖ < F.radius :=
    (norm_le_of_tripleHolder hp hLB hu).trans_lt hRange
  obtain ⟨hFull,hRemainder⟩ := F.size α R (L * (B : ℝ)) hLB hRange u hu
  refine ⟨hu.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLK B.2)),
    hpSmall,hFull.trans ?_,hRemainder.trans ?_,?_⟩
  · apply ENNReal.ofReal_le_ofReal
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKF B.2
  · apply ENNReal.ofReal_le_ofReal
    rw [mul_pow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hKR (sq_nonneg (B : ℝ))
  · intro p hp χ w hχ hw i a b x hx j J
    have hCoords (t : SimonFluxCoordinate b₀ n d l) :
        chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i t) =
          (simonFluxJetCoordinates e j t : ℂ) := by
      change chartBesselPointEvalL hm _ x (T (low p,Q p,G p) i t) = _
      rw [hχ, show G p = fun j => smoothLinkSobolev A hsphere (s+1) (w j) from funext hw]
      exact D.angularFluxInputCLM_eval_triple hsphere e hm (low p) χ w i hx t
    have hReal (t : SimonFluxCoordinate b₀ n d l) :
        ((chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i t)).re : ℂ) =
          chartBesselPointEvalL hm (Nat.cast_nonneg (s+1)) x (u p i t) := by
      rw [hCoords,Complex.ofReal_re]
    have hJet : chartBesselRealJet hm (Nat.cast_nonneg (s+1)) ξ (u p i) x = j := by
      rw [chartBesselRealJet]
      simp only [hCoords,Complex.ofReal_re, hξ]
    simpa only [hJet] using F.pointwise (u p) (hpSmall p hp) i a b x hx hReal

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- The joint chart array of two normalized first jets and its difference are
controlled by the mixed norms of the two triples and of their difference. -/
theorem AnnularChartCover.exists_mixedBounds_angularFluxInputs (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let T := D.angularFluxInputCLM hsphere k n s e hm
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0),
      ∀ (zH : Bool → Point n → LinkSobolev A s) (z₀ : Bool → Point n → Vec d) (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U : Bool → Point n → LinkTensorSobolev A 1 s)
      (M : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Bool → Point n → LinkTensorSobolev A 2 s) (Q : Bool → Point n → LinkSobolev A (s+2))
      (G : Bool → Point n → Fin (n+1) → LinkSobolev A (s+1))
      (hX : ∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U b) (M b) (H b) ≤ (B : ℝ≥0∞))
      (hΔ : cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U true - U false) (M true - M false) (H true - H false) ≤ (Δ : ℝ≥0∞))
      (h₀ : ∀ b, DifferentiableOn ℝ (z₀ b) (cylinder n R))
      (h₁ : ∀ b, DifferentiableOn ℝ (z₁ b) (cylinder n R))
      (hq : ∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R))
      (hQ : ∀ b, ∀ p ∈ cylinder n R,
        lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q b p) = p.1⁻¹ • zH b p)
      (hH : ∀ b, ∀ p ∈ cylinder n R, H b p = linkTensorDerivativeCLM A hsphere 2 s (Q b p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) (zH b) p))
      (hG : ∀ b, ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G b p j) =
        rCylGradient (fun y => y.1⁻¹ • zH b y) p j)
      (hM : ∀ b, ∀ p ∈ cylinder n R, ∀ j, M b p j = linkTensorDerivativeCLM A hsphere 1 s (G b p j)),
      let u (b : Bool) (p : Point n) := T ((z₁ b p, fderiv ℝ (z₀ b) p, p.1 • fderiv ℝ (z₁ b) p), Q b p, G b p)
      (∀ b, cylHolder α R (u b) ≤ ENNReal.ofReal (L * (B : ℝ))) ∧
      cylHolder α R (fun p => u true p - u false p) ≤ ENNReal.ofReal (L * (Δ : ℝ)) := by
  intro T
  obtain ⟨L,hL,hT⟩ := exists_tripleChartScale (X := SimonFluxSobolevInput A k n s)
    (Y := Fin D.count → SimonFluxCoordinate b₀ n d l → H^{((s+1 : ℕ) : ℝ)}(Vec l))
    T (simonAngularFluxInputConstant A k n s)
  refine ⟨L,hL,?_⟩
  intro α R B Δ zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM u
  let r (b : Bool) (p : Point n) : SimonFluxSobolevInput A k n s :=
    ((z₁ b p, fderiv ℝ (z₀ b) p, p.1 • fderiv ℝ (z₁ b) p), Q b p, G b p)
  let q (b : Bool) (p : Point n) := p.1⁻¹ • zH b p
  have hU (b : Bool) : cylHolder α R (u b) ≤ ENNReal.ofReal (L * (B : ℝ)) :=
    hT α R B (r b) (cylHolder_angularFluxInput_le_of_cylMinimalXOn hsphere hs α R (hX b)
      (hq b) (hQ b) (hH b) (hG b) (hM b))
  have hOpen : IsOpen (cylinder n R) := isOpen_Ioo.prod isOpen_ball
  have hqEq : (fun p => p.1⁻¹ • (zH true - zH false) p) = q true - q false := by
    funext p
    simp only [q, Pi.sub_apply, smul_sub]
  have hzH (b : Bool) : ContDiffOn ℝ 2 (zH b) (cylinder n R) :=
    (contDiff_fst.contDiffOn.smul (hq b)).congr fun p hp => (smul_inv_smul₀ hp.1.1.ne' (zH b p)).symm
  have hQ' (p : Point n) (hp : p ∈ cylinder n R) :
      lowerLinkSobolevCLM A (show s ≤ s+2 by omega) ((Q true - Q false) p) =
        p.1⁻¹ • (zH true - zH false) p := by
    simp only [Pi.sub_apply, map_sub, hQ true p hp, hQ false p hp, smul_sub]
  have hH' (p : Point n) (hp : p ∈ cylinder n R) :
      (H true - H false) p = linkTensorDerivativeCLM A hsphere 2 s ((Q true - Q false) p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) (zH true - zH false) p) := by
    have hd (b : Bool) := ((hzH b).differentiableOn (by norm_num)).differentiableAt (hOpen.mem_nhds hp)
    simp only [Pi.sub_apply, hH true p hp, hH false p hp, dirDeriv, fderiv_sub (hd true) (hd false),
      sub_apply, map_sub]
    abel
  have hG' (p : Point n) (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
      lowerLinkSobolevCLM A (show s ≤ s+1 by omega) ((G true - G false) p j) =
      rCylGradient (fun y => y.1⁻¹ • (zH true - zH false) y) p j := by
    have hd (b : Bool) := ((hq b).differentiableOn (by norm_num)).differentiableAt (hOpen.mem_nhds hp)
    rw [hqEq]
    simp only [Pi.sub_apply, map_sub, hG true p hp j, hG false p hp j]
    change p.1 • fderiv ℝ (q true) p (coordDir n j) - p.1 • fderiv ℝ (q false) p (coordDir n j) =
      p.1 • fderiv ℝ (q true - q false) p (coordDir n j)
    rw [fderiv_sub (hd true) (hd false), sub_apply, smul_sub]
  have hM' (p : Point n) (hp : p ∈ cylinder n R) (j : Fin (n+1)) :
      (M true - M false) p j = linkTensorDerivativeCLM A hsphere 1 s ((G true - G false) p j) := by
    change M true p j - M false p j = linkTensorDerivativeCLM A hsphere 1 s (G true p j - G false p j)
    rw [hM true p hp j, hM false p hp j, map_sub]
  have hRecovered := cylHolder_angularFluxInput_le_of_cylMinimalXOn hsphere hs α R hΔ
    (by rw [hqEq]; exact (hq true).sub (hq false)) hQ' hH' hG' hM'
  have hDiffRaw : cylHolder α R (fun p => r true p - r false p) ≤
      ((simonAngularFluxInputConstant A k n s * Δ : ℝ≥0) : ℝ≥0∞) := by
    refine (cylHolder_congr α R ?_).trans_le hRecovered
    intro p hp
    have hz₀ (b : Bool) := (h₀ b).differentiableAt (hOpen.mem_nhds hp)
    have hz₁ (b : Bool) := (h₁ b).differentiableAt (hOpen.mem_nhds hp)
    simp only [r, Prod.mk_sub_mk, Pi.sub_apply, fderiv_sub (hz₀ true) (hz₀ false),
      fderiv_sub (hz₁ true) (hz₁ false), smul_sub]
  have hDiff : cylHolder α R (fun p => u true p - u false p) ≤ ENNReal.ofReal (L * (Δ : ℝ)) := by
    refine (cylHolder_congr α R ?_).trans_le (hT α R Δ _ hDiffRaw)
    intro p _
    exact (T.map_sub (r true p) (r false p)).symm
  exact ⟨hU,hDiff⟩

set_option maxHeartbeats 4500000 in
set_option synthInstance.maxSize 512 in
set_option synthInstance.maxHeartbeats 180000 in
set_option maxRecDepth 1100 in
set_option maxSynthPendingDepth 5 in
/-- The mixed norm of the difference of two triples controls the difference
of their angular fluxes. The full covector is locally Lipschitz. Its nonlinear
remainder gains the common small size of the triples. -/
theorem SimonAngularFluxEstimate.mixedDifference_for_triples (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : 2 ≤ s)
    (v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ) (hk : k = l + 1) {b₀ : ℕ}
    (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hm : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ))
    (ξ : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet ↥(linkDegreeOneSubspace A k) n d l)
    (F : SimonAngularFluxEstimate D v hk hm ξ) :
    let T := D.angularFluxInputCLM hsphere k n s e hm
    ∃ L : ℝ, 0 < L ∧ ∀ (α : ℝ≥0) (R : ℝ) (B Δ : ℝ≥0),
      ∀ (zH : Bool → Point n → LinkSobolev A s) (z₀ : Bool → Point n → Vec d) (z₁ : Bool → Point n → ↥(linkDegreeOneSubspace A k))
      (U : Bool → Point n → LinkTensorSobolev A 1 s)
      (M : Bool → Point n → PiLp 2 (fun _ : Fin (n+1) => LinkTensorSobolev A 1 s))
      (H : Bool → Point n → LinkTensorSobolev A 2 s) (Q : Bool → Point n → LinkSobolev A (s+2))
      (G : Bool → Point n → Fin (n+1) → LinkSobolev A (s+1))
      (hX : ∀ b, cylMinimalXOn A k α 1 (cylinder n R) (zH b) (z₀ b) (z₁ b) (U b) (M b) (H b) ≤ (B : ℝ≥0∞))
      (hΔ : cylMinimalXOn A k α 1 (cylinder n R) (zH true - zH false) (z₀ true - z₀ false)
        (z₁ true - z₁ false) (U true - U false) (M true - M false) (H true - H false) ≤ (Δ : ℝ≥0∞))
      (h₀ : ∀ b, DifferentiableOn ℝ (z₀ b) (cylinder n R))
      (h₁ : ∀ b, DifferentiableOn ℝ (z₁ b) (cylinder n R))
      (hq : ∀ b, ContDiffOn ℝ 2 (fun p => p.1⁻¹ • zH b p) (cylinder n R))
      (hQ : ∀ b, ∀ p ∈ cylinder n R,
        lowerLinkSobolevCLM A (show s ≤ s+2 by omega) (Q b p) = p.1⁻¹ • zH b p)
      (hH : ∀ b, ∀ p ∈ cylinder n R, H b p = linkTensorDerivativeCLM A hsphere 2 s (Q b p) +
        metricLinkTensorCLM A hsphere s (dirDeriv (radialDir n) (zH b) p))
      (hG : ∀ b, ∀ p ∈ cylinder n R, ∀ j, lowerLinkSobolevCLM A (show s ≤ s+1 by omega) (G b p j) =
        rCylGradient (fun y => y.1⁻¹ • zH b y) p j)
      (hM : ∀ b, ∀ p ∈ cylinder n R, ∀ j, M b p j = linkTensorDerivativeCLM A hsphere 1 s (G b p j)),
      let u (b : Bool) (p : Point n) := T ((z₁ b p, fderiv ℝ (z₀ b) p, p.1 • fderiv ℝ (z₁ b) p), Q b p, G b p)
      L * (B : ℝ) < F.radius →
      cylHolder α R (fun p => F.full (u true p) - F.full (u false p)) ≤
        ENNReal.ofReal ((F.bound * L) * (Δ : ℝ)) ∧
      cylHolder α R (fun p => F.remainder (u true p) - F.remainder (u false p)) ≤
        ENNReal.ofReal ((F.bound * L^2) * (B : ℝ) * (Δ : ℝ)) := by
  intro T
  obtain ⟨L,hL,hInput⟩ := D.exists_mixedBounds_angularFluxInputs (n := n) hsphere hs e hm
  refine ⟨L,hL,?_⟩
  intro α R B Δ zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM u hSmall
  obtain ⟨hU,hDiff⟩ := hInput α R B Δ zH z₀ z₁ U M H Q G hX hΔ h₀ h₁ hq hQ hH hG hM
  obtain ⟨hFull,hRemainder⟩ := F.difference α R (L * (B : ℝ)) (L * (Δ : ℝ))
    (mul_nonneg hL.le B.2) hSmall (mul_nonneg hL.le Δ.2) (u true) (u false) (hU true) (hU false) hDiff
  refine ⟨hFull.trans_eq ?_,hRemainder.trans_eq ?_⟩ <;> congr 1 <;> ring

end

end Schauder.Analyticity
