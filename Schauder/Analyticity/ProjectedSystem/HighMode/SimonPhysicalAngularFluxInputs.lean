import Schauder.Analyticity.GeometricParametrization.InitialMixedControl.SimonPhysicalMixedAngularHeight
import Schauder.Analyticity.ProjectedSystem.HighMode.SimonHeightCovectorSlots
import Schauder.Analyticity.ProjectedSystem.JointAnalyticSource.SimonWeightedSourceRemainder

/-! # Chart Sobolev inputs to the physical covariant area covector -/

namespace Schauder.Analyticity

open Filter Metric Module Set
open private norm_coordDir from Schauder.Analyticity.GeometricParametrization.InitialMixedControl.AnnularSobolevCoordinateArray
open scoped BesselPotentialSpace ContDiff ENNReal NNReal SchwartzMap Topology

noncomputable section

set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1800000

variable {l d k n s : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- Scalar values and angularly constant parameters are localized on the same closed cores. -/
theorem AnnularChartCover.exists_valueAndConstantChartArrayCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (hs : finrank ℝ (Vec l) < 2 * (s : ℝ)) :
    ∃ (V : LinkSobolev A s →L[ℝ] (Fin D.count → Fin d → H^{(s : ℝ)}(Vec l)))
      (K : ℝ →L[ℝ] (Fin D.count → H^{(s : ℝ)}(Vec l))),
      ∀ (i : Fin D.count) (x : Vec l), x ∈ closedBall (D.center i) (D.radius i) →
      (∀ (u : SmoothNormalSection A) (a : Fin d), chartBesselPointEvalL hs (Nat.cast_nonneg s) x
        (V (smoothLinkSobolev A hsphere s u) i a) = (((u.val (A.param (D.index i) x)).val a : ℝ) : ℂ)) ∧
      ∀ t : ℝ, chartBesselPointEvalL hs (Nat.cast_nonneg s) x (K t i) = (t : ℂ) := by
  obtain ⟨_, χ, _, _, hχ⟩ := D.exists_holderApproximationCover
  let ψ (i : Fin D.count) : 𝓢(Vec l, ℂ) :=
    ((hχ i).2.2.2.2.1.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hχ i).1)
  have hψ (i : Fin D.count) : tsupport (ψ i) ⊆ closedBall (D.center i) (2 * D.radius i) := by
    have heq : Function.support (fun x => (χ i x : ℂ)) = Function.support (χ i) := by
      ext x
      exact not_congr Complex.ofReal_eq_zero
    change closure (Function.support (fun x => (χ i x : ℂ))) ⊆ _
    rw [heq]
    exact ((hχ i).2.2.2.2.2).trans ball_subset_closedBall
  choose V hV using fun i (a : Fin d) => exists_dividedChartHeightCoordinateCLM hsphere (D.index i)
    hs (isCompact_closedBall _ _) (D.good i).2 (ψ i) (hψ i) (EuclideanSpace.proj a)
  refine ⟨ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (V i)),
    ContinuousLinearMap.pi (fun i => chartConstantCoordinateCLM (s := s) (ψ i)),fun i x hx => ?_⟩
  have hxψ : ψ i x = 1 := by
    change (χ i x : ℂ) = 1
    rw [((hχ i).2.2.2.1 x hx).self_of_nhds,Complex.ofReal_one]
  refine ⟨fun u a => ?_,fun t => ?_⟩
  · simpa only [ContinuousLinearMap.pi_apply, inv_one, one_smul, PiLp.proj_apply, euclideanOfReal, WithLp.ofLp_toLp] using hV i a u 1 x hxψ
  · simp only [ContinuousLinearMap.pi_apply, chartBesselPointEvalL_chartConstantCoordinateCLM,
      hxψ, Complex.real_smul, mul_one]

/-- The angularly constant part of a first jet. -/
abbrev SimonFluxLowJet (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (n d : ℕ) :=
  E × (Point n →L[ℝ] Vec d) × (Point n →L[ℝ] E)

/-- Coordinates for the low jet, value, undivided base derivative and normal angular derivative. -/
abbrev SimonFluxCoordinate (b n d l : ℕ) :=
  Fin b ⊕ (Fin d ⊕ ((Fin (n+1) × Fin d) ⊕ (Fin l × Fin d)))

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {b₀ : ℕ}

/-- The coordinate array of a pointwise covariant first jet. -/
def simonFluxJetCoordinates (e : Basis (Fin b₀) ℝ (SimonFluxLowJet E n d)) :
    SimonAreaFirstJet E n d l →ₗ[ℝ] (SimonFluxCoordinate b₀ n d l → ℝ) where
  toFun z := Sum.elim (fun i => e.coord i (z.1,z.2.1,z.2.2.1))
    (Sum.elim (fun a => z.2.2.2.1 a)
      (Sum.elim (fun ja => z.2.2.2.2.1 (coordDir n ja.1) ja.2)
        (fun ta => z.2.2.2.2.2 (EuclideanSpace.single ta.1 1) ta.2)))
  map_add' z w := by
    funext i
    rcases i with i | (i | (i | i))
    · exact map_add (e.coord i) (z.1,z.2.1,z.2.2.1) (w.1,w.2.1,w.2.2.1)
    all_goals rfl
  map_smul' c z := by
    funext i
    rcases i with i | (i | (i | i))
    · exact (e.coord i).map_smul c (z.1,z.2.1,z.2.2.1)
    all_goals rfl

/-- Linear synthesis vectors for the physical chart coordinates, including all low slots. -/
theorem exists_simonFluxCoordinate_vectors (e : Basis (Fin b₀) ℝ (SimonFluxLowJet E n d)) :
    ∃ v : SimonFluxCoordinate b₀ n d l → SimonAreaFirstJet E n d l, ∀ z,
      ∑ i, simonFluxJetCoordinates e z i • v i = z := by
  classical
  let T := simonFluxJetCoordinates (l := l) e
  have hT : Function.Injective T := by
    intro z w he
    have hlow : (z.1,z.2.1,z.2.2.1) = (w.1,w.2.1,w.2.2.1) := by
      apply e.repr.injective
      ext i
      exact congrFun he (Sum.inl i)
    have hq : z.2.2.2.1 = w.2.2.2.1 := by
      ext a
      exact congrFun he (Sum.inr (Sum.inl a))
    have hbase (j : Fin (n+1)) :
        z.2.2.2.2.1 (coordDir n j) = w.2.2.2.2.1 (coordDir n j) := by
      ext a
      exact congrFun he (Sum.inr (Sum.inr (Sum.inl (j,a))))
    have hang (j : Fin l) : z.2.2.2.2.2 (EuclideanSpace.single j 1) =
        w.2.2.2.2.2 (EuclideanSpace.single j 1) := by
      ext a
      exact congrFun he (Sum.inr (Sum.inr (Sum.inr (j,a))))
    refine Prod.ext (congrArg (fun t : SimonFluxLowJet E n d => t.1) hlow) (Prod.ext (congrArg (fun t : SimonFluxLowJet E n d => t.2.1) hlow)
      (Prod.ext (congrArg (fun t : SimonFluxLowJet E n d => t.2.2) hlow) (Prod.ext hq (Prod.ext ?_ ?_))))
    · apply ContinuousLinearMap.ext
      intro t
      conv_lhs => rw [← sum_simonBaseCoordinate_smul_coordDir t]
      conv_rhs => rw [← sum_simonBaseCoordinate_smul_coordDir t]
      simp only [map_sum, map_smul, hbase]
    · apply ContinuousLinearMap.ext
      intro t
      let b := EuclideanSpace.basisFun (Fin l) ℝ
      conv_lhs => rw [← b.sum_repr t]
      conv_rhs => rw [← b.sum_repr t]
      simp only [map_sum, map_smul, b, EuclideanSpace.basisFun_apply, hang]
  obtain ⟨U,hU⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hT)
  let f := Pi.basisFun ℝ (SimonFluxCoordinate b₀ n d l)
  refine ⟨fun i => U (f i), fun z => ?_⟩
  calc
    _ = U (∑ i, f.repr (T z) i • f i) := by simp only [map_sum,map_smul]; rfl
    _ = z := by rw [f.sum_repr]; exact DFunLike.congr_fun hU z

end Coordinates

/-- The three geometric inputs before angular localization. The last block is `r D_j q`. -/
abbrev SimonFluxSobolevInput (A : LinkAtlas l Γ) (k n s : ℕ) :=
  SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d × LinkSobolev A (s+2) ×
    (Fin (n+1) → LinkSobolev A (s+1))

set_option synthInstance.maxSize 256 in
set_option maxHeartbeats 900000 in
/-- A single bounded linear operator localizes all independent covariant jet coordinates.
It acts on arbitrary low fields and angular sections. Its base-gradient coordinates
include the radial correction from differentiating the undivided height. -/
theorem AnnularChartCover.exists_angularFluxInputCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k n s : ℕ)
    {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hs : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let m := s+1
    ∃ T : SimonFluxSobolevInput A k n s →L[ℝ]
        (Fin D.count → SimonFluxCoordinate b₀ n d l → H^{(m : ℝ)}(Vec l)),
    ∀ g (u : SmoothNormalSection A) (w : Fin (n+1) → SmoothNormalSection A) (i : Fin D.count)
      (x : Vec l), x ∈ closedBall (D.center i) (D.radius i) →
      let z := T (g,smoothLinkSobolev A hsphere (s+2) u,fun j => smoothLinkSobolev A hsphere m (w j))
      let θ := A.param (D.index i) x
      let N := (sphericalNormalFiber Γ θ).starProjection
      let ev := chartBesselPointEvalL hs (Nat.cast_nonneg m) x
      (∀ a : Fin b₀, ev (z i (.inl a)) = (e.coord a g : ℂ)) ∧
      (∀ a : Fin d, ev (z i (.inr (.inl a))) = (((u.val θ).val a : ℝ) : ℂ)) ∧
      (∀ (j : Fin (n+1)) (a : Fin d), ev (z i (.inr (.inr (.inl (j,a))))) =
        ((((w j).val θ).val + (coordDir n j).1 • (u.val θ).val) a : ℂ)) ∧
      ∀ (j : Fin l) (a : Fin d), ev (z i (.inr (.inr (.inr (j,a))))) =
        ((N (fderiv ℝ (fun y => (u.val (A.param (D.index i) y)).val) x (EuclideanSpace.single j 1))) a : ℂ) := by
  intro m
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hsphere k
  obtain ⟨V,K,hV⟩ := D.exists_valueAndConstantChartArrayCLM hsphere hs
  obtain ⟨N,hN⟩ := D.exists_normalMixedAngularChartArrayCLM hsphere hs
  let X := SimonFluxSobolevInput A k n s
  let G : X →L[ℝ] _ := ContinuousLinearMap.fst ℝ _ _
  let high : X →L[ℝ] _ := ContinuousLinearMap.snd ℝ _ _
  let Q : X →L[ℝ] LinkSobolev A (s+2) := (ContinuousLinearMap.fst ℝ _ _).comp high
  let W (j : Fin (n+1)) : X →L[ℝ] LinkSobolev A m :=
    (ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.snd ℝ _ _).comp high)
  let L := lowerLinkSobolevCLM A (show m ≤ s+2 by omega)
  let hval (i : Fin D.count) (a : Fin d) :=
    (ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.proj i).comp V)
  let hnorm (i : Fin D.count) (j : Fin l) (a : Fin d) :=
    (ContinuousLinearMap.proj a).comp ((ContinuousLinearMap.proj j).comp ((ContinuousLinearMap.proj i).comp N))
  let T (i : Fin D.count) : SimonFluxCoordinate b₀ n d l → X →L[ℝ] H^{(m : ℝ)}(Vec l) :=
    Sum.elim (fun a => ((ContinuousLinearMap.proj i).comp K).comp ((e.coord a).toContinuousLinearMap.comp G))
      (Sum.elim (fun a => (hval i a).comp (L.comp Q))
        (Sum.elim (fun ja => (hval i ja.2).comp (W ja.1) + (coordDir n ja.1).1 • (hval i ja.2).comp (L.comp Q))
          (fun ja => (hnorm i ja.1 ja.2).comp Q)))
  refine ⟨ContinuousLinearMap.pi (fun i => ContinuousLinearMap.pi (T i)),?_⟩
  intro g u w i x hx z θ Nθ ev
  have hL := lowerLinkSobolevCLM_smoothLinkSobolev A hsphere (show m ≤ s+2 by omega) u
  refine ⟨fun a => (hV i x hx).2 _,fun a => ?_,fun j a => ?_,fun j a => hN u i j a x hx⟩
  · change ev (V (L (smoothLinkSobolev A hsphere (s+2) u)) i a) = _
    rw [show L (smoothLinkSobolev A hsphere (s+2) u) = _ from hL]
    exact (hV i x hx).1 u a
  · change ev (V (smoothLinkSobolev A hsphere m (w j)) i a +
      (coordDir n j).1 • V (L (smoothLinkSobolev A hsphere (s+2) u)) i a) = _
    rw [show L (smoothLinkSobolev A hsphere (s+2) u) = _ from hL,map_add,
      show ev ((coordDir n j).1 • V (smoothLinkSobolev A hsphere m u) i a) =
        (coordDir n j).1 • ev (V (smoothLinkSobolev A hsphere m u) i a) from (ev.restrictScalars ℝ).map_smul _ _]
    change chartBesselPointEvalL hs _ x _ + _ • chartBesselPointEvalL hs _ x _ = _
    rw [(hV i x hx).1,(hV i x hx).1]
    simp only [θ,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,Complex.real_smul,Complex.ofReal_add,Complex.ofReal_mul]

/-- Fix the localization operator using only the cover, Sobolev order and low-coordinate basis. -/
def AnnularChartCover.angularFluxInputCLM (D : AnnularChartCover A)
    (hsphere : ∀ θ : Γ, ‖θ.val‖ = 1) (k n s : ℕ)
    {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hs : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    SimonFluxSobolevInput A k n s →L[ℝ]
      (Fin D.count → SimonFluxCoordinate b₀ n d l → H^{((s+1 : ℕ) : ℝ)}(Vec l)) :=
  (D.exists_angularFluxInputCLM hsphere k n s e hs).choose

variable [CompactSpace Γ] {chart : NormalizedLinkChart A k} {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1}
  {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d} {b : Vec n → chart.domain}
  {v : ↥(linkDegreeOneSubspace A k) → NormalSection Γ} {bounds : ℕ → ℝ → ℝ}
  {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}

namespace SimonPhysicalSlice

variable (P : SimonPhysicalSlice chart hsphere M Φ b v bounds σ τ ε R C Cs q)

/-- The zero-order physical tensor represents the full divided height on the positive cylinder. -/
theorem exists_dividedHeightSection (hτ : 0 < τ) (s : ℕ)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    {p : Point n} (hp : p ∈ cylinder n (τ/16)) :
    ∃ u : SmoothNormalSection A,
      physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight p Fin.elim0 =
        smoothLinkSobolev A hsphere (s+2) u ∧
      ∀ θ, (u.val θ).val = P.dividedHeight p θ := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp (cylinder_subset_simonAnnularBaseBalls hτ hp)
  have hreg (x) (hx : x ∈ physicalAnnularBaseBall c.val) (θ : Γ) :
      ContDiffAt ℝ ∞ (fun z => P.dividedHeight z θ) x :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).contDiff.contDiffAt.comp x
      ((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hx))
  obtain ⟨u,hu,hv⟩ := ((P.angular_estimate c s).canonical (χ c.spine) (hχ c.spine) hreg
    0 (by decide)).1 p hc Fin.elim0
  exact ⟨u,hv,fun θ => by simpa only [weightedAngularHeightJet_zero,ContinuousMap.zero_apply,sub_zero,SimonPhysicalSlice.dividedHeight] using hu θ⟩

/-- At positive radius the actual base height gradient has the radial divided-height correction. -/
theorem fderiv_height_apply_eq_weighted (hτ : 0 < τ) {p : Point n} (hp : p ∈ cylinder n (τ/16))
    (θ : Γ) (w : Point n) :
    fderiv ℝ (fun y => P.height y θ) p w =
      p.1 • dirDeriv w (fun y => P.dividedHeight y θ) p + w.1 • P.dividedHeight p θ := by
  obtain ⟨c,hc⟩ := mem_iUnion.mp (cylinder_subset_simonAnnularBaseBalls hτ hp)
  let Q (x : Point n) := P.dividedHeight x θ
  have hdQ : DifferentiableAt ℝ Q p :=
    (ContinuousMap.evalCLM ℝ θ : C(Γ,Vec d) →L[ℝ] Vec d).differentiableAt.comp p
      (((P.dividedHeight_smooth_on_ball c).contDiffAt (isOpen_ball.mem_nhds hc)).differentiableAt (by simp))
  let F := ContinuousLinearMap.fst ℝ ℝ (Vec n)
  have he : (fun x => P.height x θ) =ᶠ[𝓝 p] ((fun x : Point n => x.1) • Q) := by
    filter_upwards [isOpen_ball.mem_nhds hc] with x hx
    exact (smul_inv_smul₀ (radial_pos_of_mem_physicalAnnularBaseBall c.property.1.1 hx).ne' _).symm
  exact congrArg (fun T : Point n →L[ℝ] Vec d => T w)
    (((F.hasFDerivAt.smul hdQ.hasFDerivAt).congr_of_eventuallyEq he).fderiv)

/-- The low gauge jet and the unprojected angular height jets used by the physical flux. -/
def fluxSobolevInput (s : ℕ) (p : Point n) : SimonFluxSobolevInput A k n s :=
  (((P.gauge p).2, fderiv ℝ (fun y => (P.gauge y).1) p,p.1 • fderiv ℝ (fun y => (P.gauge y).2) p),
    physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight p Fin.elim0,
    fun j => physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight p (fun _ => coordDir n j))

private theorem cylHolder_curryOne {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Point n → E) (c : Point n → ℝ) (α : ℝ≥0) (R : ℝ) :
    cylHolder α R (fun p => c p • fderiv ℝ f p) ≤
      cylHolder α R (fun p => c p • iteratedFDeriv ℝ 1 f p) := by
  let T := (continuousMultilinearCurryFin1 ℝ (Point n) E).toLinearIsometry.toContinuousLinearMap
  have hc (p : Point n) : T (iteratedFDeriv ℝ 1 f p) = fderiv ℝ f p := by
    apply ContinuousLinearMap.ext
    intro w
    change continuousMultilinearCurryFin1 ℝ (Point n) E (iteratedFDeriv ℝ 1 f p) w = _
    rw [continuousMultilinearCurryFin1_apply,iteratedFDeriv_one_apply,Fin.snoc_zero]
  have he : (fun p => c p • fderiv ℝ f p) = T ∘ (fun p => c p • iteratedFDeriv ℝ 1 f p) :=
    funext fun p => by rw [Function.comp_apply,map_smul,hc]
  rw [he]
  exact cylHolder_comp_contraction_le T (continuousMultilinearCurryFin1 ℝ (Point n) E).toLinearIsometry.norm_toContinuousLinearMap_le
    α R _

private theorem cylHolder_fluxInput_of_operatorBounds
    {A₀ A₁ H₀ H₁ : Type} [NormedAddCommGroup A₀] [NormedSpace ℝ A₀]
    [NormedAddCommGroup A₁] [NormedSpace ℝ A₁] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup H₁] [NormedSpace ℝ H₁] (α : ℝ≥0) (r : ℝ) {B : ℝ≥0∞}
    (a : Point n → A₀) (b' : Point n → A₁)
    (q₀ : Point n → (Point n [×0]→L[ℝ] H₀)) (q₁ : Point n → (Point n [×1]→L[ℝ] H₁))
    (ha₀ : cylHolder α r (iteratedFDeriv ℝ 1 a) ≤ B)
    (hb₀ : cylHolder α r (iteratedFDeriv ℝ 0 b') ≤ B)
    (hb₁ : cylHolder α r (fun p => p.1 • iteratedFDeriv ℝ 1 b' p) ≤ B)
    (hq₀raw : cylHolder α r q₀ ≤ B) (hq₁raw : cylHolder α r q₁ ≤ B) :
    cylHolder α r (fun p => ((b' p,fderiv ℝ a p,p.1 • fderiv ℝ b' p),
      q₀ p Fin.elim0,fun j : Fin (n+1) => q₁ p (fun _ => coordDir n j))) ≤ 5*B := by
  have hlabel := (cylHolder_comp_contraction_le (physicalCoordinateJetZero n A₁)
    (norm_physicalCoordinateJetZero_le n A₁) α r (iteratedFDeriv ℝ 0 b')).trans hb₀
  simp only [Function.comp_def,physicalCoordinateJetZero_iteratedFDeriv] at hlabel
  have ha : cylHolder α r (fderiv ℝ a) ≤ B := by
    have h := cylHolder_curryOne a (fun _ => 1) α r
    simp only [one_smul] at h
    exact h.trans ha₀
  have hb := (cylHolder_curryOne b' Prod.fst α r).trans hb₁
  have hq₀ := (cylHolder_comp_contraction_le (physicalCoordinateJetZero n H₀)
    (norm_physicalCoordinateJetZero_le n H₀) α r q₀).trans hq₀raw
  let T : (Point n [×1]→L[ℝ] H₁) →L[ℝ] (Fin (n+1) → H₁) := ContinuousLinearMap.pi
    (fun j => ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Point n) H₁ (fun _ => coordDir n j))
  have hT : ‖T‖ ≤ 1 := by
    apply T.opNorm_le_bound zero_le_one
    intro f
    rw [one_mul]
    exact (pi_norm_le_iff_of_nonneg (norm_nonneg f)).mpr fun j => by
      change ‖f (fun _ => coordDir n j)‖ ≤ ‖f‖
      simpa only [Fin.prod_univ_one,norm_coordDir,mul_one] using f.le_opNorm (fun _ : Fin 1 => coordDir n j)
  have hq₁ := (cylHolder_comp_contraction_le T hT α r q₁).trans hq₁raw
  let low (p : Point n) := (b' p,fderiv ℝ a p,p.1 • fderiv ℝ b' p)
  let high (p : Point n) := (q₀ p Fin.elim0,T (q₁ p))
  have hlow : cylHolder α r low ≤ B+(B+B) := (cylHolder_prod_le α r b'
    (fun p => (fderiv ℝ a p,p.1 • fderiv ℝ b' p))).trans
    (add_le_add hlabel ((cylHolder_prod_le α r (fderiv ℝ a) (fun p => p.1 • fderiv ℝ b' p)).trans
      (add_le_add ha hb)))
  have hhigh : cylHolder α r high ≤ B+B := (cylHolder_prod_le α r (fun p => q₀ p Fin.elim0) (T ∘ q₁)).trans
    (add_le_add hq₀ hq₁)
  exact (cylHolder_prod_le α r low high).trans ((add_le_add hlow hhigh).trans_eq (by ring))

/-- All input slots together obey the five individual physical jet estimates at order `s`. -/
theorem cylHolder_fluxSobolevInput (s : ℕ) (hτ : 0 < τ) (hτ₁ : τ ≤ 1)
    {α : ℝ≥0} (hασ : (α : ℝ) ≤ σ) (hσ₁ : σ ≤ 1) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hCs : ∀ t, 0 ≤ Cs t) {F : ℝ} (hF : 0 ≤ F)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    (hf : FrozenSimonHolderEstimate A hsphere k s Φ q χ σ (F*ε)) :
    cylHolder α (τ/16) (P.fluxSobolevInput s) ≤ 5 * ENNReal.ofReal ((18*(C+Cs s)+3*F)*ε) := by
  obtain ⟨hQ,hA,hB⟩ := P.weightedJetBounds hτ hτ₁ hασ hσ₁ hε hC hCs s hF hχ hf
  have ha := hA 0 (by decide)
  have hb₀ := hB 0 (by decide)
  have hb₁ := hB 1 (by decide)
  simp only [pow_zero,one_smul] at ha hb₀
  simp only [pow_one] at hb₁
  exact cylHolder_fluxInput_of_operatorBounds (n := n) (A₀ := Vec d) (A₁ := ↥(linkDegreeOneSubspace A k))
    (H₀ := LinkSobolev A (s+2)) (H₁ := LinkSobolev A (s+1)) α (τ/16) (fun p => (P.gauge p).1)
    (fun p => (P.gauge p).2) (physicalAngularSobolevJet A hsphere (s+2) 0 P.dividedHeight)
    (physicalAngularSobolevJet A hsphere (s+1) 1 P.dividedHeight) ha hb₀ hb₁ (hQ 0 (by decide)) (hQ 1 (by decide))

/-- A physical first jet is reconstructed on the closed cores by the same
linear chart operator at every point of the cylinder. -/
theorem angularFluxInputCLM_eval (D : AnnularChartCover A) (s : ℕ)
    {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hs : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) (hτ : 0 < τ)
    {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
    (hχ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
    {p : Point n} (hp : p ∈ cylinder n (τ/16)) (i : Fin D.count) {x : Vec l}
    (hx : x ∈ closedBall (D.center i) (D.radius i)) (a : SimonFluxCoordinate b₀ n d l) :
    chartBesselPointEvalL hs (Nat.cast_nonneg (s+1)) x
      (D.angularFluxInputCLM hsphere k n s e hs (P.fluxSobolevInput s p) i a) =
        (simonFluxJetCoordinates e (P.realizedCovariantAreaFirstJet (D.index i) p x) a : ℂ) := by
  let m := s+1
  let T := D.angularFluxInputCLM hsphere k n s e hs
  have hT := (D.exists_angularFluxInputCLM hsphere k n s e hs).choose_spec
  obtain ⟨u,hu,hval⟩ := P.exists_dividedHeightSection hτ s hχ hp
  choose w hw hwval using fun j => P.exists_mixedBaseHeightSection hτ s hχ hp j
  let z := P.fluxSobolevInput s p
  have hz : z = (z.1,smoothLinkSobolev A hsphere (s+2) u,fun j => smoothLinkSobolev A hsphere m (w j)) :=
    Prod.ext rfl (Prod.ext hu (funext hw))
  change chartBesselPointEvalL hs _ x (T z i a) = _
  rw [hz]
  obtain ⟨hl,hq,hb,hn⟩ := hT z.1 u w i x hx
  rcases a with a | (a | (⟨j,a⟩ | ⟨j,a⟩))
  · exact hl a
  · refine (hq a).trans ?_
    rw [hval]
    rfl
  · refine (hb j a).trans ?_
    change ((((w j).val (A.param (D.index i) x)).val +
      (coordDir n j).1 • (u.val (A.param (D.index i) x)).val) a : ℂ) =
      (fderiv ℝ (fun y => P.height y (A.param (D.index i) x)) p (coordDir n j) a : ℂ)
    rw [hwval,hval,P.fderiv_height_apply_eq_weighted hτ hp]
  · refine (hn j a).trans ?_
    simp only [hval]
    rfl

/-- The chart field realizing the physical jet at every core point. -/
theorem exists_angularFluxChartInputs (D : AnnularChartCover A) (s : ℕ)
    {b₀ : ℕ} (e : Basis (Fin b₀) ℝ (SimonFluxLowJet ↥(linkDegreeOneSubspace A k) n d))
    (hs : finrank ℝ (Vec l) < 2 * ((s+1 : ℕ) : ℝ)) :
    let m := s+1
    ∃ T : SimonFluxSobolevInput A k n s →L[ℝ]
        (Fin D.count → SimonFluxCoordinate b₀ n d l → H^{(m : ℝ)}(Vec l)),
    ∀ (_ : 0 < τ) {χ : ball (0 : Vec n) τ → SmoothNormalSection A}
      (_ : ∀ y θ, ((χ y).val θ).val = (q y).normal θ)
      (p : Point n), p ∈ cylinder n (τ/16) → ∀ i : Fin D.count, ∀ x ∈ closedBall (D.center i) (D.radius i),
      ∀ a, chartBesselPointEvalL hs (Nat.cast_nonneg m) x (T (P.fluxSobolevInput s p) i a) =
        (simonFluxJetCoordinates e (P.realizedCovariantAreaFirstJet (D.index i) p x) a : ℂ) := by
  intro m
  exact ⟨D.angularFluxInputCLM hsphere k n s e hs,fun hτ {_} hχ _ hp i _ hx a =>
    P.angularFluxInputCLM_eval D s e hs hτ hχ hp i hx a⟩

end SimonPhysicalSlice

end
end Schauder.Analyticity
