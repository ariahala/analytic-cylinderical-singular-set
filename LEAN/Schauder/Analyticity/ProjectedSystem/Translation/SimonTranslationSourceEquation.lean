import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiLinearization
import Schauder.Analyticity.ProjectedSystem.ModelOperators.SimonPhysicalJacobiNamedNormalization

/-! # The signed translation source in the projected minimal-submanifold system -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

noncomputable section

variable {l d k n : ℕ} {Γ : Set (Vec d)}

/-- The translation forcing in Proposition 2.9 is the scaled linear operator
minus the Gram-normalized translation Euler expression. The latter is
computed from the full area density of the input triple. -/
def simonTranslationSource (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) : Vec d :=
  p.1 • translationOp k a p -
    (simonTranslationGramEquiv A hs hl hcone).symm
      (simonJacobiCurrentVector fun w =>
        simonPhysicalTestedBalance A D v hk a b H w 0 0 p / p.1^(k-2))

private theorem simonJacobiCurrentVector_pairing (x : Vec d) :
    simonJacobiCurrentVector (fun w => ⟪x,w⟫_ℝ) = x := by
  let e := stdOrthonormalBasis ℝ (Vec d)
  simpa only [simonJacobiCurrentVector, OrthonormalBasis.repr_apply_apply, real_inner_comm x]
    using e.sum_repr x

private theorem simonJacobiCurrentVector_sub (F G : Vec d → ℝ) :
    simonJacobiCurrentVector (fun w => F w - G w) =
      simonJacobiCurrentVector F - simonJacobiCurrentVector G := by
  simp only [simonJacobiCurrentVector, sub_smul, Finset.sum_sub_distrib]

private theorem differentiableAt_translationColumn {a : Point n → Vec d} {p : Point n}
    (ha : ContDiffAt ℝ 2 a p) (j : Fin (n+1)) :
    DifferentiableAt ℝ (dirDeriv (coordDir n j) a) p :=
  ((ha.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
    (by norm_num)

/-- For arbitrary smooth trials the signed source is recovered by subtracting
the scaled physical balance from the scaled model balance before applying the
inverse Gram operator. -/
theorem simonTranslationSource_eq_modelBalance_sub
    (A : LinkAtlas l Γ) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (D : AnnularChartCover A) (v : linkDegreeOneSubspace A k → NormalSection Γ)
    (hv : v 0 = 0) (hk : k = l+1) (hl : 0 < l) (hcone : is_minimal_cone_link A)
    (a : Point n → Vec d) (b : Point n → linkDegreeOneSubspace A k)
    (H : Point n → C(Γ,Vec d)) (p : Point n) (hp : p.1 ≠ 0)
    (ha : ContDiffAt ℝ 2 a p) :
    let M j z w := simonModelTranslationCurrent A v hk (fderiv ℝ a z) j w
    simonTranslationSource A hs D v hk hl hcone a b H p =
      (simonTranslationGramEquiv A hs hl hcone).symm
        (simonJacobiCurrentVector fun w =>
          ((k : ℝ)-1) * M 0 p w + p.1 * ∑ j, dirDeriv (coordDir n j) (fun z => M j z w) p -
            simonPhysicalTestedBalance A D v hk a b H w 0 0 p / p.1^(k-2)) := by
  intro M
  simp_rw [show ∀ w, ((k : ℝ)-1) * M 0 p w +
      p.1 * ∑ j, dirDeriv (coordDir n j) (fun z => M j z w) p =
        ⟪simonTranslationGramOperator A hs (p.1 • translationOp k a p), w⟫_ℝ from
    fun w => scaled_simonModelTranslationCurrent_eq_translationOp A hs v hv hk a p hp
      (differentiableAt_translationColumn ha) w]
  rw [simonJacobiCurrentVector_sub, simonJacobiCurrentVector_pairing, map_sub,
    ← simonTranslationGramEquiv_apply A hs hl hcone,
    ContinuousLinearEquiv.symm_apply_apply, simonTranslationSource]

variable [CompactSpace Γ] {A : LinkAtlas l Γ} {chart : NormalizedLinkChart A k}
  {hs : ∀ θ : Γ, ‖θ.val‖ = 1} {M : VarifoldMeasure (d+n)} {Φ : Vec n → Vec d}
  {b : Vec n → chart.domain} {v : linkDegreeOneSubspace A k → NormalSection Γ}
  {bounds : ℕ → ℝ → ℝ} {σ τ ε R C : ℝ} {Cs : ℕ → ℝ}
  {q : ball (0 : Vec n) τ → PhysicalAngularSlice Γ ↥(linkDegreeOneSubspace A k)}
  {P : SimonPhysicalSlice chart hs M Φ b v bounds σ τ ε R C Cs q}
  {D : AnnularChartCover A} {smallness distortion : ℝ}

namespace SimonPhysicalSlice.EmbeddedRegularSlice

private theorem contDiffAt_center (p : SimonAnnularCenter n τ) :
    ContDiffAt ℝ ∞ (fun z => (P.gauge z).1) p.val :=
  ((P.gauge_smooth.mono (simonBase_subset_iUnion_physicalAnnularBaseBall τ)).contDiffAt
    ((isOpen_Ioo.prod isOpen_ball).mem_nhds p.property)).fst

/-- The full physical translation balance divided by its radial weight
recovers the divergence of the intrinsic center-jet current. -/
theorem physicalTestedTranslationBalance_eq_scaled_intrinsicTranslationCurrent
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    (hl : 0 < l)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) (w : Vec d) :
    simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height w 0 0 p.val / p.val.1^(k-2) =
      (l : ℝ) * P.intrinsicTranslationCurrent D hk w 0 p.val +
        p.val.1 * ∑ j, dirDeriv (coordDir n j) (P.intrinsicTranslationCurrent D hk w j) p.val := by
  let C c := simonPhysicalAmplitudeCoefficient A D v hk (fun y => (P.gauge y).1)
    (fun y => (P.gauge y).2) P.height w 0 0 c
  let B := P.intrinsicTranslationCurrent D hk w
  have hC (z : SimonAnnularCenter n τ) (j : Fin (n+1)) :
      C 0 z.val = 0 ∧ C j.succ z.val = z.val.1^l * B j z.val :=
    let h := E.physicalAmplitudeCoefficient_eq_intrinsicModes hk hU hg hb z w 0
      (SimonCompactJacobiTest.zeroSection A) j
    ⟨h.1, h.2.1⟩
  have hj (j : Fin (n+1)) : C j.succ =ᶠ[𝓝 p.val] (fun z => z.1^l * B j z) := by
    filter_upwards [(isOpen_Ioo.prod isOpen_ball).mem_nhds p.property] with z hz
    exact (hC ⟨z,hz⟩ j).2
  have hderiv (j : Fin (n+1)) : dirDeriv (coordDir n j) (C j.succ) p.val =
      dirDeriv (coordDir n j) (fun z => z.1^l * B j z) p.val :=
    congrArg (fun L : Point n →L[ℝ] ℝ => L (coordDir n j)) (hj j).fderiv_eq
  have hr : p.val.1 ≠ 0 := p.property.1.1.ne'
  have he : k - 2 + 1 = l := by omega
  change ((∑ j, dirDeriv (coordDir n j) (C j.succ) p.val) - C 0 p.val) / p.val.1^(k-2) =
    (l : ℝ) * B 0 p.val + p.val.1 * ∑ j, dirDeriv (coordDir n j) (B j) p.val
  simp only [(hC p 0).1, sub_zero, hderiv]
  apply (div_eq_iff (pow_ne_zero _ hr)).2
  apply mul_left_cancel₀ hr
  rw [radial_mul_divergence_pow l B p.val
    (fun j => (E.contDiffAt_intrinsicTranslationCurrent hk w j hU hg p (hb p)).differentiableAt
      (by simp))]
  rw [← he, pow_succ]
  ring

/-- On the embedded slice, the source is the scaled divergence of the signed
model-minus-actual translation current, normalized by the link Gram form. -/
theorem translationSource_eq_scaled_intrinsicCurrentRemainder
    (E : P.EmbeddedRegularSlice D smallness distortion) (hk : k = l+1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A) (hv : v 0 = 0)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) :
    let a := fun z => (P.gauge z).1
    let M j w z := simonModelTranslationCurrent A v hk (fderiv ℝ a z) j w
    let F j w z := M j w z - P.intrinsicTranslationCurrent D hk w j z
    simonTranslationSource A hs D v hk hl hcone a (fun z => (P.gauge z).2) P.height p.val =
      (simonTranslationGramEquiv A hs hl hcone).symm
        (simonJacobiCurrentVector fun w =>
          (l : ℝ) * F 0 w p.val + p.val.1 * ∑ j, dirDeriv (coordDir n j) (F j w) p.val) := by
  intro a M F
  have ha : ContDiffAt ℝ 2 a p.val := (contDiffAt_center (P := P) p).of_le (by simp)
  rw [simonTranslationSource_eq_modelBalance_sub A hs D v hv hk hl hcone a
    (fun z => (P.gauge z).2) P.height p.val p.property.1.1.ne' ha]
  apply congrArg (simonTranslationGramEquiv A hs hl hcone).symm
  apply congrArg simonJacobiCurrentVector
  funext w
  have hM (j : Fin (n+1)) : DifferentiableAt ℝ (M j w) p.val := by
    simp_rw [M, simonModelTranslationCurrent_eq_inner A hs v hv hk]
    change DifferentiableAt ℝ (fun z =>
      ⟪simonTranslationGramOperator A hs (dirDeriv (coordDir n j) a z),w⟫_ℝ) p.val
    exact ((simonTranslationGramOperator A hs).differentiableAt.comp _
      (differentiableAt_translationColumn ha j)).inner ℝ (differentiableAt_const w)
  have hF (j : Fin (n+1)) :
      dirDeriv (coordDir n j) (F j w) p.val =
        dirDeriv (coordDir n j) (M j w) p.val -
          dirDeriv (coordDir n j) (P.intrinsicTranslationCurrent D hk w j) p.val := by
    change fderiv ℝ (fun z => M j w z - P.intrinsicTranslationCurrent D hk w j z) p.val
        (coordDir n j) = _
    have hC := (E.contDiffAt_intrinsicTranslationCurrent hk w j hU hg p (hb p)).differentiableAt
      (by simp)
    rw [fderiv_fun_sub (hM j) hC]
    rfl
  have hkl : (k : ℝ) - 1 = l := by exact_mod_cast (show (k : ℤ) - 1 = l by omega)
  rw [hkl, E.physicalTestedTranslationBalance_eq_scaled_intrinsicTranslationCurrent hk hl hU hg hb]
  simp only [hF, Finset.sum_sub_distrib, F]
  ring

/-- The center of the actual stationary slice satisfies the translation block
of Proposition 2.9, with the signed source computed from its full area. -/
theorem translationOp_eq_source
    (E : P.EmbeddedRegularSlice D smallness distortion)
    (hM : IsMultiplicityOneStationary (k+n) M) (hk : k = l+1)
    (hl : 0 < l) (hcone : is_minimal_cone_link A)
    {U : Set ↥(linkDegreeOneSubspace A k)} (hU : IsOpen U)
    (hg : HasSimonGaugeModelGeometry A hs k n U v)
    (hb : ∀ p : SimonAnnularCenter n τ, (P.gauge p.val).2 ∈ U)
    (p : SimonAnnularCenter n τ) :
    translationOp k (fun y => (P.gauge y).1) p.val =
      p.val.1⁻¹ • simonTranslationSource A hs D v hk hl hcone (fun y => (P.gauge y).1)
        (fun y => (P.gauge y).2) P.height p.val := by
  have hz (w : Vec d) : simonPhysicalTestedBalance A D v hk (fun y => (P.gauge y).1)
      (fun y => (P.gauge y).2) P.height w 0 0 p.val / p.val.1^(k-2) = 0 := by
    rw [E.physicalTestedTranslationBalance_eq_scaled_intrinsicTranslationCurrent hk hl hU hg hb,
      E.scaled_intrinsicTranslationCurrent_eq_zero hM hk w hU hg p (hb p)]
  simp only [simonTranslationSource, hz, simonJacobiCurrentVector, zero_smul,
    Finset.sum_const_zero, map_zero, sub_zero, inv_smul_smul₀ p.property.1.1.ne']

end SimonPhysicalSlice.EmbeddedRegularSlice
end
end Schauder.Analyticity
