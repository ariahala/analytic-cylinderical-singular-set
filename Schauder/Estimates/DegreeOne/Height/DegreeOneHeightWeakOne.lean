import Schauder.Estimates.DegreeOne.Flux.DegreeOneOddTestWeak
import Schauder.PDE.Radial.Lifting.FlatRadialLiftLaplacian
import Schauder.Estimates.Translation.TranslationJetLinearity

namespace Schauder

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal NNReal Topology RealInnerProductSpace

theorem degree_one_height_weak_one_on_doubled_cylinder :
∀ {n d : ℕ} {z f : Point n → Vec d}, degree_one_weak 1 z f →
    ∀ (φ : TestFunction (doubledUnit n) ℝ ⊤) (L : Vec d →L[ℝ] ℝ),
    let D : Set (Point n) := doubledUnit n
    let W (p : Point n) : Vec d := p.1 • z (|p.1|, p.2)
    let F (p : Point n) : Vec d := p.1⁻¹ • f (|p.1|, p.2)
    let A (p : Point n) : ℝ := L (W p) * translationOp 1 (fun q => φ q) p
    let B (p : Point n) : ℝ := L (F p) * φ p
    IntegrableOn A D → IntegrableOn B D → (∫ p in D, A p) = ∫ p in D, B p := by
  intro n d z f hw φ L D W F A B hA hB
  let negRadial : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv :=
        { toFun := fun r => -r
          invFun := fun r => -r
          left_inv := neg_neg
          right_inv := neg_neg
          map_add' := by
            intro r s
            change -(r + s) = -r + -s
            ring
          map_smul' := by
            intro c r
            exact (smul_neg c r).symm }
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  let R : Point n ≃L[ℝ] Point n :=
    negRadial.prodCongr (ContinuousLinearEquiv.refl ℝ (Vec n))
  let T : Point n →L[ℝ] Point n := R.toContinuousLinearMap
  have hRR (p : Point n) : R (R p) = p := by
    change (-(-p.1), p.2) = p
    simp
  have hR : MeasurePreserving R (volume : Measure (Point n)) volume := by
    exact (Measure.measurePreserving_neg (volume : Measure ℝ)).prod
      (MeasurePreserving.id (volume : Measure (Vec n)))
  have hEmb : MeasurableEmbedding R := R.toHomeomorph.measurableEmbedding

  let P := cylinder n 1
  let N := R ⁻¹' P
  let Z := D \ (P ∪ N)
  have hPm : MeasurableSet P := (isOpen_Ioo.prod Metric.isOpen_ball).measurableSet
  have hNm : MeasurableSet N := hPm.preimage R.continuous.measurable
  have hZm : MeasurableSet Z := (doubledUnit n).isOpen.measurableSet.diff (hPm.union hNm)
  have hDmem (p : Point n) :
      p ∈ D ↔ -1 < p.1 ∧ p.1 < 1 ∧ p.2 ∈ Metric.ball 0 1 := by
    change ((-1 < p.1 ∧ p.1 < 1) ∧ p.2 ∈ Metric.ball 0 1) ↔ _
    exact and_assoc
  have hNmem (p : Point n) :
      p ∈ N ↔ 0 < -p.1 ∧ -p.1 < 1 ∧ p.2 ∈ Metric.ball 0 1 := by
    change ((0 < -p.1 ∧ -p.1 < 1) ∧ p.2 ∈ Metric.ball 0 1) ↔ _
    exact and_assoc
  have hPD : P ⊆ D := by
    intro p hp
    exact (hDmem p).2 ⟨by linarith only [hp.1.1], hp.1.2, hp.2⟩
  have hND : N ⊆ D := by
    intro p hp
    obtain ⟨h₀, h₁, ht⟩ := (hNmem p).1 hp
    exact (hDmem p).2 ⟨by linarith only [h₁], by linarith only [h₀], ht⟩
  have hPN : Disjoint P N := by
    refine Set.disjoint_left.2 ?_
    intro p hp hn
    have hn₀ := ((hNmem p).1 hn).1
    linarith only [hp.1.1, hn₀]
  have hUZ : Disjoint (P ∪ N) Z := by
    exact Set.disjoint_left.2 (fun _ hp hz => hz.2 hp)
  have hUD : P ∪ N ⊆ D := union_subset hPD hND
  have hsplitD : (P ∪ N) ∪ Z = D := by
    ext p
    constructor
    · rintro (hp | hp)
      · exact hUD hp
      · exact hp.1
    · intro hp
      by_cases hu : p ∈ P ∪ N
      · exact Or.inl hu
      · exact Or.inr ⟨hp, hu⟩
  have haxis (p : Point n) (hp : p ∈ Z) : p.1 = 0 := by
    obtain ⟨h₀, h₁, ht⟩ := (hDmem p).1 hp.1
    rcases lt_trichotomy p.1 0 with hlt | heq | hgt
    · exact (hp.2 (Or.inr ((hNmem p).2
        ⟨by linarith only [hlt], by linarith only [h₀], ht⟩))).elim
    · exact heq
    · exact (hp.2 (Or.inl (show p ∈ P from ⟨⟨hgt, h₁⟩, ht⟩))).elim

  have hpre : R ⁻¹' N = P := by
    ext p
    change R (R p) ∈ P ↔ p ∈ P
    rw [hRR]
  have hRN : MeasurePreserving R (volume.restrict P) (volume.restrict N) := by
    simpa only [hpre] using hR.restrict_preimage hNm
  have hreflect (G : Point n → ℝ) :
      (∫ p in N, G p) = ∫ p in P, G (R p) := by
    calc
      (∫ p in N, G p) = ∫ p in N, G (R (R p)) :=
        setIntegral_congr_fun hNm (fun p _ => congrArg G (hRR p).symm)
      _ = ∫ p in P, G (R p) := by
        change (∫ p in R ⁻¹' P, (fun q => G (R q)) (R p)) =
          ∫ p in P, (fun q => G (R q)) p
        exact hR.setIntegral_preimage_emb hEmb (s := P) (g := fun q => G (R q))
  have hsplit (G : Point n → ℝ) (hG : IntegrableOn G D)
      (hzero : ∀ p : Point n, p.1 = 0 → G p = 0) :
      (∫ p in D, G p) = ∫ p in P, (G p + G (R p)) := by
    have hGP : IntegrableOn G P := hG.mono_set hPD
    have hGN : IntegrableOn G N := hG.mono_set hND
    have hGU : IntegrableOn G (P ∪ N) := hG.mono_set hUD
    have hGZ : IntegrableOn G Z := hG.mono_set (fun _ hp => hp.1)
    have hGR : IntegrableOn (fun p => G (R p)) P :=
      hRN.integrable_comp_of_integrable hGN
    have hIZ : (∫ p in Z, G p) = 0 := by
      calc
        (∫ p in Z, G p) = ∫ _p in Z, (0 : ℝ) :=
          setIntegral_congr_fun hZm (fun p hp => hzero p (haxis p hp))
        _ = 0 := integral_zero _ _
    calc
      (∫ p in D, G p) = ∫ p in (P ∪ N) ∪ Z, G p := by rw [hsplitD]
      _ = (∫ p in P ∪ N, G p) + ∫ p in Z, G p := by
        apply setIntegral_union <;> assumption
      _ = (∫ p in P, G p) + ∫ p in N, G p := by
        rw [hIZ, add_zero]
        apply setIntegral_union <;> assumption
      _ = ∫ p in P, (G p + G (R p)) := by
        rw [hreflect G, integral_add hGP hGR]

  let g : Point n → ℝ := fun p => φ p
  let gR : Point n → ℝ := fun p => g (R p)
  let ψ : Point n → ℝ := g - gR
  have hg : ContDiff ℝ ∞ g := by
    first
    | exact φ.contDiff
    | cases φ <;> assumption
  have hgR : ContDiff ℝ ∞ gR := hg.comp T.contDiff
  have hψ : ContDiff ℝ ∞ ψ := hg.sub hgR
  have hgcompact : HasCompactSupport g := by
    first
    | exact φ.hasCompactSupport
    | cases φ <;> assumption
  have hgsubset : tsupport g ⊆ D := by
    first
    | exact φ.tsupport_subset
    | cases φ <;> assumption
  have hRD (p : Point n) (hp : p ∈ D) : R p ∈ D := by
    obtain ⟨h₀, h₁, ht⟩ := (hDmem p).1 hp
    apply (hDmem (R p)).2
    change -1 < -p.1 ∧ -p.1 < 1 ∧ p.2 ∈ Metric.ball 0 1
    exact ⟨by linarith only [h₁], by linarith only [h₀], ht⟩
  have hK : IsCompact (tsupport g) := hgcompact
  have hKR : IsCompact (R '' tsupport g) := hK.image R.continuous
  have hψsupp : tsupport ψ ⊆ tsupport g ∪ R '' tsupport g := by
    apply closure_minimal
    · intro p hp
      change ψ p ≠ 0 at hp
      by_cases hp₀ : g p = 0
      · right
        refine ⟨R p, subset_closure ?_, hRR p⟩
        change g (R p) ≠ 0
        intro hR₀
        apply hp
        change g p - g (R p) = 0
        rw [hp₀, hR₀, sub_self]
      · exact Or.inl (subset_closure hp₀)
    · exact isClosed_closure.union hKR.isClosed
  have hψcompact : HasCompactSupport ψ :=
    IsCompact.of_isClosed_subset (hK.union hKR) isClosed_closure hψsupp
  have hψsubset : tsupport ψ ⊆ D := by
    intro p hp
    rcases hψsupp hp with hp | ⟨q, hq, rfl⟩
    · exact hgsubset hp
    · exact hRD q (hgsubset hq)
  let Ψ : TestFunction (doubledUnit n) ℝ ⊤ := by
    refine ⟨ψ, ?_, ?_, ?_⟩
    all_goals first | exact hψ | exact hψcompact | exact hψsubset
  have hΨodd (p : Point n) : Ψ (-p.1, p.2) = -Ψ p := by
    change g (R p) - g (R (R p)) = -(g p - g (R p))
    rw [hRR]
    ring

  have hg₂ : ContDiff ℝ 2 g := hg.of_le (by simp)
  have hgR₂ : ContDiff ℝ 2 gR := hgR.of_le (by simp)
  have hchain (p a b : Point n) :
      dirDeriv a (dirDeriv b gR) p =
        dirDeriv (T a) (dirDeriv (T b) g) (R p) := by
    rw [dirDeriv_dirDeriv_eq_secondFDeriv (hgR₂.contDiffAt (x := p)),
      dirDeriv_dirDeriv_eq_secondFDeriv (hg₂.contDiffAt (x := R p))]
    change fderiv ℝ (fderiv ℝ (fun q => g (T q))) p a b =
      fderiv ℝ (fderiv ℝ g) (T p) (T a) (T b)
    apply fderiv_fderiv_comp_clm_apply_of_contDiffAt
    exact hg₂.contDiffAt
  have hrad : T (radialDir n) = -radialDir n := by
    change (-(1 : ℝ), (0 : Vec n)) = -((1 : ℝ), (0 : Vec n))
    simp
  have htan (i : Fin n) : T (tangentDir i) = tangentDir i := by
    change (-(0 : ℝ), EuclideanSpace.single i (1 : ℝ)) =
      (0, EuclideanSpace.single i (1 : ℝ))
    rw [neg_zero]
  have hrr (p : Point n) :
      dirDeriv (radialDir n) (dirDeriv (radialDir n) gR) p =
        dirDeriv (radialDir n) (dirDeriv (radialDir n) g) (R p) := by
    rw [hchain, hrad]
    simp only [dirDeriv_dirDeriv_eq_secondFDeriv (hg₂.contDiffAt (x := R p)),
      map_neg, ContinuousLinearMap.neg_apply, neg_neg]
  have htt (p : Point n) (i : Fin n) :
      dirDeriv (tangentDir i) (dirDeriv (tangentDir i) gR) p =
        dirDeriv (tangentDir i) (dirDeriv (tangentDir i) g) (R p) := by
    rw [hchain, htan]
  have hop (p : Point n) : translationOp 1 gR p = translationOp 1 g (R p) := by
    simp only [translationOp, Nat.cast_one, sub_self, zero_div, zero_smul, add_zero,
      hrr, htt]
  have hopψ (p : Point n) :
      translationOp 1 ψ p = translationOp 1 g p - translationOp 1 g (R p) := by
    change translationOp 1 (g - gR) p = _
    rw [translationOp_sub 1 g gR hg₂.contDiffAt hgR₂.contDiffAt, hop]

  have hAred : (∫ p in D, A p) =
      ∫ p in P, L (p.1 • z p) * translationOp 1 (fun q => Ψ q) p := by
    rw [hsplit A hA (fun p hp => by simp [A, W, hp])]
    apply setIntegral_congr_fun hPm
    intro p hp
    have hr : 0 ≤ p.1 := hp.1.1.le
    have hpη : (p.1, p.2) = p := rfl
    change L (p.1 • z (|p.1|, p.2)) * translationOp 1 g p +
      L ((-p.1) • z (|-p.1|, p.2)) * translationOp 1 g (R p) =
        L (p.1 • z p) * translationOp 1 ψ p
    simp only [abs_neg, abs_of_nonneg hr, hpη, neg_smul, map_neg, hopψ]
    ring
  have hBred : (∫ p in D, B p) = ∫ p in P, L (p.1⁻¹ • f p) * Ψ p := by
    rw [hsplit B hB (fun p hp => by simp [B, F, hp])]
    apply setIntegral_congr_fun hPm
    intro p hp
    have hr : 0 ≤ p.1 := hp.1.1.le
    have hpη : (p.1, p.2) = p := rfl
    change L (p.1⁻¹ • f (|p.1|, p.2)) * g p +
      L ((-p.1)⁻¹ • f (|-p.1|, p.2)) * g (R p) =
        L (p.1⁻¹ • f p) * (g p - g (R p))
    simp only [abs_neg, abs_of_nonneg hr, hpη, inv_neg, neg_smul, map_neg]
    ring
  rw [hAred, hBred]
  exact degree_one_height_weak_odd_on_positive_cylinder hw Ψ hΨodd L

end Schauder
