import Schauder.Analyticity.GeometricParametrization.LinkFamily.AnalyticCharts.LinkFamilySimonChartIdentification
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkPolynomialAreaMoments
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkSeparatingPolynomialMoments
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkExposedPolynomialMoments
import Schauder.Analyticity.Deduction.TangentCylinderRecovery.LinkNormalizedFamilyMomentVelocity
import Mathlib.Analysis.Analytic.Constructions

/-! # Polynomial coordinates on the normalized family of minimal links -/

namespace Schauder.Analyticity

open Set Metric Filter
open scoped Topology ContDiff NNReal

noncomputable section

variable {l d k : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}

/-- The area moment of one polynomial over the embedded chart image, extended
by zero away from the chart's open parameter domain. -/
def NormalizedLinkChart.polynomialMoment (chart : NormalizedLinkChart A k)
    (P : MvPolynomial (Fin d) ℝ) (b : ↥(linkDegreeOneSubspace A k)) : ℝ := by
  classical
  exact if hb : b ∈ chart.domain then
    embeddedLinkPolynomialMoment l (range (linkDirection (chart.height ⟨b, hb⟩).val)) P else 0

/-- The finite vector of ambient polynomial measurements used for inversion. -/
def NormalizedLinkChart.polynomialMoments (chart : NormalizedLinkChart A k) {m : ℕ}
    (P : Fin m → MvPolynomial (Fin d) ℝ) (b : ↥(linkDegreeOneSubspace A k)) : Fin m → ℝ :=
  fun i => chart.polynomialMoment (P i) b

/-- Scalar moments analytic at zero whose differentials separate all nonzero
Jacobi labels admit one finite measurement vector with injective derivative. -/
theorem NormalizedLinkChart.exists_injective_polynomialMoments_of_separates
    (chart : NormalizedLinkChart A k) (hs : ∀ θ : Γ, ‖θ.val‖ = 1)
    (hm : ∀ P, AnalyticAt ℝ (chart.polynomialMoment P) 0)
    (hsep : ∀ b : ↥(linkDegreeOneSubspace A k), b ≠ 0 →
      ∃ P, fderiv ℝ (chart.polynomialMoment P) 0 b ≠ 0) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ),
      AnalyticAt ℝ (chart.polynomialMoments P) 0 ∧ Function.Injective (fderiv ℝ (chart.polynomialMoments P) 0) := by
  let _ : FiniteDimensional ℝ ↥(linkDegreeOneSubspace A k) := finiteDimensional_linkDegreeOneSubspace A hs k
  let J := fun P => fderiv ℝ (chart.polynomialMoment P) 0
  obtain ⟨m, P, hP⟩ := exists_finite_injective_polynomialMomentDerivative J hsep
  have hJ : HasFDerivAt (chart.polynomialMoments P) (ContinuousLinearMap.pi (fun i => J (P i))) 0 :=
    hasFDerivAt_pi.mpr fun i => (hm (P i)).differentiableAt.hasFDerivAt
  refine ⟨m, P, AnalyticAt.pi (fun i => hm (P i)), ?_⟩
  rw [hJ.fderiv]
  exact hP

set_option maxHeartbeats 2600000 in
set_option cleanup.letToHave false in
/-- The actual degree-one family admits finitely many intrinsic polynomial
area moments with injective differential. The family, its angular velocity,
and the separating polynomials are constructed from the link hypotheses. -/
theorem NormalizedLinkChart.exists_nondegenerate_polynomialMoments
    (chart : NormalizedLinkChart A k) (hs : ∀ θ : Γ, ‖θ.val‖ = 1) (hk : k = l + 1)
    (hmin : is_minimal_spherical_link A) (hint : DegreeOneIntegrable A k) :
    ∃ (m : ℕ) (P : Fin m → MvPolynomial (Fin d) ℝ),
      AnalyticAt ℝ (chart.polynomialMoments P) 0 ∧ Function.Injective (fderiv ℝ (chart.polynomialMoments P) 0) := by
  classical
  let E := ↥(linkDegreeOneSubspace A k)
  let C := annularChartCover A
  let α : ℝ≥0 := 1/2
  have hα : 0 < α := by norm_num [α]
  have hα₁ : α < 1 := by norm_num [α]
  obtain ⟨V, ρ, K, η, hρ, hη, hzero, hV, hfamily, hK, _, hexh, _, hpos, hjoint, _⟩ :=
    exists_analytic_minimalLinkFamily C hs hk hmin hα hα₁ hint
  let U : Set E := ball 0 ρ
  let φ (b : E) := linkDirection (holderHeightSection C (V b))
  let M (P : MvPolynomial (Fin d) ℝ) (b : E) := embeddedLinkPolynomialMoment l (range (φ b)) P
  have hU : U ∈ 𝓝 (0 : E) := ball_mem_nhds _ hρ
  obtain ⟨O, hO, hO₀, hdom, _, hmatch⟩ := chart.exists_open_height_eq_of_exhaustion
    (fun b => holderHeightSection C (V b)) (fun b hb => (hfamily b hb).2.2.1) K hK hη hexh
  have hmatchM (P : MvPolynomial (Fin d) ℝ) : chart.polynomialMoment P =ᶠ[𝓝 0] M P := by
    filter_upwards [hO.mem_nhds hO₀] with b hb
    have hd := hdom hb
    simp only [NormalizedLinkChart.polynomialMoment, dite_eq_left hd, M, φ, hmatch ⟨b, hd⟩ hb]
  have hJ (i : Fin A.count) : ContDiffOn ℝ ∞
      (fun z : E × Vec l => φ z.1 (A.param i z.2)) (U ×ˢ (A.param i).source) := (hjoint i).1
  have he : ∀ᶠ b in 𝓝 (0 : E), Topology.IsEmbedding (φ b) ∧
      (∀ i n, ContDiffOn ℝ (n : ℕ) (fun q => φ b (A.param i q)) (A.param i).source) ∧
      ∀ i p, p ∈ (A.param i).source → Function.Injective (fderiv ℝ (fun q => φ b (A.param i q)) p) := by
    filter_upwards [hU] with b hb
    have hminb := (hfamily b hb).2.1
    refine ⟨hminb.1, fun i n => ?_, fun i p hp => ((hminb.2.2 i).2 p hp).1⟩
    exact ((hJ i).comp (contDiffOn_const.prodMk contDiffOn_id) (fun q hq => ⟨hb,hq⟩)).of_le
      (by simp)
  choose H hH hrepr using hpos 0
  have hM (P) : AnalyticAt ℝ (M P) 0 := by
    apply analyticAt_embeddedLinkPolynomialMoment_of_chartHolder C φ P he H
      (fun i => hH i 0 (mem_ball_self hρ))
    filter_upwards [hU] with b hb
    exact fun i q => hrepr i b hb q
  refine chart.exists_injective_polynomialMoments_of_separates hs
    (fun P => (hM P).congr (hmatchM P).symm) ?_
  intro b hb
  obtain ⟨v, _, _, hvel, hnonzero⟩ := exists_smooth_modelLinkVelocity C hs k hα₁.le V hzero hV b
  obtain ⟨θ, hθ⟩ := hnonzero hb
  have hv : v.val ≠ 0 := fun h => hθ (by rw [h]; rfl)
  obtain ⟨P, hP⟩ := exists_positive_riemannianVolume_integral_polynomialDifferential A hs v hv
  refine ⟨P, ?_⟩
  have hpath : HasDerivAt (fun t : ℝ => t • b) b 0 := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id (0 : ℝ)).smul_const b
  have hJline (i : Fin A.count) (p : Vec l) (hp : p ∈ (A.param i).source) :
      ContDiffAt ℝ 2 (fun z : ℝ × Vec l => φ (z.1 • b) (A.param i z.2)) (0, p) := by
    have hnear : U ×ˢ (A.param i).source ∈ 𝓝 ((0 : E), p) :=
      prod_mem_nhds hU ((A.param i).open_source.mem_nhds hp)
    have hz := ((hJ i).contDiffAt hnear).of_le (show (2 : WithTop ℕ∞) ≤ ∞ by decide)
    have harg : ContDiffAt ℝ 2 (fun z : ℝ × Vec l => (z.1 • b, z.2)) (0, p) :=
      (contDiffAt_fst.smul contDiffAt_const).prodMk contDiffAt_snd
    apply ContDiffAt.comp (g := fun z : E × Vec l => φ z.1 (A.param i z.2))
      (f := fun z : ℝ × Vec l => (z.1 • b, z.2)) (0,p) _ harg
    simpa only [zero_smul] using hz
  have hbase (θ : Γ) : φ ((0 : ℝ) • b) θ = θ.val := by simp [φ, zero_smul, hzero, linkDirection, hs]
  have hline := hasDerivAt_embeddedLinkPolynomialMoment_of_normal_velocity A hmin v
    (fun t : ℝ => φ (t • b)) hbase
    ((show Tendsto (fun t : ℝ => t • b) (𝓝 0) (𝓝 0) by simpa using hpath.continuousAt.tendsto) he)
    hJline hvel P
  have hmline : HasDerivAt (fun t : ℝ => M P (t • b)) ((fderiv ℝ (M P) 0) b) 0 :=
    (hM P).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (zero_smul ℝ b).symm
  rw [(hmatchM P).fderiv_eq, hmline.unique hline]
  exact hP.ne'

end

end Schauder.Analyticity
