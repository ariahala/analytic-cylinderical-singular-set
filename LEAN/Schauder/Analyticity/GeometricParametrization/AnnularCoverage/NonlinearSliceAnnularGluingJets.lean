import Schauder.Analyticity.GeometricParametrization.AnnularCoverage.NonlinearSliceAnnularGluing
import Schauder.Analyticity.Foundations.MixedWeightedSpaces.MixedAngularDirectionalJets

/-! # Preservation of the annular jet estimates under gluing -/

namespace Schauder.Analyticity

open Filter Metric Set
open scoped ContDiff ENNReal Topology

variable {n : ℕ}

local notation "𝔹" => ball ((1, 0) : Point n) (1 / 8)

/-- Agreement of continuous angular fields on a physical ball preserves every
mixed jet in every angular parametrization. -/
theorem mixedAngularJet_eq_of_eqOn_physicalAnnularBaseBall
    {X Y Γ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {c p : Point n} {V v : Point n → Γ → Y}
    (h : EqOn V v (physicalAnnularBaseBall c))
    (hp : p ∈ physicalAnnularBaseBall c) (chart : X → Γ)
    (j : ℕ) (w : Fin j → Point n) :
    mixedAngularJet (fun z : Point n × X => V z.1 (chart z.2)) p w =
      mixedAngularJet (fun z : Point n × X => v z.1 (chart z.2)) p w := by
  funext q
  have he : (fun b => V b (chart q)) =ᶠ[𝓝 p] fun b => v b (chart q) :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hp) fun b hb => congrFun (h hb) (chart q)
  exact congrArg (fun t : Point n [×j]→L[ℝ] Y => t w) (he.iteratedFDeriv ℝ j).eq_of_nhds

/-- The angular Sobolev tensors and their local physical Hölder bounds are
unchanged by replacing the divided height by an equal field on the ball. -/
theorem PhysicalAnnularAngularSobolevBound.congr_height
    {l d : ℕ} {Γ : Set (Vec d)} {A : LinkAtlas l Γ}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {s : ℕ}
    {q Q : Point n → C(Γ, Vec d)} {χ : C(Γ, Vec d)} {c : Point n} {K : ℝ}
    (hq : PhysicalAnnularAngularSobolevBound A hsphere s q χ c.2 c.1 K)
    (h : EqOn Q q (physicalAnnularBaseBall c)) :
    PhysicalAnnularAngularSobolevBound A hsphere s Q χ c.2 c.1 K := by
  intro j hj
  obtain ⟨T, hT, hBound⟩ := hq j hj
  refine ⟨T, ?_, hBound⟩
  intro p hp w
  obtain ⟨u, hu, huT⟩ := hT p hp w
  refine ⟨u, ?_, huT⟩
  intro θ
  rw [hu]
  have he : (fun b => Q b θ - χ θ) =ᶠ[𝓝 p] fun b => q b θ - χ θ :=
    eventuallyEq_of_mem (isOpen_ball.mem_nhds hp) fun b hb =>
      congrArg (fun z : C(Γ, Vec d) => z θ - χ θ) (h hb)
  simp only [weightedAngularHeightJet, (he.iteratedFDeriv ℝ j).eq_of_nhds]

/-- A local physical Sobolev estimate for a decoded annulus also holds for the
global height divided by its physical radius. -/
theorem PhysicalAnnularAngularSobolevBound.of_gluedHeight
    {l d : ℕ} {Γ : Set (Vec d)} [CompactSpace Γ] {A : LinkAtlas l Γ}
    {hsphere : ∀ θ : Γ, ‖θ.val‖ = 1} {s : ℕ}
    {v V : Point n → C(Γ, Vec d)} {χ : C(Γ, Vec d)} {c : Point n} {K : ℝ}
    (hq : PhysicalAnnularAngularSobolevBound A hsphere s
      (annularPhysicalHeightQuotient c.2 c.1 v) χ c.2 c.1 K)
    (he : EqOn V (physicalAnnularHeight c v) (physicalAnnularBaseBall c)) :
    PhysicalAnnularAngularSobolevBound A hsphere s
      (fun p => p.1⁻¹ • V p) χ c.2 c.1 K := by
  apply hq.congr_height
  intro p hp
  change p.1⁻¹ • V p = annularPhysicalHeightQuotient c.2 c.1 v p
  rw [he hp, physicalAnnularHeight_div_radius]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The divided height is smooth wherever the glued height is smooth on a
physical ball with positive center radius. -/
theorem ContDiffOn.div_radial_on_physicalAnnularBaseBall {c : Point n} (hc : 0 < c.1)
    {V : Point n → E} (hs : ContDiffOn ℝ ∞ V (physicalAnnularBaseBall c)) :
    ContDiffOn ℝ ∞ (fun p => p.1⁻¹ • V p) (physicalAnnularBaseBall c) :=
  (contDiff_fst.contDiffOn.inv (fun _ hp => (radial_pos_of_mem_physicalAnnularBaseBall hc hp).ne')).smul hs

private theorem iteratedFDeriv_eqOn_unitBall {f g : Point n → E}
    (he : EqOn f g 𝔹) (j : ℕ) :
    EqOn (iteratedFDeriv ℝ j f) (iteratedFDeriv ℝ j g) 𝔹 :=
  fun _ hx => ((he.eventuallyEq_of_mem (isOpen_ball.mem_nhds hx)).iteratedFDeriv ℝ j).eq_of_nhds

/-- A normalized Hölder bound for the radius-weighted base jet of the divided
height transfers to physical coordinates. The local solution may agree with the
normalized global height only on the unit base ball. -/
theorem AnnularBaseHolderBound.physicalAnnularHeight_jet
    {c : Point n} (hc : 0 < c.1) {v V : Point n → E} {j : ℕ} {α M : ℝ}
    (hv : EqOn v (annularRescaledHeight c.2 c.1 V) 𝔹)
    (hs : ContDiffOn ℝ ∞ (fun p => p.1⁻¹ • V p) (physicalAnnularBaseBall c))
    (h : AnnularBaseHolderBound (fun e =>
      e.1 ^ j • iteratedFDeriv ℝ j (fun b : Point n => b.1⁻¹ • v b) e) α M) :
    physicalAnnularHolderNorm c.2 c.1 α
      (fun p => p.1 ^ j • iteratedFDeriv ℝ j (fun b : Point n => b.1⁻¹ • V b) p) ≤
      ENNReal.ofReal (2 * M) := by
  apply h.physicalBall_norm_le c.2 hc
  have he : EqOn (fun b : Point n => b.1⁻¹ • v b)
      (fun b : Point n => b.1⁻¹ • annularRescaledHeight c.2 c.1 V b) 𝔹 :=
    fun b hb => congrArg (b.1⁻¹ • ·) (hv hb)
  intro e he'
  have hp : spineRescale c.2 c.1 e ∈ physicalAnnularBaseBall c := by
    rw [← image_spineRescale_unitBaseBall hc]
    exact mem_image_of_mem _ he'
  have hAt : ContDiffAt ℝ j (fun b : Point n => b.1⁻¹ • V b) (spineRescale c.2 c.1 e) :=
    (hs.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  exact (congrArg (e.1 ^ j • ·) (iteratedFDeriv_eqOn_unitBall he j he')).trans
    (annularRescaledHeight_weighted_iteratedFDeriv c.2 c.1 hAt)

/-- The dimensionless label uses the same radius weight as the divided height. -/
theorem AnnularBaseHolderBound.physicalAnnularLabel_jet
    {c : Point n} (hc : 0 < c.1) {b B : Point n → E} {j : ℕ} {α M : ℝ}
    (hb : EqOn b (annularRescaledLabel c.2 c.1 B) 𝔹)
    (hs : ContDiffOn ℝ ∞ B (physicalAnnularBaseBall c))
    (h : AnnularBaseHolderBound (fun e => e.1 ^ j • iteratedFDeriv ℝ j b e) α M) :
    physicalAnnularHolderNorm c.2 c.1 α
      (fun p => p.1 ^ j • iteratedFDeriv ℝ j B p) ≤ ENNReal.ofReal (2 * M) := by
  apply h.physicalBall_norm_le c.2 hc
  intro e he
  have hp : spineRescale c.2 c.1 e ∈ physicalAnnularBaseBall c := by
    rw [← image_spineRescale_unitBaseBall hc]
    exact mem_image_of_mem _ he
  have hAt : ContDiffAt ℝ j B (spineRescale c.2 c.1 e) :=
    (hs.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  exact (congrArg (e.1 ^ j • ·) (iteratedFDeriv_eqOn_unitBall hb j he)).trans
    (annularRescaledLabel_weighted_iteratedFDeriv c.2 c.1 hAt)

/-- For positive-order center derivatives, the radius exponent is one less
than the order and the physical center offset cancels. -/
theorem AnnularBaseHolderBound.physicalAnnularCenter_jet
    {c : Point n} (hc : 0 < c.1) {a A : Point n → E} {a₀ : E} {j : ℕ} {α M : ℝ}
    (ha : EqOn a (annularRescaledCenter c.2 c.1 a₀ A) 𝔹)
    (hs : ContDiffOn ℝ ∞ A (physicalAnnularBaseBall c))
    (h : AnnularBaseHolderBound (fun e => e.1 ^ j • iteratedFDeriv ℝ (j + 1) a e) α M) :
    physicalAnnularHolderNorm c.2 c.1 α
      (fun p => p.1 ^ j • iteratedFDeriv ℝ (j + 1) A p) ≤ ENNReal.ofReal (2 * M) := by
  apply h.physicalBall_norm_le c.2 hc
  intro e he
  have hp : spineRescale c.2 c.1 e ∈ physicalAnnularBaseBall c := by
    rw [← image_spineRescale_unitBaseBall hc]
    exact mem_image_of_mem _ he
  have hAt : ContDiffAt ℝ (j + 1 : ℕ) A (spineRescale c.2 c.1 e) :=
    (hs.contDiffAt (isOpen_ball.mem_nhds hp)).of_le (by simp)
  exact (congrArg (e.1 ^ j • ·) (iteratedFDeriv_eqOn_unitBall ha (j + 1) he)).trans
    (annularRescaledCenter_weighted_iteratedFDeriv_succ c.2 hc.ne' a₀ hAt)

end Schauder.Analyticity
