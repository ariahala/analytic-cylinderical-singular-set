import Schauder.Geometry.Sphere.LowModes.HmTranslationFirstChartJet
import Schauder.Geometry.Sphere.Jets.HmProjectedAmbientFieldSecondChartJet

namespace Schauder

open scoped InnerProductSpace

theorem hmChartJet_two_translation (P : LinkAtlas 2 hmSphere)
    (i : Fin P.count) (c : Vec 3) (p : (P.param i).source) (I : Fin 2 → Fin 2) :
    hmChartJet (P.param i) (fun θ => hmTangentProjection θ c) 2 p.val I =
      (-⟪c, linkChartVector (P.param i) (I 0) p.val⟫_ℝ) •
        linkChartVector (P.param i) (I 1) p.val := by
  have htuple : ![I 0, I 1] = I := by
    funext j
    fin_cases j <;> rfl
  have h := P.hmChartJet_two_projectedAmbientField (fun _ : Vec 3 => c)
    contDiff_const i p.val p.property (I 0) (I 1)
  dsimp only at h
  rw [htuple] at h
  simpa [hmTangentProjection, neg_smul] using h

end Schauder
