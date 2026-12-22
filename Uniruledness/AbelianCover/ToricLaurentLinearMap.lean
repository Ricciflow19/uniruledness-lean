import Uniruledness.AbelianCover.ToricAnalyticFrameLaurentSupport

/-!
# Applying a continuous linear map to toric Laurent coefficients
-/

namespace Uniruledness.AbelianCover

open Set Uniruledness.AppendixA

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev torus := puncturedCoordinates (Finset.univ : Finset (Fin 3))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- Normal summability survives any fixed continuous linear projection. -/
theorem ToricLaurentNormallySummable.map {a : Ray → E} (h : ToricLaurentNormallySummable a)
    (L : E →L[ℂ] F) : ToricLaurentNormallySummable (L ∘ a) := by
  intro r hr
  have hBound := (h r hr).mul_left ‖L‖
  apply hBound.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (toricLaurentRadiusWeight_nonneg hr m))
  intro m
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (L.le_opNorm (a m)) (toricLaurentRadiusWeight_nonneg hr m)

/-- The same projection can be performed before or after Laurent extraction. -/
theorem toricLaurentCoefficient_map {f : V → E} (h : DifferentiableOn ℂ f torus)
    (L : E →L[ℂ] F) (m : Ray) :
    toricLaurentCoefficient (L ∘ f) m = L (toricLaurentCoefficient f m) := by
  let a := L ∘ toricLaurentCoefficient f
  have hEq : EqOn (L ∘ f) (fun z => ∑' n : Ray, toricLaurentMonomial z n • a n) torus := by
    intro z hz
    have hS := (toricLaurentExpansion_hasSum h hz).mapL L
    simpa only [a, Function.comp_apply, map_smul] using hS.tsum_eq.symm
  exact (toricLaurentCoefficient_congr_torus hEq m).trans
    (toricLaurentCoefficient_tsum_monomial a ((toricLaurentCoefficient_normallySummable h).map L) m)

/-- Changing the Cartier frame commutes with a constant linear map on the coefficients. -/
theorem toricAnalyticNormalizeFrame_map (d : InvariantDivisor) (i : MaximalChart)
    (L : E →L[ℂ] F) (f : V → E) (z : V) :
    toricAnalyticNormalizeFrame d i (L ∘ f) z = L (toricAnalyticNormalizeFrame d i f z) := by
  simp only [toricAnalyticNormalizeFrame, Function.comp_apply, map_smul]

end

end Uniruledness.AbelianCover
