import Uniruledness.AbelianCover.HolomorphicBranchDivision
import Uniruledness.AbelianCover.HolomorphicHypersurfaceGluing
import Uniruledness.AbelianCover.ToricAnalyticCechOverlapCoordinates

/-!
# Holomorphic lifts of branch data on actual toric intersections
-/

namespace Uniruledness.AbelianCover

noncomputable section

open Set Uniruledness.AppendixA

private abbrev V := Fin 3 → ℂ
private abbrev β (i : MaximalChart) (b : Fin 4) (x : V) :=
  MvPolynomial.aeval x (hBranchPolynomialSection ℂ i b)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Locally holomorphic data on a branch of any actual toric chart
intersection have a holomorphic lift to the ambient intersection. -/
theorem hBranchPolynomialSection_extend_holomorphic_on_intersection
    (i : MaximalChart) (J : Finset MaximalChart) (b : Fin 4) (s : V → ℂ)
    (hLift : ∀ x ∈ puncturedCoordinates (toricCechPuncturedCoordinates i J),
      ∃ (U : Set V) (f : V → ℂ), IsOpen U ∧ x ∈ U ∧
        U ⊆ puncturedCoordinates (toricCechPuncturedCoordinates i J) ∧ DifferentiableOn ℂ f U ∧
        EqOn f s (U ∩ {x | β i b x = 0})) :
    ∃ g : V → ℂ, DifferentiableOn ℂ g (puncturedCoordinates (toricCechPuncturedCoordinates i J)) ∧
      EqOn g s (puncturedCoordinates (toricCechPuncturedCoordinates i J) ∩ {x | β i b x = 0}) := by
  apply exists_holomorphic_hypersurface_extension_puncturedProduct _ _ (hBranchPolynomialSection_nonzero_dense i b) _ hLift
  · exact fun x _ => (complexPolynomial_analyticAt (hBranchPolynomialSection ℂ i b) x).differentiableAt.differentiableWithinAt
  · intro U hU _ f hf hz
    exact hBranchPolynomialSection_holomorphic_division i b hU hf hz

end

end Uniruledness.AbelianCover
