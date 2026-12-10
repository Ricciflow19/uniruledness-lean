import Uniruledness.AbelianCover.WallDerivedCotangentTrace
import Uniruledness.AbelianCover.LiftedWallAffineSectionEvaluation

/-!
# Wall charts refining the preimages of the normalization cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] {Z : Scheme.{u}}
variable (p : Z ⟶ toricScheme K) (w : WallIndex) (c : wallCurve K w ⟶ Z)
variable (hc : c ≫ p = wallCurveInclusion K w)

include hc in
/-- Each of the wall's two standard chart opens lies in the pullback
of the corresponding normalization chart. -/
theorem wallAffineCechOpen_le_liftPreimage (e : Fin 2) :
    wallAffineCechOpen K w e ≤ c ⁻¹ᵁ (p ⁻¹ᵁ toricCechChartOpen K (wallChart w e)) := by
  intro x hx
  letI : IsOpenImmersion (wallAffineChart K w e) := wallAffineChart_isOpenImmersion K w e
  change x ∈ Set.range (wallAffineChart K w e) at hx
  obtain ⟨y, rfl⟩ := hx
  have h : (wallAffineChart K w e ≫ c) ≫ p = wallChartMap K w e ≫ maximalChartInclusion K (wallChart w e) := by
    rw [Category.assoc, hc, wallAffineChart_comp]
  have he := congrArg (fun m : Spec (CommRingCat.of (Polynomial K)) ⟶ toricScheme K => m y) h
  change p (c (wallAffineChart K w e y)) = maximalChartInclusion K _ (wallChartMap K w e y) at he
  change p (c (wallAffineChart K w e y)) ∈ toricCechChartOpen K (wallChart w e)
  rw [he]
  exact ⟨wallChartMap K w e y, rfl⟩

end

end Uniruledness.AbelianCover
