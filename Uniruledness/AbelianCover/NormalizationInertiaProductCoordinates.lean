import Uniruledness.AbelianCover.CubicCotangentCharacterDescent
import Uniruledness.AbelianCover.NormalizationDeckMixedCubicCoordinates
import Uniruledness.AbelianCover.NormalizationRayZeroProductCoordinates

/-!
# Separating a branch coordinate for the inertia action
-/

namespace Uniruledness.AbelianCover

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev W := (Fin 2 → ℂ) × ℂ

/-- The coordinate-splitting map takes a chart rotation to a rotation
in the second factor alone. -/
theorem rayZeroNormalProductEquiv_rotation (j : Fin 3) (m : ℂ) (v : V) :
    rayZeroNormalProductEquiv j (cubicSingleCoordinateRotation j m v) =
      cubicCoordinateMultiplier m (rayZeroNormalProductEquiv j v) := by
  apply Prod.ext
  · funext k
    change cubicSingleCoordinateRotation j m v (j.succAbove k) = v (j.succAbove k)
    simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale, Fin.succAbove_ne]
  · change cubicSingleCoordinateRotation j m v j = m * v j
    simp [cubicSingleCoordinateRotation, mixedCubicCoordinateScale]

/-- The inverse product coordinates intertwine the same two rotations. -/
theorem rayZeroNormalProductEquiv_symm_rotation (j : Fin 3) (m : ℂ) (w : W) :
    (rayZeroNormalProductEquiv j).symm (cubicCoordinateMultiplier m w) =
      cubicSingleCoordinateRotation j m ((rayZeroNormalProductEquiv j).symm w) := by
  apply (rayZeroNormalProductEquiv j).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, rayZeroNormalProductEquiv_rotation,
    ContinuousLinearEquiv.apply_symm_apply]

end

end Uniruledness.AbelianCover
