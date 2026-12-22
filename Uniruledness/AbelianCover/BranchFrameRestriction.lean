import Uniruledness.AbelianCover.BranchAlgebraBaseChange
import Uniruledness.AbelianCover.BranchFrameChange

/-!
# Restrict the character coordinates under changes of branch frame
-/

namespace Uniruledness.AbelianCover

variable {R S : Type*} [CommRing R] [CommRing S]

theorem branchFrameRestriction_coordinate (g : R →+* S) (s : Fin 4 → R) (v : Rˣ)
    (x : BranchAlgebra s) (a : CoverCharacter) :
    branchAlgebraCoordinates (g ∘ scaleBranchSections s v)
      (branchAlgebraMap g (scaleBranchSections s v) (branchFrameEquiv s v x)) a =
      (g (↑(v⁻¹) : R)) ^ characterDegree a *
        branchAlgebraCoordinates (g ∘ s) (branchAlgebraMap g s x) a := by
  rw [branchAlgebraMap_coordinate, branchFrameEquiv_coordinate, map_mul, map_pow,
    branchAlgebraMap_coordinate]

/-- If the frame transition restricts to one, the two restricted character
coordinates agree for every character. -/
theorem branchFrameRestriction_coordinate_of_unit_one (g : R →+* S) (s : Fin 4 → R) (v : Rˣ)
    (hv : g (v : R) = 1) (x : BranchAlgebra s) (a : CoverCharacter) :
    branchAlgebraCoordinates (g ∘ scaleBranchSections s v)
      (branchAlgebraMap g (scaleBranchSections s v) (branchFrameEquiv s v x)) a =
      branchAlgebraCoordinates (g ∘ s) (branchAlgebraMap g s x) a := by
  have hInv : g (↑(v⁻¹) : R) * g (v : R) = 1 := by rw [← map_mul]; simp
  rw [branchFrameRestriction_coordinate]
  simp [show g (↑(v⁻¹) : R) = 1 from by simpa only [hv, mul_one] using hInv]

end Uniruledness.AbelianCover
