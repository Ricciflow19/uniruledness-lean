import Uniruledness.AbelianCover.BranchFrameRestriction

/-!
# Coefficient base change commutes with a common change of branch frame
-/

namespace Uniruledness.AbelianCover

variable {R S : Type*} [CommRing R] [CommRing S]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Restricting coefficients after a frame change agrees with changing the
frame by the restricted unit after restricting coefficients. -/
theorem branchFrameEquiv_baseChange (f : R →+* S) (s : Fin 4 → R) (v : Rˣ) (x : BranchAlgebra s) :
    branchAlgebraMap f (scaleBranchSections s v) (branchFrameEquiv s v x) =
      branchFrameEquiv (f ∘ s) (v.map f.toMonoidHom) (branchAlgebraMap f s x) := by
  apply (branchAlgebraCoordinates (f ∘ scaleBranchSections s v)).injective
  apply Finsupp.ext
  intro a
  change branchAlgebraCoordinates (f ∘ scaleBranchSections s v)
    (branchAlgebraMap f (scaleBranchSections s v) (branchFrameEquiv s v x)) a =
    branchAlgebraCoordinates (scaleBranchSections (f ∘ s) (v.map f.toMonoidHom))
      (branchFrameEquiv (f ∘ s) (v.map f.toMonoidHom) (branchAlgebraMap f s x)) a
  rw [branchFrameRestriction_coordinate, branchFrameEquiv_coordinate] <;> simp

end Uniruledness.AbelianCover
