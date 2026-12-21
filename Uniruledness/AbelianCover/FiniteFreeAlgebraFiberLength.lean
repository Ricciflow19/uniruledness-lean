import Uniruledness.AbelianCover.ArtinianAlgebraLocalLength
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Residue-degree-weighted lengths of fibers of finite free algebras
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators TensorProduct

noncomputable section

variable (A B F : Type*) [CommRing A] [IsDomain A] [CommRing B] [Algebra A B]
  [Module.Finite A B] [Module.Free A B] [Field F] [Algebra A F]

private abbrev Fiber := F ⊗[A] B
private abbrev localFiber (p : PrimeSpectrum (Fiber A B F)) := Localization.AtPrime p.asIdeal

set_option maxHeartbeats 8000000 in
/-- The sum of local lengths times residue degrees in every field
fiber of a finite free algebra equals the rank of the algebra. -/
theorem finiteFreeAlgebra_fiber_localLength_sum [Fintype (PrimeSpectrum (Fiber A B F))] :
    (Module.finrank A B : ℕ∞) =
      ∑ p : PrimeSpectrum (Fiber A B F),
        Module.length (localFiber A B F p) (localFiber A B F p) *
          (Module.finrank F (IsLocalRing.ResidueField (localFiber A B F p)) : ℕ∞) := by
  letI : IsArtinianRing (Fiber A B F) := IsArtinianRing.of_finite F _
  have h := artinianAlgebra_finrank_eq_sum_localLength_mul_residueDegree F (Fiber A B F)
  rwa [Module.finrank_baseChange] at h

end

end Uniruledness.AbelianCover
