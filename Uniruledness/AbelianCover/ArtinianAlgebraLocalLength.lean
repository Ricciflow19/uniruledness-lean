import Uniruledness.AbelianCover.LocalAlgebraLengthFinrank
import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR
import Mathlib.RingTheory.Artinian.Ring

/-!
# The degree of a finite-dimensional algebra as its local lengths
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable (K R : Type*) [Field K] [CommRing R] [Algebra K R] [IsArtinianRing R]
  [FiniteDimensional K R] [Fintype (PrimeSpectrum R)]

private abbrev L (p : PrimeSpectrum R) := Localization.AtPrime p.asIdeal

set_option maxHeartbeats 6000000 in
/-- The rank of a finite-dimensional algebra over a field is the sum
of the local multiplicities weighted by the corresponding residue degrees. -/
theorem artinianAlgebra_finrank_eq_sum_localLength_mul_residueDegree :
    (Module.finrank K R : ℕ∞) =
      ∑ p : PrimeSpectrum R, Module.length (L R p) (L R p) *
        (Module.finrank K (IsLocalRing.ResidueField (L R p)) : ℕ∞) := by
  rw [IsArtinianRing.finrank_eq_sum_primeSpectrum R K,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hSurj : Function.Surjective (algebraMap R (L R p)) :=
    IsArtinianRing.localization_surjective p.asIdeal.primeCompl (L R p)
  letI : FiniteDimensional K (L R p) :=
    Module.Finite.of_surjective (IsScalarTower.toAlgHom K R (L R p)).toLinearMap hSurj
  exact localAlgebra_finrank_eq_length_mul_residueDegree K (L R p) (L R p)

end

end Uniruledness.AbelianCover
