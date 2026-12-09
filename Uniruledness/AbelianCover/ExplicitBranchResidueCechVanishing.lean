import Uniruledness.AbelianCover.BranchQuotientCechFamilyVanishing
import Uniruledness.AbelianCover.ExplicitBranchFaceLogCotangent

/-!
# Negative Čech vanishing for the residue complexes of the actual branches
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every closed degree-zero residue cochain on any selected family of
explicit branches vanishes for a strictly negative H twist. -/
theorem hBranchNegativeResidueCechDZero_injective (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    Function.Injective (toricSectionQuotientCechFamilyDZero K (e := boundaryDivisor 5) (liftCoordinates ⟨0, 0, -k⟩)
      (fun b : U => hBranchSection K b.val)) := by
  let s : U → ToricSection K (boundaryDivisor 5) := fun b => hBranchSection K b.val
  have hs (b : U) : (s b).toTorus ≠ 0 := hBranchSection_toTorus_ne_zero K b.val
  exact negativeHBranchQuotientCechFamilyDZero_injective K s hs k hk

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first Čech cohomology of the actual negatively twisted branch
residue complex vanishes for every selected family of branches. -/
theorem hBranchNegativeResidueCech_exact_one (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    Function.Exact (toricSectionQuotientCechFamilyDZero K (e := boundaryDivisor 5) (liftCoordinates ⟨0, 0, -k⟩)
      (fun b : U => hBranchSection K b.val))
      (toricSectionQuotientCechFamilyDOne K (e := boundaryDivisor 5) (liftCoordinates ⟨0, 0, -k⟩)
        (fun b : U => hBranchSection K b.val)) := by
  let s : U → ToricSection K (boundaryDivisor 5) := fun b => hBranchSection K b.val
  have hs (b : U) : (s b).toTorus ≠ 0 := hBranchSection_toTorus_ne_zero K b.val
  exact negativeHBranchQuotientCechFamily_exact_one K s hs k hk

end Uniruledness.AbelianCover
