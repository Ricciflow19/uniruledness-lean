import Uniruledness.AbelianCover.BranchQuotientCechFamilyVanishing
import Uniruledness.AbelianCover.ExplicitBranchFaceLogCotangent

/-!
# Negative Čech vanishing for the residue complexes of the actual branches
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every closed degree-zero residue cochain on any selected family of
explicit branches vanishes for a strictly negative H twist. -/
theorem hBranchNegativeResidueCechDZero_injective (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    Function.Injective (toricSectionQuotientCechFamilyDZero K (liftCoordinates ⟨0, 0, -k⟩)
      (fun b : U => hBranchSection K b.val)) :=
  negativeHBranchQuotientCechFamilyDZero_injective K _ (fun b => hBranchSection_toTorus_ne_zero K b.val) k hk

set_option maxHeartbeats 3000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The first Čech cohomology of the actual negatively twisted branch
residue complex vanishes for every selected family of branches. -/
theorem hBranchNegativeResidueCech_exact_one (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    Function.Exact (toricSectionQuotientCechFamilyDZero K (liftCoordinates ⟨0, 0, -k⟩)
      (fun b : U => hBranchSection K b.val))
      (toricSectionQuotientCechFamilyDOne K (liftCoordinates ⟨0, 0, -k⟩)
        (fun b : U => hBranchSection K b.val)) :=
  negativeHBranchQuotientCechFamily_exact_one K _ (fun b => hBranchSection_toTorus_ne_zero K b.val) k hk

end Uniruledness.AbelianCover
