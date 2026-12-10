import Uniruledness.AbelianCover.ToricSectionQuotientCechLinear
import Uniruledness.AbelianCover.ToricSectionQuotientCechVanishing

/-!
# Vanishing of the negative branch residue Čech complexes
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K] {ι : Type*}
variable (s : ι → ToricSection K (boundaryDivisor 5)) (hs : ∀ i, (s i).toTorus ≠ 0)
include hs

private abbrev negativeH (k : ℤ) : InvariantDivisor := liftCoordinates ⟨0, 0, -k⟩

/-- Every closed zero-cochain in a negatively twisted branch residue
family vanishes. -/
theorem negativeHBranchQuotientCechFamilyDZero_injective (k : ℤ) (hk : 0 < k) :
    Function.Injective (toricSectionQuotientCechFamilyDZero K (negativeH k) s) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  funext i
  exact negativeHSectionQuotientCech_zero K (s i) (hs i) k hk (x i) (congrFun hx i)

/-- The negatively twisted residue complex of any family of the branches
has vanishing first Čech cohomology. -/
theorem negativeHBranchQuotientCechFamily_exact_one (k : ℤ) (hk : 0 < k) :
    Function.Exact (toricSectionQuotientCechFamilyDZero K (negativeH k) s)
      (toricSectionQuotientCechFamilyDOne K (negativeH k) s) := by
  intro v
  constructor
  · intro hv
    have hPrim (i : ι) := negativeHSectionQuotientCech_exact_one K (s i) (hs i) k hk (v i) (congrFun hv i)
    choose u hu using hPrim
    exact ⟨u, funext hu⟩
  · rintro ⟨u, rfl⟩
    exact toricSectionQuotientCechFamilyDOne_comp_zero K (negativeH k) s u

end Uniruledness.AbelianCover
