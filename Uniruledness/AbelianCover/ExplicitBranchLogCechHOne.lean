import Uniruledness.AbelianCover.CechHOneExactResidues
import Uniruledness.AbelianCover.ExplicitBranchLogCechRegularComparison
import Uniruledness.AbelianCover.ExplicitBranchLogCechResidueRestriction
import Uniruledness.AbelianCover.ExplicitBranchResidueCechVanishing
import Uniruledness.AbelianCover.ToricRegularCotangentCechHOne

/-!
# Comparing the logarithmic and regular Čech cohomology for the explicit branches
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [Field K] [CharZero K]

local instance branchLogHOneBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

private theorem residueFrame_same (d : InvariantDivisor) (T : Finset MaximalChart)
    (i : MaximalChart) (hi : i ∈ T) : cechChangeFrame K d T i i hi hi = 1 :=
  divisorTransition_self K d (fun _ hx => mem_cechCommonRays.mp hx i hi)

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechResidue_comm_zero (U : Finset (Fin 4)) (d : InvariantDivisor) (x : BranchLogCechZero K U) :
    branchLogCechResidueOne K U (branchLogCechDZero K U d x) =
      toricSectionQuotientCechFamilyDZero K d (fun b : U => hBranchSection K b.val)
        (branchLogCechResidueZero K U x) := by
  funext b i j
  simp only [branchLogCechResidueOne, branchLogCechResidueZero, branchLogCechDZero,
    toricSectionQuotientCechFamilyDZero, toricSectionQuotientCechDZeroLinear, toricSectionQuotientCechDZero,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sub, Pi.sub_apply, branchLogCechTermResidue_restrict,
    residueFrame_same, Units.val_one, map_one, one_mul]

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
theorem branchLogCechResidue_comm_one (U : Finset (Fin 4)) (d : InvariantDivisor) (x : BranchLogCechOne K U) :
    branchLogCechResidueTwo K U (branchLogCechDOne K U d x) =
      toricSectionQuotientCechFamilyDOne K d (fun b : U => hBranchSection K b.val)
        (branchLogCechResidueOne K U x) := by
  funext b i j k
  simp only [branchLogCechResidueTwo, branchLogCechResidueOne, branchLogCechDOne,
    toricSectionQuotientCechFamilyDOne, toricSectionQuotientCechDOneLinear, toricSectionQuotientCechDOne,
    LinearMap.coe_mk, AddHom.coe_mk, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.proj_apply, map_sub, map_add, Pi.sub_apply, Pi.add_apply,
    branchLogCechTermResidue_restrict, residueFrame_same, Units.val_one, map_one, one_mul]

/-- First Čech cohomology of a Cartier twist of the logarithmic
cotangent modules on the affine toric cover. -/
abbrev BranchLogCechHOne (U : Finset (Fin 4)) (d : InvariantDivisor) :=
  CechHOne (branchLogCechDZero K U d) (branchLogCechDOne K U d) (branchLogCechDOne_comp_zero K U d)

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The strictly negative twists of the branch residue complex are
acyclic in degrees zero and one, so the logarithmic and ordinary
differentials have isomorphic first Čech cohomology. -/
def hBranchNegativeLogCechHOneEquiv (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    let d := liftCoordinates ⟨0, 0, -k⟩
    ToricRegularCotangentCechHOne K d ≃ₗ[K] BranchLogCechHOne K U d := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let q (b : U) := hBranchSection K b.val
  exact cechHOneEquivOfExactResidues
    (toricRegularCotangentCechDZero K d) (toricRegularCotangentCechDOne K d)
    (branchLogCechDZero K U d) (branchLogCechDOne K U d)
    (toricSectionQuotientCechFamilyDZero K d q) (toricSectionQuotientCechFamilyDOne K d q)
    (branchLogCechRegularZero K U) (branchLogCechRegularOne K U) (branchLogCechRegularTwo K U)
    (branchLogCechResidueZero K U) (branchLogCechResidueOne K U) (branchLogCechResidueTwo K U)
    (toricRegularCotangentCechDOne_comp_zero K d) (branchLogCechDOne_comp_zero K U d)
    (branchLogCechRegular_comm_zero K U d) (branchLogCechRegular_comm_one K U d)
    (branchLogCechResidue_comm_zero K U d) (branchLogCechResidue_comm_one K U d)
    (branchLogCechRegularOne_injective K U) (branchLogCechRegularTwo_injective K U)
    (branchLogCechResidue_exact_zero K U) (branchLogCechResidue_exact_one K U)
    (branchLogCechResidueZero_surjective K U)
    (hBranchNegativeResidueCechDZero_injective K U k hk) (hBranchNegativeResidueCech_exact_one K U k hk)

theorem hBranchNegativeLogCechHOne_finrank (U : Finset (Fin 4)) (k : ℤ) (hk : 0 < k) :
    Module.finrank K (BranchLogCechHOne K U (liftCoordinates ⟨0, 0, -k⟩)) = 1 :=
  (hBranchNegativeLogCechHOneEquiv K U k hk).finrank_eq.symm.trans
    (negativeHToricRegularCotangentCechHOne_finrank K k hk)

end

end Uniruledness.AbelianCover
