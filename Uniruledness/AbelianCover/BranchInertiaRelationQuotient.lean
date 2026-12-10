import Uniruledness.AbelianCover.CoverTopologicalWallDegrees
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The inertia relation quotient in the fundamental group computation
-/

namespace Uniruledness.AbelianCover

universe u v

noncomputable section

variable (K : Type u) [Field K]

/-- An additive relation map with the actual wall vector in its image
is onto the kernel of the inertia map. -/
theorem inertiaRelation_surjective_of_wall {P : Type v} [AddCommGroup P]
    (ρ : P →+ inertiaMap.ker) (u : P)
    (hu : (ρ u).val = branchInertiaFromWall K 3) : Function.Surjective ρ := by
  intro a
  let n := (a.val 3).val
  refine ⟨n • u, ?_⟩
  have ha := (inertiaMap_eq_zero_iff a.val).mp (LinearMap.mem_ker.mp a.property)
  apply Subtype.ext
  funext i
  change (ρ (n • u)).val i = a.val i
  rw [map_nsmul]
  change (n • (ρ u).val) i = a.val i
  rw [hu, branchInertiaFromWall_three K, ha i]
  change n • (1 : ZMod 3) = a.val 3
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

/-- The quotient by the integral relation image is trivial if the
map takes the distinguished wall class to its geometric inertia vector. -/
theorem inertiaRelationQuotient_subsingleton {P : Type v} [AddCommGroup P]
    (ρ : P →+ inertiaMap.ker) (u : P)
    (hu : (ρ u).val = branchInertiaFromWall K 3) :
    Subsingleton (inertiaMap.ker ⧸ ρ.range) := by
  exact QuotientAddGroup.subsingleton_iff.mpr
    (AddMonoidHom.range_eq_top.mpr (inertiaRelation_surjective_of_wall K ρ u hu))

end

end Uniruledness.AbelianCover
