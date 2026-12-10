import Uniruledness.AbelianCover.CechResidueConnecting
import Uniruledness.AbelianCover.ToricBoundaryCechCycles
import Uniruledness.AbelianCover.ToricCechZeroCycles

/-!
# Computing degree one of the frame complex for regular toric differentials
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev negativeHFrame (k : ℤ) : InvariantDivisor := liftCoordinates ⟨0, 0, -k⟩

/-- Take boundary residues of the global logarithmic cochains. -/
def toricCechGlobalLogResidues (k : ℤ) :=
  cechResidueOnCycles (toricLogCechDZero K (negativeHFrame k))
    (toricBoundaryCechDZero K (negativeHFrame k)) (toricLogResidueCechRZero K)
    (toricLogResidueCechROne K) (toricLogResidueCechRZero_comm K (negativeHFrame k))

/-- First cohomology of the Čech kernel complex in the common logarithmic
frame. Its local kernel condition is regularity of the differentials. -/
abbrev ToricCotangentFrameCechHOne (k : ℤ) (hk : 0 ≤ k) :=
  (↥(cechResidueKernelCycles (toricLogCechDOne K (negativeHFrame k)) (toricLogResidueCechROne K)) ⧸
    (cechResidueKernelBoundary (toricLogCechDZero K (negativeHFrame k))
      (toricLogCechDOne K (negativeHFrame k)) (toricBoundaryCechDZero K (negativeHFrame k))
      (toricLogResidueCechRZero K) (toricLogResidueCechROne K)
      (toricLogResidueCechRZero_comm K (negativeHFrame k))
      (fun x => (toricLogCech_exact_one K k hk (toricLogCechDZero K (negativeHFrame k) x)).mpr
        ⟨x, rfl⟩)).range)

/-- The connecting equivalence identifies the cohomology with the
residue sections modulo residues of global logarithmic cochains. -/
def toricCotangentFrameCechHOneEquiv (k : ℤ) (hk : 0 ≤ k) :
    ToricCotangentFrameCechHOne K k hk ≃ₗ[K]
      (↥(toricBoundaryCechDZero K (negativeHFrame k)).ker ⧸ (toricCechGlobalLogResidues K k).range) :=
  (cechResidueConnectingEquiv (toricLogCechDZero K (negativeHFrame k))
    (toricLogCechDOne K (negativeHFrame k)) (toricBoundaryCechDZero K (negativeHFrame k))
    (toricLogResidueCechRZero K) (toricLogResidueCechROne K)
    (toricLogResidueCechRZero_comm K (negativeHFrame k)) (toricLogCech_exact_one K k hk)
    (toricLogResidueCechRZero_surjective K)).symm

private theorem toricCechGlobalLogResidues_eq_zero (k : ℤ) (hk : 0 < k) :
    toricCechGlobalLogResidues K k = 0 := by
  apply LinearMap.ext
  intro x
  have hClosed : toricLogCechDZero K (negativeHFrame k) (x : Fin 3 → ToricCechCochainZero K) = 0 :=
    x.property
  have hx : x = 0 := by
    apply Subtype.ext
    funext r
    exact negativeHCechZero_cocycle_eq_zero K k hk (x.val r) (congrFun hClosed r)
  rw [hx, map_zero, LinearMap.zero_apply]

/-- For a strictly negative twist, the residue on the exceptional toric
boundary accounts for the one-dimensional first kernel cohomology. -/
theorem negativeHToricCotangentFrameCechHOne_finrank (k : ℤ) (hk : 0 < k) :
    Module.finrank K (ToricCotangentFrameCechHOne K k hk.le) = 1 := by
  let p := (toricCechGlobalLogResidues K k).range
  have hp : p = ⊥ := by
    change (toricCechGlobalLogResidues K k).range = ⊥
    rw [toricCechGlobalLogResidues_eq_zero K k hk, LinearMap.range_zero]
  rw [(toricCotangentFrameCechHOneEquiv K k hk.le).finrank_eq, (p.quotEquivOfEqBot hp).finrank_eq,
    toricBoundaryCechCycles_finrank K k hk.le, if_neg (ne_of_gt hk)]

end

end Uniruledness.AbelianCover
