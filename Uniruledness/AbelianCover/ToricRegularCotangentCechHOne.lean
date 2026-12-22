import Uniruledness.AbelianCover.ToricRegularCotangentCechExact
import Uniruledness.AbelianCover.ToricCotangentCechHOne

/-!
# The actual regular cotangent Čech H¹ and its logarithmic frame calculation
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

def toricRegularCotangentCechBoundary (d : InvariantDivisor) :
    ToricCotangentCechZero K →ₗ[K] (toricRegularCotangentCechDOne K d).ker :=
  (toricRegularCotangentCechDZero K d).codRestrict (toricRegularCotangentCechDOne K d).ker
    (toricRegularCotangentCechDOne_comp_zero K d)

/-- The degree-one cohomology of the actual regular differential Čech
cochains in the local Cartier frames. -/
abbrev ToricRegularCotangentCechHOne (d : InvariantDivisor) :=
  (↥(toricRegularCotangentCechDOne K d).ker ⧸ (toricRegularCotangentCechBoundary K d).range)

set_option maxHeartbeats 2200000 in
set_option backward.isDefEq.respectTransparency false in
def toricRegularCotangentCechCyclesEquiv (d : InvariantDivisor) :
    (toricRegularCotangentCechDOne K d).ker ≃ₗ[K]
      cechResidueKernelCycles (toricLogCechDOne K d) (toricLogResidueCechROne K) := by
  let P := (toricRegularCotangentCechDOne K d).ker
  let Q := cechResidueKernelCycles (toricLogCechDOne K d) (toricLogResidueCechROne K)
  let F : P →ₗ[K] Q := ((toricRegularCotangentFrameOne K).domRestrict P).codRestrict Q (fun x => by
    constructor
    · change toricLogCechDOne K d (toricRegularCotangentFrameOne K x.val) = 0
      rw [← toricRegularCotangentFrame_comm_one K d x.val, LinearMap.mem_ker.mp x.property, map_zero]
    · exact (toricRegularCotangentFrame_exact_one K _).mpr ⟨x.val, rfl⟩)
  refine LinearEquiv.ofBijective F ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext (toricRegularCotangentFrameOne_injective K (congrArg Subtype.val h))
  · intro y
    obtain ⟨x, hx⟩ := (toricRegularCotangentFrame_exact_one K y.val).mp y.property.2
    have hClosed : x ∈ P := by
      change toricRegularCotangentCechDOne K d x = 0
      apply toricRegularCotangentFrameTwo_injective K
      rw [toricRegularCotangentFrame_comm_one, hx, map_zero]
      exact y.property.1
    exact ⟨⟨x, hClosed⟩, Subtype.ext hx⟩

set_option maxHeartbeats 4500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The Čech cohomology in the logarithmic kernel model is the cohomology
of the actual regular Kähler differential cochains. -/
def toricRegularCotangentCechHOneEquiv (k : ℤ) (hk : 0 ≤ k) :
    ToricRegularCotangentCechHOne K (liftCoordinates ⟨0, 0, -k⟩) ≃ₗ[K]
      ToricCotangentFrameCechHOne K k hk := by
  let d := liftCoordinates ⟨0, 0, -k⟩
  let E := toricRegularCotangentCechCyclesEquiv K d
  let p₀ := toricRegularCotangentCechBoundary K d
  let hComp (x : Fin 3 → ToricCechCochainZero K) : toricLogCechDOne K d (toricLogCechDZero K d x) = 0 :=
    (toricLogCech_exact_one K k hk _).mpr ⟨x, rfl⟩
  let q₀ := cechResidueKernelBoundary (toricLogCechDZero K d) (toricLogCechDOne K d)
    (toricBoundaryCechDZero K d) (toricLogResidueCechRZero K) (toricLogResidueCechROne K)
    (toricLogResidueCechRZero_comm K d) hComp
  have hb : p₀.range.map E.toLinearMap = q₀.range := by
    ext y
    constructor
    · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
      let v : (toricLogResidueCechRZero K).ker := ⟨toricRegularCotangentFrameZero K u,
        (toricRegularCotangentFrame_exact_zero K _).mpr ⟨u, rfl⟩⟩
      exact ⟨v, Subtype.ext (toricRegularCotangentFrame_comm_zero K d u).symm⟩
    · rintro ⟨v, rfl⟩
      obtain ⟨u, hu⟩ := (toricRegularCotangentFrame_exact_zero K v.val).mp v.property
      refine ⟨p₀ u, ⟨u, rfl⟩, Subtype.ext ?_⟩
      change toricRegularCotangentFrameOne K (toricRegularCotangentCechDZero K d u) = toricLogCechDZero K d v.val
      rw [toricRegularCotangentFrame_comm_zero, hu]
  exact Submodule.Quotient.equiv p₀.range q₀.range E hb

/-- The actual first Čech cohomology of the strictly negatively twisted
regular toric differential cochains has dimension one. -/
theorem negativeHToricRegularCotangentCechHOne_finrank (k : ℤ) (hk : 0 < k) :
    Module.finrank K (ToricRegularCotangentCechHOne K (liftCoordinates ⟨0, 0, -k⟩)) = 1 := by
  rw [(toricRegularCotangentCechHOneEquiv K k hk.le).finrank_eq,
    negativeHToricCotangentFrameCechHOne_finrank K k hk]

end

end Uniruledness.AbelianCover
