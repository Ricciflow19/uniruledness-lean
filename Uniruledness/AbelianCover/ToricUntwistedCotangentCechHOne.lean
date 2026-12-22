import Uniruledness.AbelianCover.ToricCotangentCechHOne
import Uniruledness.AbelianCover.ToricResidueCoefficientDimensions

/-!
# The contribution of the untwisted toric cotangent complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (K : Type*) [Field K]

private abbrev zeroFrame : InvariantDivisor := liftCoordinates ⟨0, 0, -(0 : ℤ)⟩

private theorem zeroFrame_eq_zero : zeroFrame = 0 := by
  funext a
  fin_cases a <;> decide

/-- The global logarithmic cocycle with a fixed coefficient vector. -/
def toricConstantLogCycles :
    (Fin 3 → K) →ₗ[K] (toricLogCechDZero K zeroFrame).ker where
  toFun v := ⟨fun r i => algebraMap K (ChartRing K (cechCommonRays {i})) (v r), by
    change toricLogCechDZero K zeroFrame _ = 0
    funext r
    change toricCechDifferentialZero K zeroFrame _ = 0
    rw [zeroFrame_eq_zero]
    exact (toricTrivialCechZero_closed_iff K _).mpr ⟨v r, fun _ => rfl⟩⟩
  map_add' v w := Subtype.ext (funext fun r => funext fun i =>
    (algebraMap K (ChartRing K (cechCommonRays ({i} : Finset MaximalChart)))).map_add (v r) (w r))
  map_smul' t v := Subtype.ext (funext fun r => funext fun i => by
    change algebraMap K (ChartRing K (cechCommonRays {i})) (t * v r) =
      t • algebraMap K (ChartRing K (cechCommonRays {i})) (v r)
    rw [map_mul, Algebra.smul_def])

/-- Every untwisted logarithmic zero-cocycle has constant coefficients. -/
theorem toricConstantLogCycles_bijective : Function.Bijective (toricConstantLogCycles K) := by
  constructor
  · intro v w h
    funext r
    exact (algebraMap K (ChartRing K (cechCommonRays {0}))).injective
      (congrArg (fun z => z.val r 0) h)
  · intro c
    have hClosed : toricLogCechDZero K zeroFrame (c : Fin 3 → ToricCechCochainZero K) = 0 := c.property
    have h (r : Fin 3) := congrFun hClosed r
    have hEach (r : Fin 3) : ∃ t : K, ∀ i : MaximalChart,
        c.val r i = algebraMap K (ChartRing K (cechCommonRays {i})) t := by
      have hr : toricCechDifferentialZero K zeroFrame (c.val r) = 0 := h r
      have hr' : toricCechDifferentialZero K 0 (c.val r) = 0 :=
        Eq.mp (congrArg (fun d => toricCechDifferentialZero K d (c.val r) = 0) zeroFrame_eq_zero) hr
      exact (toricTrivialCechZero_closed_iff K _).mp hr'
    choose v hv using hEach
    exact ⟨v, Subtype.ext (funext fun r => funext fun i => (hv r i).symm)⟩

/-- A constant logarithmic vector has the constant residue given by the
primitive ray pairing. -/
theorem toricStandardLogResidue_constant {s : Finset (Fin 6)} {a : Fin 6} (ha : a ∈ s)
    (v : Fin 3 → K) :
    toricStandardLogResidue K ha (fun r => algebraMap K (ChartRing K s) (v r)) =
      algebraMap K (BoundaryFaceRing K s a) (toricConstantResidueMap K v a) := by
  change boundaryResidueMap K ha (toricStandardRayFunctional K s a
    (fun r => algebraMap K (ChartRing K s) (v r))) = _
  simp only [toricStandardRayFunctional, toricConstantResidueMap, LinearMap.pi_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul,
    map_add, map_mul, map_intCast, AlgHom.commutes]

set_option maxHeartbeats 2400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On untwisted logarithmic zero-cocycles, the six boundary residues
recover the three constant logarithmic coordinates. -/
theorem toricCechGlobalLogResidues_zero_injective : Function.Injective (toricCechGlobalLogResidues K 0) := by
  intro x y hxy
  obtain ⟨v, rfl⟩ := (toricConstantLogCycles_bijective K).2 x
  obtain ⟨w, rfl⟩ := (toricConstantLogCycles_bijective K).2 y
  apply congrArg (toricConstantLogCycles K)
  apply toricConstantResidueMap_injective K
  funext a
  obtain ⟨i, hi⟩ := exists_maximalChart_ray a
  have ha : a ∈ cechCommonRays ({i} : Finset MaximalChart) := by simpa using hi
  have h := congrArg (fun z => z.val i ⟨a, ha⟩) hxy
  change toricStandardLogResidue K ha (fun r => algebraMap K (ChartRing K (cechCommonRays {i})) (v r)) =
    toricStandardLogResidue K ha (fun r => algebraMap K (ChartRing K (cechCommonRays {i})) (w r)) at h
  rw [toricStandardLogResidue_constant K ha v, toricStandardLogResidue_constant K ha w] at h
  exact (algebraMap K (BoundaryFaceRing K (cechCommonRays {i}) a)).injective h

/-- The untwisted first cohomology of the regular toric frame complex
has dimension six boundary directions minus three logarithmic directions. -/
theorem toricUntwistedCotangentFrameCechHOne_finrank :
    Module.finrank K (ToricCotangentFrameCechHOne K 0 (le_refl 0)) = 3 := by
  let p := (toricCechGlobalLogResidues K 0).range
  let E := (LinearEquiv.ofBijective (toricConstantLogCycles K) (toricConstantLogCycles_bijective K)).trans
    (LinearEquiv.ofInjective (toricCechGlobalLogResidues K 0) (toricCechGlobalLogResidues_zero_injective K))
  have hRange : Module.finrank K p = 3 := by
    rw [← E.finrank_eq, Module.finrank_pi, Fintype.card_fin]
  have hBoundary : Module.finrank K (toricBoundaryCechDZero K zeroFrame).ker = 6 := by
    rw [toricBoundaryCechCycles_finrank K 0 (le_refl 0), if_pos rfl]
  letI : FiniteDimensional K (toricBoundaryCechDZero K zeroFrame).ker :=
    FiniteDimensional.of_finrank_pos (hBoundary.symm ▸ (by decide : 0 < 6))
  have h := p.finrank_quotient_add_finrank
  rw [hRange, hBoundary] at h
  rw [(toricCotangentFrameCechHOneEquiv K 0 (le_refl 0)).finrank_eq]
  exact Nat.add_right_cancel (h.trans (show (6 : ℕ) = 3 + 3 by decide))

end

end Uniruledness.AbelianCover
