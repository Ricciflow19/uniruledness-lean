import Mathlib.Tactic.Abel
import Uniruledness.AbelianCover.BranchCharacterCech
import Uniruledness.AbelianCover.ToricLogResidueCechMap

/-!
# Linear maps for the toric logarithmic residue complex
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

noncomputable section

variable (R : Type*) [CommRing R]

def toricLogCechDZero (d : InvariantDivisor) :
    (Fin 3 → ToricCechCochainZero R) →ₗ[R] (Fin 3 → ToricCechCochainOne R) where
  toFun v r := toricCechDifferentialZero R d (v r)
  map_add' v w := by
    funext r i j
    simp only [Pi.add_apply, toricCechDifferentialZero, map_add, mul_add]
    abel
  map_smul' c v := by
    funext r i j
    simp only [Pi.smul_apply, RingHom.id_apply, toricCechDifferentialZero,
      map_smul, Algebra.mul_smul_comm, smul_sub]

def toricLogCechDOne (d : InvariantDivisor) :
    (Fin 3 → ToricCechCochainOne R) →ₗ[R] (Fin 3 → ToricCechCochainTwo R) where
  toFun v r := toricCechDifferentialOne R d (v r)
  map_add' v w := by
    funext r i j k
    simp only [Pi.add_apply, toricCechDifferentialOne, map_add, mul_add]
    abel
  map_smul' c v := by
    funext r i j k
    simp only [Pi.smul_apply, RingHom.id_apply, toricCechDifferentialOne,
      map_smul, Algebra.mul_smul_comm, smul_sub, smul_add]

def toricBoundaryCechDZero (d : InvariantDivisor) :
    ToricBoundaryCechZero R →ₗ[R] ToricBoundaryCechOne R where
  toFun := toricBoundaryCechDifferentialZero R d
  map_add' v w := by
    funext i j a
    simp only [toricBoundaryCechDifferentialZero, toricBoundaryCechChangeFrame, toricBoundaryCechRes,
      Pi.add_apply, Pi.sub_apply, map_add, mul_add]
    abel
  map_smul' c v := by
    funext i j a
    simp only [toricBoundaryCechDifferentialZero, toricBoundaryCechChangeFrame, toricBoundaryCechRes,
      Pi.smul_apply, Pi.sub_apply, RingHom.id_apply, map_smul, Algebra.mul_smul_comm, smul_sub]

def toricLogResidueCechRZero : (Fin 3 → ToricCechCochainZero R) →ₗ[R] ToricBoundaryCechZero R where
  toFun := toricLogResidueCechZero R
  map_add' v w := by
    funext i
    exact (toricLogResidueOnFace R {i}).map_add (fun r => v r i) (fun r => w r i)
  map_smul' c v := by
    funext i
    exact (toricLogResidueOnFace R {i}).map_smul c (fun r => v r i)

def toricLogResidueCechROne : (Fin 3 → ToricCechCochainOne R) →ₗ[R] ToricBoundaryCechOne R where
  toFun := toricLogResidueCechOne R
  map_add' v w := by
    funext i j
    exact (toricLogResidueOnFace R {i, j}).map_add (fun r => v r i j) (fun r => w r i j)
  map_smul' c v := by
    funext i j
    exact (toricLogResidueOnFace R {i, j}).map_smul c (fun r => v r i j)

theorem toricLogResidueCechRZero_surjective : Function.Surjective (toricLogResidueCechRZero R) := by
  intro w
  have hSurj (i : MaximalChart) := toricLogResidueOnFace_surjective R (J := {i}) (by simp)
  choose v hv using fun i => hSurj i (w i)
  exact ⟨fun r i => v i r, funext hv⟩

theorem toricLogResidueCechRZero_comm (d : InvariantDivisor) (v : Fin 3 → ToricCechCochainZero R) :
    toricLogResidueCechROne R (toricLogCechDZero R d v) =
      toricBoundaryCechDZero R d (toricLogResidueCechRZero R v) :=
  toricLogResidueCech_comm_zero R d v

variable (K : Type*) [Field K]

/-- The middle logarithmic complex has zero first Čech cohomology for
every nonpositive power of the branch line bundle. -/
theorem toricLogCech_exact_one (k : ℤ) (hk : 0 ≤ k) :
    Function.Exact (toricLogCechDZero K (liftCoordinates ⟨0, 0, -k⟩))
      (toricLogCechDOne K (liftCoordinates ⟨0, 0, -k⟩)) := by
  intro v
  constructor
  · intro hv
    have hPrimitive (r : Fin 3) : ∃ a : ToricCechCochainZero K, ∀ i j,
        toricCechDifferentialZero K (liftCoordinates ⟨0, 0, -k⟩) a i j = v r i j := by
      have hClosed (i j l : MaximalChart) :
          toricCechDifferentialOne K (liftCoordinates ⟨0, 0, -k⟩) (v r) i j l = 0 :=
        congrFun (congrFun (congrFun (congrFun hv r) i) j) l
      by_cases h : k = 0
      · subst k
        simp only [neg_zero] at hClosed ⊢
        exact toricTrivialCechFrames_exact_one K (v r) hClosed
      · exact negativeHCechFrames_exact_one K k (lt_of_le_of_ne hk (fun he => h he.symm)) (v r) hClosed
    choose a ha using hPrimitive
    exact ⟨a, funext fun r => funext fun i => funext fun j => ha r i j⟩
  · rintro ⟨a, rfl⟩
    funext r i j l
    exact toricCechDifferentialOne_comp_zero K _ (a r) i j l

end

end Uniruledness.AbelianCover
