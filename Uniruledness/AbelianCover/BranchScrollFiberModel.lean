import Uniruledness.AbelianCover.BranchFiberRank
import Uniruledness.AbelianCover.BranchScrollDerivative

/-!
# Apply the fibre determinant calculations to the four branch equations
-/

namespace Uniruledness.AbelianCover

def branchScrollValue {K : Type*} [CommRing K] (a : Fin 4 → K × K) (u x y : K) (i : Fin 4) : K :=
  u + x * (a i).1 + y * (a i).2

variable {K : Type*} [Field K]

def branchScrollF (a : Fin 4 → K × K) (i j l : Fin 4) : Fin 3 → K :=
  ![(a i).1, (a j).1, (a l).1]

def branchScrollG (a : Fin 4 → K × K) (i j l : Fin 4) : Fin 3 → K :=
  ![(a i).2, (a j).2, (a l).2]

theorem branchScrollMinor_eq_fibreDet (a : Fin 4 → K × K) (i j l : Fin 4) :
    branchScrollMinor a i j l = branchFiberDet (fun _ => 1)
      (branchScrollF a i j l) (branchScrollG a i j l) := by
  simp [branchScrollMinor, branchFiberDet, branchScrollF, branchScrollG]
  ring

theorem branchScrollMinorRate_eq_fibreDet (a da : Fin 4 → K × K) (i j l : Fin 4) :
    branchScrollMinorRate a da i j l =
      branchFiberDet (fun _ => 1) (branchScrollF da i j l) (branchScrollG a i j l) +
      branchFiberDet (fun _ => 1) (branchScrollF a i j l) (branchScrollG da i j l) := by
  simp [branchScrollMinorRate, branchFiberDet, branchScrollF, branchScrollG]
  ring

theorem branchScrollMinor_eq_zero_of_commonZero (a : Fin 4 → K × K) (i j l : Fin 4)
    (u x y : K) (hv : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0)
    (h : ∀ q : Fin 3, branchScrollValue a u x y (![i, j, l] q) = 0) :
    branchScrollMinor a i j l = 0 := by
  rw [branchScrollMinor_eq_fibreDet]
  apply branchFiberDet_eq_zero_of_commonZero _ _ _ u x y hv
  intro q
  fin_cases q
  · simpa [branchScrollValue, branchScrollF, branchScrollG, mul_comm] using h 0
  · simpa [branchScrollValue, branchScrollF, branchScrollG, mul_comm] using h 1
  · simpa [branchScrollValue, branchScrollF, branchScrollG, mul_comm] using h 2

theorem branchScrollForward_no_commonZero [CharZero K] (t u x y : K)
    (hv : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) :
    ¬ ∀ b, branchScrollValue (branchScrollForward t) u x y b = 0 := by
  intro h
  exact branchScrollForward_no_fourfold t
    (branchScrollMinor_eq_zero_of_commonZero _ 0 1 2 _ _ _ hv (fun q => h _))
    (branchScrollMinor_eq_zero_of_commonZero _ 0 1 3 _ _ _ hv (fun q => h _))

theorem branchScrollReverse_no_commonZero [CharZero K] (t u x y : K)
    (hv : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0) :
    ¬ ∀ b, branchScrollValue (branchScrollReverse t) u x y b = 0 := by
  intro h
  exact branchScrollReverse_no_fourfold t
    (branchScrollMinor_eq_zero_of_commonZero _ 0 1 2 _ _ _ hv (fun q => h _))
    (branchScrollMinor_eq_zero_of_commonZero _ 0 1 3 _ _ _ hv (fun q => h _))

theorem branchScrollTripleJacobian_first (a da : Fin 4 → K × K) (i j l : Fin 4) (x y : K)
    (h : ∀ q : Fin 3, branchScrollValue a 1 x y (![i, j, l] q) = 0) :
    branchFiberDet (fun q => x * branchScrollF da i j l q + y * branchScrollG da i j l q)
      (branchScrollF a i j l) (branchScrollG a i j l) = branchScrollMinorRate a da i j l := by
  rw [branchScrollMinorRate_eq_fibreDet]
  apply branchFiberJacobian_first
  intro q
  fin_cases q
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 0
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 1
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 2

theorem branchScrollTripleJacobian_second (a da : Fin 4 → K × K) (i j l : Fin 4) (u y : K)
    (h : ∀ q : Fin 3, branchScrollValue a u 1 y (![i, j, l] q) = 0) :
    branchFiberDet (fun _ => 1) (fun q => branchScrollF da i j l q + y * branchScrollG da i j l q)
      (branchScrollG a i j l) = branchScrollMinorRate a da i j l := by
  rw [branchScrollMinorRate_eq_fibreDet]
  apply branchFiberJacobian_second
  intro q
  fin_cases q
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 0
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 1
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 2

theorem branchScrollTripleJacobian_third (a da : Fin 4 → K × K) (i j l : Fin 4) (u x : K)
    (h : ∀ q : Fin 3, branchScrollValue a u x 1 (![i, j, l] q) = 0) :
    branchFiberDet (fun _ => 1) (branchScrollF a i j l)
      (fun q => x * branchScrollF da i j l q + branchScrollG da i j l q) =
      branchScrollMinorRate a da i j l := by
  rw [branchScrollMinorRate_eq_fibreDet]
  apply branchFiberJacobian_third
  intro q
  fin_cases q
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 0
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 1
  · simpa [branchScrollValue, branchScrollF, branchScrollG] using h 2

end Uniruledness.AbelianCover
