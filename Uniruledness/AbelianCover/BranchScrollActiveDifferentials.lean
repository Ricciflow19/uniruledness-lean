import Uniruledness.AbelianCover.ActiveDifferentialMinors
import Uniruledness.AbelianCover.BranchScrollFiberModel

/-!
# Independence of active branch differentials in the three fibre frames
-/

namespace Uniruledness.AbelianCover

open Matrix

variable {K : Type*} [Field K]

def branchScrollGradFirst (a da : Fin 4 → K × K) (x y : K) (b : Fin 4) : Fin 3 → K :=
  ![x * (da b).1 + y * (da b).2, (a b).1, (a b).2]

def branchScrollGradSecond (a da : Fin 4 → K × K) (y : K) (b : Fin 4) : Fin 3 → K :=
  ![1, (da b).1 + y * (da b).2, (a b).2]

def branchScrollGradThird (a da : Fin 4 → K × K) (x : K) (b : Fin 4) : Fin 3 → K :=
  ![1, (a b).1, x * (da b).1 + (da b).2]

variable {a da : Fin 4 → K × K} {B : Finset (Fin 4)}

private theorem branchScrollActive_three
    (u x y : K) (hv : u ≠ 0 ∨ x ≠ 0 ∨ y ≠ 0)
    (hZero : ∀ b ∈ B, branchScrollValue a u x y b = 0)
    (hRate : ∀ i j l, i < j → j < l → branchScrollMinor a i j l = 0 →
      branchScrollMinorRate a da i j l ≠ 0)
    {i j l : Fin 4} (hi : i ∈ B) (hj : j ∈ B) (hl : l ∈ B) (hij : i < j) (hjl : j < l) :
    branchScrollMinorRate a da i j l ≠ 0 := by
  apply hRate i j l hij hjl
  apply branchScrollMinor_eq_zero_of_commonZero _ _ _ _ _ _ _ hv
  intro q
  fin_cases q
  · exact hZero i hi
  · exact hZero j hj
  · exact hZero l hl

theorem branchScrollActive_first (x y : K) (hCard : B.card ≤ 3)
    (hZero : ∀ b ∈ B, branchScrollValue a 1 x y b = 0) (hDistinct : Function.Injective a)
    (hRate : ∀ i j l, i < j → j < l → branchScrollMinor a i j l = 0 →
      branchScrollMinorRate a da i j l ≠ 0) :
    LinearIndependent K (fun b : (B : Set (Fin 4)) => branchScrollGradFirst a da x y b.val) := by
  apply activeDifferentials_linearIndependent B _ hCard
  · intro b hb hz
    have hf : (a b).1 = 0 := congrFun hz 1
    have hg : (a b).2 = 0 := congrFun hz 2
    have hOne : (1 : K) = 0 := by simpa [branchScrollValue, hf, hg] using hZero b hb
    exact one_ne_zero hOne
  · intro i hi j hj hij
    refine ⟨1, 2, ?_⟩
    simpa [branchScrollGradFirst, mul_comm] using
      branchFiberPair_first _ _ _ _ x y (hZero i hi) (hZero j hj) (fun h => hij.ne (hDistinct h))
  · intro i hi j hj l hl hij hjl
    have h := branchScrollActive_three (a := a) (da := da) 1 x y (Or.inl one_ne_zero)
      hZero hRate hi hj hl hij hjl
    have hRows (q : Fin 3) : branchScrollValue a 1 x y (![i, j, l] q) = 0 := by
      fin_cases q
      · exact hZero i hi
      · exact hZero j hj
      · exact hZero l hl
    rw [← branchScrollTripleJacobian_first _ _ _ _ _ _ _ hRows] at h
    convert h using 1
    exact (Matrix.det_fin_three (fun q j' : Fin 3 => branchScrollGradFirst a da x y
      (![i, j, l] q) j')).trans (by
        simp [branchScrollGradFirst, branchFiberDet, branchScrollF, branchScrollG] <;> ring)

theorem branchScrollActive_second (u y : K) (hCard : B.card ≤ 3)
    (hZero : ∀ b ∈ B, branchScrollValue a u 1 y b = 0) (hDistinct : Function.Injective a)
    (hRate : ∀ i j l, i < j → j < l → branchScrollMinor a i j l = 0 →
      branchScrollMinorRate a da i j l ≠ 0) :
    LinearIndependent K (fun b : (B : Set (Fin 4)) => branchScrollGradSecond a da y b.val) := by
  apply activeDifferentials_linearIndependent B _ hCard
  · intro b _ hz
    exact one_ne_zero (congrFun hz 0)
  · intro i hi j hj hij
    have h := branchFiberPair_second _ _ _ _ u y (by simpa [branchScrollValue] using hZero i hi)
      (by simpa [branchScrollValue] using hZero j hj) (fun h => hij.ne (hDistinct h))
    exact ⟨0, 2, by simpa [branchScrollGradSecond, sub_ne_zero] using Ne.symm h⟩
  · intro i hi j hj l hl hij hjl
    have h := branchScrollActive_three (a := a) (da := da) u 1 y (Or.inr (Or.inl one_ne_zero))
      hZero hRate hi hj hl hij hjl
    have hRows (q : Fin 3) : branchScrollValue a u 1 y (![i, j, l] q) = 0 := by
      fin_cases q
      · exact hZero i hi
      · exact hZero j hj
      · exact hZero l hl
    rw [← branchScrollTripleJacobian_second _ _ _ _ _ _ _ hRows] at h
    convert h using 1
    exact (Matrix.det_fin_three (fun q j' : Fin 3 => branchScrollGradSecond a da y
      (![i, j, l] q) j')).trans (by
        simp [branchScrollGradSecond, branchFiberDet, branchScrollF, branchScrollG] <;> ring)

theorem branchScrollActive_third (u x : K) (hCard : B.card ≤ 3)
    (hZero : ∀ b ∈ B, branchScrollValue a u x 1 b = 0) (hDistinct : Function.Injective a)
    (hRate : ∀ i j l, i < j → j < l → branchScrollMinor a i j l = 0 →
      branchScrollMinorRate a da i j l ≠ 0) :
    LinearIndependent K (fun b : (B : Set (Fin 4)) => branchScrollGradThird a da x b.val) := by
  apply activeDifferentials_linearIndependent B _ hCard
  · intro b _ hz
    exact one_ne_zero (congrFun hz 0)
  · intro i hi j hj hij
    have h := branchFiberPair_third _ _ _ _ u x (by simpa [branchScrollValue] using hZero i hi)
      (by simpa [branchScrollValue] using hZero j hj) (fun h => hij.ne (hDistinct h))
    exact ⟨0, 1, by simpa [branchScrollGradThird, sub_ne_zero] using Ne.symm h⟩
  · intro i hi j hj l hl hij hjl
    have h := branchScrollActive_three (a := a) (da := da) u x 1 (Or.inr (Or.inr one_ne_zero))
      hZero hRate hi hj hl hij hjl
    have hRows (q : Fin 3) : branchScrollValue a u x 1 (![i, j, l] q) = 0 := by
      fin_cases q
      · exact hZero i hi
      · exact hZero j hj
      · exact hZero l hl
    rw [← branchScrollTripleJacobian_third _ _ _ _ _ _ _ hRows] at h
    convert h using 1
    exact (Matrix.det_fin_three (fun q j' : Fin 3 => branchScrollGradThird a da x
      (![i, j, l] q) j')).trans (by
        simp [branchScrollGradThird, branchFiberDet, branchScrollF, branchScrollG] <;> ring)

end Uniruledness.AbelianCover
