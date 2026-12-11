import Mathlib.Tactic.FinCases
import Uniruledness.AbelianCover.ExteriorDiagonalWedgeTrace

/-!
# Off-diagonal components do not contribute to the top wedge
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

noncomputable section

variable {I M : Type*} [DecidableEq I] [AddCommGroup M] [Module ℝ M]

private theorem left_mul_add_pow_of_commute {A : Type*} [Ring A] {z u v : A}
    (hz : z * u = 0) (h : Commute u v) (n : ℕ) : z * (u + v) ^ n = z * v ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ (u + v), ← mul_assoc, ih, mul_add, pow_succ v, ← mul_assoc]
      have hZero : (z * v ^ n) * u = 0 := by
        rw [mul_assoc, ← (h.pow_right n).eq, ← mul_assoc, hz, zero_mul]
      rw [hZero, zero_add]

private theorem exteriorPair_repeat_left (e : Fin 2 → M) (a : Fin 2) (b : M) :
    exteriorCovectorPair (e a) b * exteriorCovectorPair (e 0) (e 1) = 0 := by
  unfold exteriorCovectorPair
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro h
  fin_cases a
  · exact (by decide : (0 : Fin (2 + 2)) ≠ 2) (h rfl)
  · exact (by decide : (0 : Fin (2 + 2)) ≠ 3) (h rfl)

private theorem exteriorPair_repeat_right (e : Fin 2 → M) (a : M) (b : Fin 2) :
    exteriorCovectorPair a (e b) * exteriorCovectorPair (e 0) (e 1) = 0 := by
  unfold exteriorCovectorPair
  rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
  apply ExteriorAlgebra.ιMulti_eq_zero_of_not_inj
  intro h
  fin_cases b
  · exact (by decide : (1 : Fin (2 + 2)) ≠ 2) (h rfl)
  · exact (by decide : (1 : Fin (2 + 2)) ≠ 3) (h rfl)

/-- An off-diagonal pair already occupies a covector in two different
planes. In the mixed top wedge it therefore contributes zero. -/
theorem exteriorOffDiagonal_wedge_top_eq_zero
    (s : Finset I) (e : I → Fin 2 → M) (w : I → ℝ)
    {i j : I} (hi : i ∈ s) (hj : j ∈ s) (hij : i ≠ j) (a b : Fin 2) :
    exteriorCovectorPair (e i a) (e j b) *
      (∑ k ∈ s, algebraMap ℝ (ExteriorAlgebra ℝ M) (w k) * exteriorCovectorPair (e k 0) (e k 1)) ^
        (s.card - 1) = 0 := by
  let v (k : I) := exteriorCovectorPair (e k 0) (e k 1)
  let F (k : I) := algebraMap ℝ (ExteriorAlgebra ℝ M) (w k) * v k
  let z := exteriorCovectorPair (e i a) (e j b)
  let t := (s.erase i).erase j
  have hj' : j ∈ s.erase i := Finset.mem_erase.mpr ⟨hij.symm, hj⟩
  have ht : t.card + 1 = s.card - 1 := by
    have h := Finset.card_pos.mpr (Finset.nonempty_of_mem hj')
    dsimp only [t]
    rw [Finset.card_erase_of_mem hj', Finset.card_erase_of_mem hi] at *
    omega
  have hF (u v' : I) : Commute (F u) (F v') := by
    have hV : Commute (v u) (v v') := exteriorCovectorPair_commute _ _ _ _
    have hA : Commute (algebraMap ℝ (ExteriorAlgebra ℝ M) (w u)) (F v') := Algebra.commutes _ _
    have hScalar : Commute (algebraMap ℝ (ExteriorAlgebra ℝ M) (w v')) (v u) :=
      Algebra.commutes (w v') _
    have hB : Commute (v u) (F v') := hScalar.symm.mul_right hV
    exact hA.mul_left hB
  have hZi : z * F i = 0 := by
    change z * (algebraMap ℝ (ExteriorAlgebra ℝ M) (w i) * v i) = _
    rw [← mul_assoc, ← Algebra.commutes (w i) z, mul_assoc,
      show z * v i = 0 from exteriorPair_repeat_left (e i) a (e j b), mul_zero]
  have hZj : z * F j = 0 := by
    change z * (algebraMap ℝ (ExteriorAlgebra ℝ M) (w j) * v j) = _
    rw [← mul_assoc, ← Algebra.commutes (w j) z, mul_assoc,
      show z * v j = 0 from exteriorPair_repeat_right (e j) (e i a) b, mul_zero]
  have hAnn : z * (F i + F j) = 0 := by rw [mul_add, hZi, hZj, zero_add]
  have hComm : Commute (F i + F j) (∑ k ∈ t, F k) :=
    Commute.sum_right t F _ (fun k _ => (hF i k).add_left (hF j k))
  have hPow : (∑ k ∈ t, F k) ^ (s.card - 1) = 0 := by
    rw [← ht]
    exact exteriorDiagonalWedge_pow_card_succ_eq_zero t (fun i => e i 0) (fun i => e i 1) w
  have hSum : (∑ k ∈ s, F k) = (F i + F j) + ∑ k ∈ t, F k := by
    calc
      _ = (∑ k ∈ s.erase i, F k) + F i := (Finset.sum_erase_add s F hi).symm
      _ = ((∑ k ∈ t, F k) + F j) + F i :=
        congrArg (fun x => x + F i) (Finset.sum_erase_add (s.erase i) F hj').symm
      _ = _ := by abel
  change z * (∑ k ∈ s, F k) ^ (s.card - 1) = 0
  rw [hSum, left_mul_add_pow_of_commute hAnn hComm, hPow, mul_zero]

end

end Uniruledness.AbelianCover
