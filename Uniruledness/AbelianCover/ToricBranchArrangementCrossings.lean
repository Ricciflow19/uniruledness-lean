import Uniruledness.AbelianCover.HurwitzCrossingRelations
import Uniruledness.AbelianCover.ToricBranchAffineArrangement

/-!
# The six crossings of the four affine branch lines
-/

namespace Uniruledness.AbelianCover

/-- The original branch labels in increasing order in a fiber far to the left. -/
def toricBranchCrossingInitialOrder : Equiv.Perm (Fin 4) := Equiv.swap 1 2

/-- The adjacent positions exchanged at each successive intersection. -/
def toricBranchCrossingPair (n : ℕ) : Fin 4 × Fin 4 :=
  if h : n < 6 then ![(2, 3), (0, 1), (1, 2), (0, 1), (2, 3), (1, 2)] (⟨n, h⟩ : Fin 6)
  else (0, 0)

def toricBranchCrossingAbscissa : Fin 6 → ℚ := ![-4, -2, -5 / 3, -3 / 2, -1 / 2, 1]

theorem toricBranchCrossingAbscissa_strictMono : StrictMono toricBranchCrossingAbscissa := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [toricBranchCrossingAbscissa]

theorem toricBranchCrossingPair_adjacent (j : Fin 6) :
    (toricBranchCrossingPair j).1.val + 1 = (toricBranchCrossingPair j).2.val := by
  fin_cases j <;> decide

private def crossingLabelPair (j : Fin 6) : Fin 4 × Fin 4 :=
  let perm := crossingPositions toricBranchCrossingPair toricBranchCrossingInitialOrder j
  (perm (toricBranchCrossingPair j).1, perm (toricBranchCrossingPair j).2)

set_option maxHeartbeats 5000000 in
theorem toricBranchCrossingLabelPairs : ∀ j : Fin 6,
    crossingLabelPair j = ![(1, 3), (0, 2), (0, 3), (2, 3), (0, 1), (2, 1)] j := by decide

set_option maxHeartbeats 5000000 in
/-- Each computed crossing parameter is the actual intersection of
the branch lines with its two original labels. -/
theorem toricBranchCrossingAbscissa_eq_collision (j : Fin 6) :
    toricBranchCrossingAbscissa j =
      toricBranchArrangementCollision (crossingLabelPair j).1 (crossingLabelPair j).2 := by
  rw [toricBranchCrossingLabelPairs]
  fin_cases j <;> norm_num [toricBranchCrossingAbscissa, toricBranchArrangementCollision,
    toricBranchArrangementSlope, toricBranchArrangementOffset]

set_option maxHeartbeats 6000000 in
private theorem toricBranchCrossingLabelPairs_cover : ∀ i j : Fin 4, i ≠ j → ∃ n : Fin 6,
    crossingLabelPair n = (i, j) ∨ crossingLabelPair n = (j, i) := by decide

/-- Commutation at the six crossings forces all four original
meridian classes to commute. -/
theorem toricBranchCrossings_original_meridians_commute {G : Type*} [Group G] (g : Fin 4 → G)
    (hLocal : ∀ n : Fin 6,
      Commute (hurwitzLabels toricBranchCrossingPair (g ∘ toricBranchCrossingInitialOrder) n
        (toricBranchCrossingPair n).1)
      (hurwitzLabels toricBranchCrossingPair (g ∘ toricBranchCrossingInitialOrder) n
        (toricBranchCrossingPair n).2)) : ∀ i j, Commute (g i) (g j) := by
  apply hurwitzCrossings_original_labels_commute toricBranchCrossingPair toricBranchCrossingInitialOrder g 6
  · intro n hn hEq
    have h := toricBranchCrossingPair_adjacent (⟨n, hn⟩ : Fin 6)
    change (toricBranchCrossingPair n).1.val + 1 = (toricBranchCrossingPair n).2.val at h
    rw [hEq] at h
    omega
  · intro n hn
    exact hLocal ⟨n, hn⟩
  · intro i j hij
    obtain ⟨n, h | h⟩ := toricBranchCrossingLabelPairs_cover i j hij
    · exact ⟨n.val, n.isLt, .inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩
    · exact ⟨n.val, n.isLt, .inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩⟩

/-- The original labels of the two branches meeting at a crossing. -/
def toricBranchCrossingLabels (j : Fin 6) : Fin 4 × Fin 4 := crossingLabelPair j

theorem toricBranchCrossingLabels_cover (i k : Fin 4) (hik : i ≠ k) :
    ∃ j : Fin 6, toricBranchCrossingLabels j = (i, k) ∨ toricBranchCrossingLabels j = (k, i) :=
  toricBranchCrossingLabelPairs_cover i k hik

/-- Real parameters separating the six crossings. The sixth parameter
is the original transverse fiber at first coordinate zero. -/
def toricBranchCrossingChamberPoint : Fin 7 → ℚ := ![-5, -3, -7 / 4, -19 / 12, -1, 0, 2]

set_option maxHeartbeats 7000000 in
theorem toricBranchCrossingAbscissa_between_chamberPoints (j : Fin 6) :
    toricBranchCrossingChamberPoint j.castSucc < toricBranchCrossingAbscissa j ∧
      toricBranchCrossingAbscissa j < toricBranchCrossingChamberPoint j.succ := by
  fin_cases j <;> norm_num [toricBranchCrossingChamberPoint, toricBranchCrossingAbscissa]

set_option maxRecDepth 3072 in
set_option maxHeartbeats 19000000 in
theorem toricBranchCrossingChamber_contains_collision_iff :
    ∀ (j : Fin 6) (i k : Fin 4), i ≠ k →
      ((toricBranchCrossingChamberPoint j.castSucc ≤ toricBranchArrangementCollision i k ∧
        toricBranchArrangementCollision i k ≤ toricBranchCrossingChamberPoint j.succ) ↔
        toricBranchCrossingLabels j = (i, k) ∨ toricBranchCrossingLabels j = (k, i)) := by
  intro j i k hik
  rw [toricBranchCrossingLabels, toricBranchCrossingLabelPairs]
  fin_cases i <;> fin_cases k <;> norm_num at hik <;> fin_cases j <;>
    norm_num [toricBranchCrossingChamberPoint, toricBranchArrangementCollision,
      toricBranchArrangementSlope, toricBranchArrangementOffset] <;> decide

set_option maxHeartbeats 10000000 in
theorem toricBranchArrangementCollision_symm : ∀ i k : Fin 4,
    toricBranchArrangementCollision i k = toricBranchArrangementCollision k i := by
  intro i k
  fin_cases i <;> fin_cases k <;>
    norm_num [toricBranchArrangementCollision, toricBranchArrangementSlope, toricBranchArrangementOffset]

set_option maxHeartbeats 10000000 in
theorem toricBranchCrossingAbscissa_eq_labeled_collision (j : Fin 6) :
    toricBranchCrossingAbscissa j =
      toricBranchArrangementCollision (toricBranchCrossingLabels j).1 (toricBranchCrossingLabels j).2 :=
  toricBranchCrossingAbscissa_eq_collision j

set_option maxHeartbeats 17000000 in
theorem toricBranchCrossingLabels_distinct : ∀ j : Fin 6,
    (toricBranchCrossingLabels j).1 ≠ (toricBranchCrossingLabels j).2 := by decide

end Uniruledness.AbelianCover
