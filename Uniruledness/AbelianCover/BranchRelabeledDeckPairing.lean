import Uniruledness.AbelianCover.BranchRelabeling

/-!
# Dual deck coordinates when the denominator branch is changed
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

/-- Extend the original deck coordinates by assigning weight zero to
the denominator branch. -/
def deckBranchWeight (g : CoverCharacter) : Fin 4 → ZMod 3 := Fin.lastCases 0 g

/-- The new cubic root ratios see the differences of the two root
weights of their numerator and denominator. -/
def branchDeckRelabel (π : Equiv.Perm (Fin 4)) (g : CoverCharacter) : CoverCharacter :=
  fun i => deckBranchWeight g (π i.castSucc) - deckBranchWeight g (π 3)

set_option maxHeartbeats 1000000 in
/-- Transporting both a character and its deck weights preserves their
pairing, for every choice of the denominator branch. -/
theorem branchCharacterRelabel_deckPairing (π : Equiv.Perm (Fin 4)) (a g : CoverCharacter) :
    (∑ i, branchCharacterRelabel π a i * branchDeckRelabel π g i) = ∑ i, a i * g i := by
  let r := branchValue a
  let w := deckBranchWeight g
  have hSum : (∑ b : Fin 4, r (π b)) = 0 :=
    (Fintype.sum_equiv π (fun b => r (π b)) r (fun _ => rfl)).trans (characterResidueEquiv a).property
  have hLast : (∑ i : Fin 3, r (π i.castSucc)) = -r (π 3) := by
    rw [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) by decide] at hSum
    exact eq_neg_of_add_eq_zero_left hSum
  have hRelabel (i : Fin 3) : branchCharacterRelabel π a i = r (π i.castSucc) :=
    (branchValue_castSucc (branchCharacterRelabel π a) i).symm.trans (branchValue_relabel π a i.castSucc)
  calc
    _ = ∑ i : Fin 3, r (π i.castSucc) * (w (π i.castSucc) - w (π 3)) := by
      simp only [hRelabel, branchDeckRelabel, w]
    _ = (∑ i : Fin 3, r (π i.castSucc) * w (π i.castSucc)) + r (π 3) * w (π 3) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hLast, neg_mul, sub_neg_eq_add]
    _ = ∑ b : Fin 4, r (π b) * w (π b) :=
      (Fin.sum_univ_castSucc (fun b : Fin 4 => r (π b) * w (π b))).symm
    _ = ∑ b : Fin 4, r b * w b := Fintype.sum_equiv π _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fin.sum_univ_castSucc]
      have hZero : w (3 : Fin 4) = 0 := by
        have he : deckBranchWeight g (Fin.last 3) = (0 : ZMod 3) := by
          first | rfl | simp only [deckBranchWeight, Fin.lastCases_last]
        simpa only [show Fin.last 3 = (3 : Fin 4) by decide] using he
      rw [show Fin.last 3 = (3 : Fin 4) by decide, hZero, mul_zero, add_zero]
      simp [r, w, deckBranchWeight, branchValue_castSucc]

end Uniruledness.AbelianCover
