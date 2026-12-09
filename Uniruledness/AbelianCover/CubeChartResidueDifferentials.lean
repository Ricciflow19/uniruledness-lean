import Uniruledness.AbelianCover.CubeChartCotangent

/-!
# Character residues in the cotangent module of the cubic chart
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable (R : Type*) [CommRing R]

def cubeChartCharacterMonomial (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) :
    CubeChartRing R :=
  ∏ i ∈ B, (MvPolynomial.X i) ^ (a i : ℕ)

private def characterMonomialAway (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (j : Fin 3) :
    CubeChartRing R :=
  ∏ i ∈ B.erase j, (MvPolynomial.X i) ^ (a i : ℕ)

private theorem characterMonomial_eq_away_mul (B : Finset (Fin 3)) (a : Fin 3 → Fin 3)
    {j : Fin 3} (hj : j ∈ B) :
    cubeChartCharacterMonomial R B a =
      characterMonomialAway R B a j * (MvPolynomial.X j) ^ (a j : ℕ) :=
  (Finset.prod_erase_mul _ _ hj).symm

theorem cubeChartCoordinate_D (B : Finset (Fin 3)) (j : Fin 3) :
    D R (CubeChartRing R) (cubeChartCoordinate R B j) =
      (if j ∈ B then 3 * (MvPolynomial.X j : CubeChartRing R) ^ 2 else 1) •
        D R (CubeChartRing R) (MvPolynomial.X j) := by
  by_cases hj : j ∈ B
  · simp only [cubeChartCoordinate, if_pos hj, Derivation.leibniz_pow,
      ← Nat.cast_smul_eq_nsmul (CubeChartRing R), Nat.cast_ofNat, smul_smul]
  · simp [cubeChartCoordinate, hj]

/-- A regular differential with the prescribed cubic residues. In a branch
direction the differential itself contributes one to the residue, so the
coefficient exponent is shifted by one modulo three. -/
def cubeChartResidueDifferential (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (j : Fin 3) :
    Ω[CubeChartRing R⁄R] :=
  (characterMonomialAway R B a j * (MvPolynomial.X j) ^
    (if j ∈ B then if a j = 0 then 2 else (a j : ℕ) - 1 else 0)) •
      D R (CubeChartRing R) (MvPolynomial.X j)

set_option backward.isDefEq.respectTransparency false in
/-- The character monomial times the pullback of a coordinate differential
is the residue differential, multiplied by three in a branch direction and
by the branch equation exactly when the corresponding residue is nonzero. -/
theorem cubeChartResidueDifferential_mul (B : Finset (Fin 3)) (a : Fin 3 → Fin 3) (j : Fin 3) :
    ((if j ∈ B then 3 else 1) *
        (if j ∈ B ∧ a j ≠ 0 then cubeChartCoordinate R B j else 1)) •
      cubeChartResidueDifferential R B a j =
    cubeChartCharacterMonomial R B a • D R (CubeChartRing R) (cubeChartCoordinate R B j) := by
  rw [cubeChartCoordinate_D]
  by_cases hj : j ∈ B
  · rw [characterMonomial_eq_away_mul R B a hj]
    by_cases ha : a j = 0
    · simp [cubeChartResidueDifferential, hj, ha, smul_smul, mul_comm, mul_left_comm]
    · have hpos : 0 < (a j : ℕ) := Nat.pos_of_ne_zero (fun h => ha (Fin.ext h))
      have hexp : 3 + ((a j : ℕ) - 1) = (a j : ℕ) + 2 := by omega
      let w : CubeChartRing R := MvPolynomial.X j
      have hpowers : w ^ 3 * w ^ ((a j : ℕ) - 1) = w ^ (a j : ℕ) * w ^ 2 := by
        rw [← pow_add, ← pow_add, hexp]
      simp only [hj, ha, true_and, not_false_eq_true, if_true, if_false,
        cubeChartResidueDifferential, cubeChartCoordinate, smul_smul]
      congr 1
      change (3 * w ^ 3) * (characterMonomialAway R B a j * w ^ ((a j : ℕ) - 1)) =
        (characterMonomialAway R B a j * w ^ (a j : ℕ)) * (3 * w ^ 2)
      calc
        _ = (3 * characterMonomialAway R B a j) * (w ^ 3 * w ^ ((a j : ℕ) - 1)) := by ring
        _ = _ := by rw [hpowers]; ring
  · simp [cubeChartResidueDifferential, cubeChartCharacterMonomial, characterMonomialAway,
      hj, Finset.erase_eq_of_notMem hj]

end

end Uniruledness.AbelianCover
