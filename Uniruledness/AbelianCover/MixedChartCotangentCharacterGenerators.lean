import Uniruledness.AbelianCover.CubicRootCoordinateCharacters
import Uniruledness.AbelianCover.MixedChartCotangentDeckCoordinates

/-!
# Character generators of the mixed affine cotangent modules
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- The character of the coefficient of a mixed coordinate differential. -/
def mixedCotangentCoefficientCharacter (J : Finset (Fin 3)) (c : CoverCharacter) (j : Fin 3) :
    CoverCharacter :=
  if j ∈ J then c - branchCoordinateCharacter j else c

private def cubeCoordinateWeight {ξ : K} (i j : Fin 3) : K := if j = i then ξ else 1

private theorem cubeCoordinateWeight_cube {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (i j : Fin 3) :
    (cubeCoordinateWeight (ξ := ξ) i j) ^ 3 = 1 := by
  unfold cubeCoordinateWeight
  split
  · exact hξ.pow_eq_one
  · exact one_pow 3

set_option backward.isDefEq.respectTransparency false in
private theorem mixedChartRootScale_coordinateGenerator (a : Fin 3 → A) {ξ : K}
    (hξ : IsPrimitiveRoot ξ 3) (i : Fin 3) :
    mixedChartRootScale a (cubeCoordinateWeight (ξ := ξ) i) (cubeCoordinateWeight_cube hξ i) =
      (cubicRootCoordinateScale a hξ i).restrictScalars K := by
  have he : algebraMap K A ∘ cubeCoordinateWeight (ξ := ξ) i =
      fun j => if j = i then algebraMap K A ξ else 1 := by
    funext j
    by_cases hj : j = i <;> simp [cubeCoordinateWeight, hj]
  have hScale {p q : Fin 3 → A} (hp : ∀ j, p j ^ 3 = 1) (hq : ∀ j, q j ^ 3 = 1)
      (h : p = q) : cubicRootScale a p hp = cubicRootScale a q hq := by
    subst q
    rfl
  unfold mixedChartRootScale cubicRootCoordinateScale
  exact congrArg (AlgHom.restrictScalars K) (hScale _ _ he)

private theorem cubeCoordinatePower_add {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (x y : ZMod 3) :
    ξ ^ (x + y).val = ξ ^ x.val * ξ ^ y.val := by
  rw [ZMod.val_add, ← pow_add]
  exact pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hξ.pow_eq_one

set_option backward.isDefEq.respectTransparency false in
private theorem mixedCotangentCoefficientWeight_mul (a : Fin 3 → A) (J : Finset (Fin 3))
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3) (c : CoverCharacter) (i j : Fin 3) :
    algebraMap K (CubicRootAlgebra a) (ξ ^ (mixedCotangentCoefficientCharacter J c j i).val) *
      (if j ∈ J then algebraMap K (CubicRootAlgebra a) (cubeCoordinateWeight (ξ := ξ) i j) else 1) =
        algebraMap K (CubicRootAlgebra a) (ξ ^ (c i).val) := by
  by_cases hj : j ∈ J
  · have hWeight : cubeCoordinateWeight (ξ := ξ) i j = ξ ^ (branchCoordinateCharacter j i).val := by
      by_cases hji : j = i
      · subst j
        simp [cubeCoordinateWeight, branchCoordinateCharacter, show (1 : ZMod 3).val = 1 by decide]
      · simp [cubeCoordinateWeight, branchCoordinateCharacter, Pi.single_eq_of_ne (Ne.symm hji), hji]
    rw [mixedCotangentCoefficientCharacter, if_pos hj, if_pos hj, hWeight, ← map_mul, ← cubeCoordinatePower_add hξ]
    change algebraMap K (CubicRootAlgebra a) (ξ ^ (c i - branchCoordinateCharacter j i +
      branchCoordinateCharacter j i).val) = _
    rw [sub_add_cancel]
  · simp [mixedCotangentCoefficientCharacter, hj]

variable [IsDomain A]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- A mixed-coordinate differential belongs to a character precisely
when its coefficient in every direction is a multiple of the root
monomial with the shifted character. -/
theorem mixedChartCotangentCharacter_iff (a r : Fin 3 → A) (J : Finset (Fin 3))
    {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (b : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K])
    (hb : ∀ j, b j = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J j))
    (c : CoverCharacter) (x : Ω[CubicRootAlgebra a⁄K]) :
    (∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale a hξ i).restrictScalars K) x =
      algebraMap K (CubicRootAlgebra a) (ξ ^ (c i).val) • x) ↔
      ∀ j, ∃ u : A, b.repr x j = u • cubicRootMonomialBasis a (mixedCotangentCoefficientCharacter J c j) := by
  let P := CubicRootAlgebra a
  let w (i j : Fin 3) : P :=
    if j ∈ J then algebraMap K P (cubeCoordinateWeight (ξ := ξ) i j) else 1
  have hξUnit : IsUnit ξ := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    have h₃ := hξ.pow_eq_one
    rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at h₃
    exact zero_ne_one h₃
  have hUnit (i j : Fin 3) : IsUnit (w i j) := by
    by_cases h : j ∈ J
    · dsimp only [w]
      rw [if_pos h]
      apply IsUnit.map
      by_cases he : j = i
      · simpa [cubeCoordinateWeight, he] using hξUnit
      · simp [cubeCoordinateWeight, he]
    · simp [w, h]
  have hCond (i : Fin 3) :
      cotangentOfAlgHom ((cubicRootCoordinateScale a hξ i).restrictScalars K) x =
        algebraMap K P (ξ ^ (c i).val) • x ↔
      ∀ j, cubicRootCoordinateScale a hξ i (b.repr x j) * w i j =
        algebraMap K P (ξ ^ (c i).val) * b.repr x j := by
    have he := mixedChartCotangentDeck_eigen_iff a r J (cubeCoordinateWeight (ξ := ξ) i)
      (cubeCoordinateWeight_cube hξ i) b hb x (algebraMap K P (ξ ^ (c i).val))
    rw [mixedChartRootScale_coordinateGenerator a hξ i] at he
    exact he
  have hCoeff (i j : Fin 3) :
      cubicRootCoordinateScale a hξ i (b.repr x j) * w i j =
          algebraMap K P (ξ ^ (c i).val) * b.repr x j ↔
        cubicRootCoordinateScale a hξ i (b.repr x j) =
          algebraMap K A (ξ ^ (mixedCotangentCoefficientCharacter J c j i).val) • b.repr x j := by
    have hs : algebraMap K A (ξ ^ (mixedCotangentCoefficientCharacter J c j i).val) • b.repr x j =
        algebraMap K P (ξ ^ (mixedCotangentCoefficientCharacter J c j i).val) * b.repr x j := by
      rw [← IsScalarTower.algebraMap_smul P (algebraMap K A (ξ ^ (mixedCotangentCoefficientCharacter J c j i).val)),
        ← IsScalarTower.algebraMap_apply K A P, smul_eq_mul]
    rw [hs, ← mixedCotangentCoefficientWeight_mul a J hξ c i j]
    rw [mul_right_comm _ (w i j)]
    exact ⟨(hUnit i j).mul_right_cancel, fun h => congrArg (fun y : P => y * w i j) h⟩
  constructor
  · intro hx j
    apply (cubicRootCoordinateScale_eigenspace a hξ _ _).mp
    intro i
    exact (hCoeff i j).mp ((hCond i).mp (hx i) j)
  · intro hc i
    apply (hCond i).mpr
    intro j
    exact (hCoeff i j).mpr ((cubicRootCoordinateScale_eigenspace a hξ _ _).mpr (hc j) i)

end

end Uniruledness.AbelianCover
