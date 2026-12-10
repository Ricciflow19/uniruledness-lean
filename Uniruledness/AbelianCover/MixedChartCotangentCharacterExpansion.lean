import Uniruledness.AbelianCover.MixedChartCotangentCharacterGenerators
import Uniruledness.AbelianCover.MixedChartResidueDifferentials

/-!
# Expanding a mixed-chart eigenform in the branch residue generators
-/

namespace Uniruledness.AbelianCover

open KaehlerDifferential
open scoped BigOperators

noncomputable section

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

private def cubicCharacterExponent (c : CoverCharacter) (i : Fin 3) : Fin 3 :=
  ⟨(c i).val, ZMod.val_lt _⟩

private theorem cubicCharacterExponent_eq_zero (c : CoverCharacter) (i : Fin 3) :
    cubicCharacterExponent c i = 0 ↔ c i = 0 := by
  constructor
  · intro h
    apply ZMod.val_injective
    exact congrArg Fin.val h
  · intro h
    apply Fin.ext
    exact congrArg ZMod.val h

private theorem zmodThree_val_sub_one (a : ZMod 3) :
    (a - 1).val = if a = 0 then 2 else a.val - 1 :=
  (by decide : ∀ a : ZMod 3, (a - 1).val = if a = 0 then 2 else a.val - 1) a

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The branch-residue form is the mixed coordinate differential times
the monomial dictated by its shifted character. -/
theorem mixedChartCharacterDifferential_eq_basisTerm
    (a r : Fin 3 → A) (J : Finset (Fin 3)) (c : CoverCharacter) (i : Fin 3) :
    mixedChartCharacterDifferential (K := K) a r J (cubicCharacterExponent c) i =
      cubicRootMonomialBasis a (mixedCotangentCoefficientCharacter J c i) •
        D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i) := by
  by_cases hi : i ∈ J
  · rw [mixedCotangentCoefficientCharacter, if_pos hi, mixedChartAffineCoordinates, if_pos hi,
      cubicRootMonomialBasis_apply, mixedChartCharacterDifferential, if_pos hi]
    congr 1
    have hAway :
        (∏ j ∈ Finset.univ.erase i, cubicRoot a j ^ ((c - branchCoordinateCharacter i) j).val) =
          ∏ j ∈ Finset.univ.erase i, cubicRoot a j ^ (c j).val := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [branchCoordinateCharacter, Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
    have hLast : ((c - branchCoordinateCharacter i) i).val =
        if cubicCharacterExponent c i = 0 then 2 else (c i).val - 1 := by
      change (c i - branchCoordinateCharacter i i).val = _
      rw [show branchCoordinateCharacter i i = 1 by simp [branchCoordinateCharacter],
        zmodThree_val_sub_one]
      by_cases hz : c i = 0
      · rw [if_pos hz, if_pos ((cubicCharacterExponent_eq_zero c i).mpr hz)]
      · rw [if_neg hz, if_neg (fun h => hz ((cubicCharacterExponent_eq_zero c i).mp h))]
    rw [← Finset.prod_erase_mul _ (fun j => cubicRoot a j ^ ((c - branchCoordinateCharacter i) j).val)
      (Finset.mem_univ i), hAway, hLast]
    rfl
  · simp only [mixedCotangentCoefficientCharacter, if_neg hi, mixedChartAffineCoordinates,
      mixedChartCharacterDifferential, cubicRootMonomialBasis_apply, mixedChartCharacterMonomial]
    rfl

variable [IsDomain A]

set_option maxHeartbeats 5800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every regular mixed-chart form of one character is a
coordinate combination of the three branch-residue forms. -/
theorem mixedChartCotangentCharacter_exists_expansion
    (a r : Fin 3 → A) (J : Finset (Fin 3)) {ξ : K} (hξ : IsPrimitiveRoot ξ 3)
    (b : Module.Basis (Fin 3) (CubicRootAlgebra a) Ω[CubicRootAlgebra a⁄K])
    (hb : ∀ i, b i = D K (CubicRootAlgebra a) (mixedChartAffineCoordinates A a r J i))
    (c : CoverCharacter) (x : Ω[CubicRootAlgebra a⁄K])
    (hx : ∀ i, cotangentOfAlgHom ((cubicRootCoordinateScale a hξ i).restrictScalars K) x =
      algebraMap K (CubicRootAlgebra a) (ξ ^ (c i).val) • x) :
    ∃ t : Fin 3 → A,
      x = ∑ i, t i • mixedChartCharacterDifferential (K := K) a r J (cubicCharacterExponent c) i := by
  let P := CubicRootAlgebra a
  choose t ht using (mixedChartCotangentCharacter_iff a r J hξ b hb c x).mp hx
  refine ⟨t, (b.sum_repr x).symm.trans ?_⟩
  apply Finset.sum_congr rfl
  intro i _
  rw [mixedChartCharacterDifferential_eq_basisTerm, ← hb i, ht i,
    ← IsScalarTower.algebraMap_smul P (t i) (cubicRootMonomialBasis a _), smul_eq_mul, mul_smul,
    IsScalarTower.algebraMap_smul P]

end

end Uniruledness.AbelianCover
