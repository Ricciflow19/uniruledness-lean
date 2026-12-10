import Uniruledness.AbelianCover.ExplicitToricKummerAction

/-!
# Deck eigenvalues of the generic character bases
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry Uniruledness.AppendixA
open scoped BigOperators

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance genericDeckBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The field automorphism specified by deck coordinates acts on the generic
basis of every branch chart by the character pairing. -/
theorem hBranchGenericFiberEquiv_deck_basis (i : MaximalChart)
    {ζ : (toricScheme K).functionField} (hζ : IsPrimitiveRoot ζ 3)
    (g a : CoverCharacter) (r : (toricScheme K).functionField) :
    let F := (toricScheme K).functionField
    let L := KummerField (hBranchRatio K)
    let x := hBranchGenericFiberEquiv K i hζ (branchBasis (hBranchFunctionFieldValue K i) a r)
    ((hBranchKummerGaloisEquiv K hζ).symm g).toMul x =
      algebraMap F L (ζ ^ (∑ j : Fin 3, a j * g j).val) * x := by
  let F := (toricScheme K).functionField
  let f := hBranchRatio K
  let L := KummerField f
  let E := hBranchKummerGaloisEquiv K hζ
  let σ := (E.symm g).toMul
  let s := hBranchFunctionFieldValue K i
  let hf := hBranchRatio_ne_zero K
  let hRoot := exists_kummerField_radicals f hζ hf
  let t := Classical.choose hRoot
  have ht := Classical.choose_spec hRoot
  letI : IsGalois F L := ⟨⟩
  have hCube (j : Fin 3) :
      t j ^ 3 * algebraMap F L (s 3) = algebraMap F L (s j.castSucc) := by
    rw [ht.1, ← map_mul]
    exact congrArg (algebraMap F L)
      ((eq_div_iff (hBranchFunctionFieldValue_ne_zero K i 3)).mp (hBranchRatio_eq_localQuotient K i j))
  have hCoordinates : E (.ofMul σ) = g := E.apply_symm_apply g
  have hMonomial := kummerRadicalGaloisEquiv_monomial hζ hf ht.1
    (IntermediateField.adjoin_eq_top_of_algebra F (Set.range t) ht.2)
    (hBranchRatio_cubeIndependent K) σ a
  change σ (∏ j : Fin 3, t j ^ (a j).val) =
    (algebraMap F L ζ) ^ (∑ j : Fin 3, a j * E (.ofMul σ) j).val * ∏ j : Fin 3, t j ^ (a j).val at hMonomial
  rw [hCoordinates] at hMonomial
  change σ (evaluateBranchRadicals s t hCube (Finsupp.single a r)) =
    algebraMap F L (ζ ^ (∑ j : Fin 3, a j * g j).val) *
      evaluateBranchRadicals s t hCube (Finsupp.single a r)
  rw [evaluateBranchRadicals_single]
  simp only [branchEvaluationMonomial, map_mul, map_pow, hMonomial]
  have hFixed (c : (toricScheme K).functionField) :
      σ (algebraMap (toricScheme K).functionField (KummerField f) c) =
        algebraMap (toricScheme K).functionField (KummerField f) c := σ.commutes c
  rw [hFixed r, hFixed (s 3)]
  ring

end Uniruledness.AbelianCover
