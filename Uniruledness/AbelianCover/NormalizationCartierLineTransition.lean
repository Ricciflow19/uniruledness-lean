import Uniruledness.AbelianCover.NormalizationCartierPullback
import Uniruledness.AbelianCover.NormalizationFaceRationalCoefficient
import Uniruledness.AbelianCover.ToricLineFrameSectionTransitions
import Uniruledness.AppendixA.ToricSectionWeilDivisors

/-!
# The pulled-back Cartier class and the pulled-back line frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

local instance transitionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

private abbrev X := toricScheme K
private abbrev F := (X K).functionField

variable (L : Type u) [Field L] [Algebra (F K) L] [FiniteDimensional (F K) L]

private abbrev Z := fieldNormalization (X K) L
private abbrev p := fieldNormalizationMap (X K) L

set_option maxRecDepth 2048 in
set_option maxHeartbeats 10000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The ratio of the pulled-back rational Cartier equations is the
rational value of the very same regular coefficient that changes line frames. -/
theorem normalizationCartierPullback_equationRatio (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U)
    (c : ToricUnitCocycle K) (i j : MaximalChart)
    (T : (X K).Opens) [Nonempty T] (hT : IsAffineOpen T)
    (hS : T ≤ toricFaceInclusion K (overlapFace i j) ''ᵁ ⊤) :
    let V := p K L ⁻¹ᵁ T
    letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) L T
    let D := normalizationCartierPullback (X K) L U hU (toricCocycleCartierEquations K c)
    (Z K L).germToFunctionField V (normalizationFaceCoefficient K L (overlapFace i j) T hS (c.unit i j)) =
      (D.equation i : (Z K L).functionField) / (D.equation j : (Z K L).functionField) := by
  let V := p K L ⁻¹ᵁ T
  letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) L T
  let D := normalizationCartierPullback (X K) L U hU (toricCocycleCartierEquations K c)
  let e := fieldNormalizationFunctionFieldEquiv (X K) L U hU
  let a := normalizationFaceCoefficient K L (overlapFace i j) T hS (c.unit i j)
  change (Z K L).germToFunctionField V a = (D.equation i : (Z K L).functionField) / (D.equation j : (Z K L).functionField)
  apply e.injective
  have he : e = fieldNormalizationFunctionFieldEquiv (X K) L T hT :=
    fieldNormalizationFunctionFieldEquiv_eq (X K) L U T hU hT
  have hA : e ((Z K L).germToFunctionField V a) =
      algebraMap (F K) L (branchLogFaceFieldMap K (overlapFace i j) (c.unit i j)) := by
    rw [he, fieldNormalizationFunctionFieldEquiv_germ (X K) L T hT]
    exact normalizationFaceCoefficient_toField K L (overlapFace i j) T hS (c.unit i j)
  have hC (k : MaximalChart) : e (D.equation k : (Z K L).functionField) =
      algebraMap (F K) L (toricFunctionFieldTransition K c k 0) := by
    change e (e.symm (algebraMap (F K) L (toricFunctionFieldTransition K c k 0))) = _
    exact e.apply_symm_apply _
  have hRatio : toricFunctionFieldTransition K c i j =
      toricFunctionFieldTransition K c i 0 / toricFunctionFieldTransition K c j 0 :=
    eq_div_of_mul_eq' (toricFunctionFieldTransition_cocycle K c i j 0)
  rw [hA, map_div₀, hC, hC]
  change algebraMap (F K) L ((toricFunctionFieldTransition K c i j : (F K)ˣ) : F K) = _
  rw [hRatio, Units.val_div_eq_div_val, map_div₀]

end

end Uniruledness.AbelianCover
