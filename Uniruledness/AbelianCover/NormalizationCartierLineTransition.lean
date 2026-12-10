import Uniruledness.AbelianCover.NormalizationCartierPullback
import Uniruledness.AbelianCover.NormalizationFaceRationalCoefficient
import Uniruledness.AbelianCover.SchemeLineFrameRestrictChart
import Uniruledness.AbelianCover.ToricLineFrameSectionTransitions
import Uniruledness.AppendixA.ToricSectionWeilDivisors

/-!
# The pulled-back Cartier class and the pulled-back line frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance transitionBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance transitionMaximalImmersion (i : MaximalChart) : IsOpenImmersion (maximalChartInclusion K i) :=
  maximalChartInclusion_isOpenImmersion K i
local instance transitionFaceImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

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

private abbrev chartOpen (i : MaximalChart) : (X K).Opens := maximalChartInclusion K i ''ᵁ ⊤

/-- The pulled-back line module is framed on each preimage of a maximal toric chart. -/
def normalizationToricLineFrameAtChart (c : ToricUnitCocycle K) (i : MaximalChart) :
    SchemeLineFrame ((Scheme.Modules.pullback (p K L)).obj (cocycleGluedModule K c))
      (p K L ⁻¹ᵁ chartOpen K i) :=
  schemeLineFramePullback (p K L) (cocycleGluedModule K c) (chartOpen K i)
    (schemeLineTrivializationOfSubopen _ (maximalChartInclusion K i)
      (cocycleGluedModuleChartFrames K c i) _
      (le_of_eq (maximalChartInclusion K i).image_top_eq_opensRange))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The regular transition of the pulled-back line frames represents
the ratio of the pulled-back rational Cartier equations on each affine overlap. -/
theorem normalizationCartierPullback_matches_lineFrame (U : (X K).Opens) [Nonempty U] (hU : IsAffineOpen U)
    (c : ToricUnitCocycle K) (i j : MaximalChart)
    (T : (X K).Opens) [Nonempty T] (hT : IsAffineOpen T)
    (hS : T ≤ toricFaceInclusion K (overlapFace i j) ''ᵁ ⊤)
    (hi : T ≤ chartOpen K i) (hj : T ≤ chartOpen K j) :
    let V := p K L ⁻¹ᵁ T
    letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) L T
    let M := (Scheme.Modules.pullback (p K L)).obj (cocycleGluedModule K c)
    let a : Γ(Z K L, V) := normalizationFaceCoefficient K L (overlapFace i j) T hS (c.unit i j)
    let D := normalizationCartierPullback (X K) L U hU (toricCocycleCartierEquations K c)
    moduleSectionRestriction M ((p K L).preimage_mono hj) (normalizationToricLineFrameAtChart K L c j).sectionValue =
      a • moduleSectionRestriction M ((p K L).preimage_mono hi) (normalizationToricLineFrameAtChart K L c i).sectionValue ∧
    (Z K L).germToFunctionField V a = (D.equation i : (Z K L).functionField) / (D.equation j : (Z K L).functionField) := by
  let f := p K L
  let V := f ⁻¹ᵁ T
  letI : Nonempty V := fieldNormalization_preimage_nonempty (X K) L T
  let B := cocycleGluedModule K c
  let M := (Scheme.Modules.pullback f).obj B
  let s := overlapFace i j
  let a : Γ(Z K L, V) := normalizationFaceCoefficient K L s T hS (c.unit i j)
  let E (k : MaximalChart) := normalizationToricLineFrameAtChart K L c k
  have hE (k : MaximalChart) : (E k).sectionValue = moduleSectionRestriction M
      (f.preimage_mono (le_of_eq (maximalChartInclusion K k).image_top_eq_opensRange))
      (schemeModuleSectionPullback f B (toricCocycleLineFrame K c k).sectionValue) :=
    schemeLineTrivializationOfSubopen_pullback_sectionValue B (maximalChartInclusion K k) f
      (cocycleGluedModuleChartFrames K c k) (chartOpen K k)
      (le_of_eq (maximalChartInclusion K k).image_top_eq_opensRange)
  have hO : (toricFaceInclusion K s).opensRange =
      (maximalChartInclusion K i).opensRange ⊓ (maximalChartInclusion K j).opensRange :=
    toricFaceInclusion_opensRange_intersection K (maximalFace i) (maximalFace j)
  refine ⟨?_, normalizationCartierPullback_equationRatio K L U hU c i j T hT hS⟩
  change moduleSectionRestriction M (f.preimage_mono hj) (E j).sectionValue =
    a • moduleSectionRestriction M (f.preimage_mono hi) (E i).sectionValue
  rw [hE, hE, moduleSectionRestriction_comp, moduleSectionRestriction_comp]
  exact toricCocycleLineFrame_pullback_transition K f c i j T hS (hO.le.trans inf_le_left) (hO.le.trans inf_le_right)

end

end Uniruledness.AbelianCover
