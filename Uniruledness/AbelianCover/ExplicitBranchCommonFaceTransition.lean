import Uniruledness.AbelianCover.ExplicitBranchCharacterTransitions
import Uniruledness.AbelianCover.ExplicitKummerFiberFrameChange

/-!
# Explicit branch frame changes on arbitrary common faces
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

universe u

variable (K : Type u) [Field K] [CharZero K]

local instance commonFaceBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance commonFaceBranchImmersion (s : FanFace) : IsOpenImmersion (toricFaceInclusion K s) :=
  toricFaceInclusion_isOpenImmersion K s

set_option backward.isDefEq.respectTransparency false in
theorem hBranchFaceSections_transition (i j : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    scaleBranchSections (restrictChartRing K hj ∘ hBranchChartSections K j)
      (divisorTransition K (boundaryDivisor 5) hi hj) =
    restrictChartRing K hi ∘ hBranchChartSections K i := by
  funext b
  apply sectionOnTorus_injective K (boundaryDivisor 5) i s.val
  change sectionOnTorus K (boundaryDivisor 5) i s.val
      ((divisorTransition K (boundaryDivisor 5) hi hj : ChartRing K s.val) *
        restrictChartRing K hj (hBranchOnChart K b j)) =
    sectionOnTorus K (boundaryDivisor 5) i s.val (restrictChartRing K hi (hBranchOnChart K b i))
  rw [sectionOnTorus_transition K (boundaryDivisor 5) hi hj,
    sectionOnTorus_restrict, sectionOnTorus_restrict, hBranchOnChart_torus, hBranchOnChart_torus]

set_option backward.isDefEq.respectTransparency false in
theorem affineFaceFunctionFieldMap_restriction (s t : FanFace) (h : s.val ⊆ t.val) :
    (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom.comp (restrictChartRing K h).toRingHom =
      (affineChartFunctionFieldMap (toricFaceInclusion K t)).hom := by
  let p := CommRingCat.ofHom (restrictChartRing K h).toRingHom
  letI : IsOpenImmersion (Spec.map p) := inferInstanceAs (IsOpenImmersion (fanFaceMap K (show s ≤ t from h)))
  have he : Spec.map p ≫ toricFaceInclusion K t = toricFaceInclusion K s :=
    fanFaceMap_comp_toricFaceInclusion K (show s ≤ t from h)
  exact congrArg CommRingCat.Hom.hom
    (affineChartFunctionFieldMap_restrict (toricFaceInclusion K t) p (toricFaceInclusion K s) he)

set_option backward.isDefEq.respectTransparency false in
/-- The frame unit on any smaller common face has the same value in the
function field as the frame unit on the full overlap. -/
theorem hBranchGenericTransition_face (i j : MaximalChart) (s : FanFace)
    (hi : s.val ⊆ chartFacets i) (hj : s.val ⊆ chartFacets j) :
    Units.map (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom.toMonoidHom
        (divisorTransition K (boundaryDivisor 5) hi hj) = hBranchGenericTransition K i j := by
  let t := overlapFace i j
  let h : s.val ⊆ t.val := Finset.subset_inter hi hj
  let α := (affineChartFunctionFieldMap (toricFaceInclusion K s)).hom
  let β := (affineChartFunctionFieldMap (toricFaceInclusion K t)).hom
  let p := (restrictChartRing K h).toRingHom
  let v := divisorTransition K (boundaryDivisor 5) (Finset.inter_subset_left : t.val ⊆ chartFacets i)
    (Finset.inter_subset_right : t.val ⊆ chartFacets j)
  have hv : Units.map p.toMonoidHom v = divisorTransition K (boundaryDivisor 5) hi hj :=
    divisorTransition_restrict K (boundaryDivisor 5) h Finset.inter_subset_left Finset.inter_subset_right
  change Units.map α.toMonoidHom (divisorTransition K (boundaryDivisor 5) hi hj) =
    Units.map β.toMonoidHom v
  rw [← hv]
  change Units.map (α.comp p).toMonoidHom v = Units.map β.toMonoidHom v
  rw [show α.comp p = β from affineFaceFunctionFieldMap_restriction K s t h]

end Uniruledness.AbelianCover
