import Uniruledness.AbelianCover.SchemeLineDerivedChernIndependence
import Uniruledness.AbelianCover.WallChernClassDegree

/-!
# The wall degree trace on any finite affine framing cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

universe u

noncomputable section

local instance wallChernAnyCoverHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [Field K] (w : WallIndex)
variable (f : wallCurve K w ⟶ Spec (CommRingCat.of K)) (hf : f = wallStructureMap K w)

/-- View the wall trace using a ground map identified with its
geometric structure map. -/
def wallDerivedCotangentTraceOfGround :
    letI := schemeModuleGroundLinear K f
    moduleHOne (schemeRelativeCotangentSheaf K f) →ₗ[K] K := by
  subst f
  exact wallDerivedCotangentTrace K w

set_option maxHeartbeats 6300000 in
set_option backward.isDefEq.respectTransparency false in
/-- Any affine framing cover of a wall line gives the same degree
trace as its two standard polynomial charts. -/
theorem wallDerivedCotangentTraceOfGround_chernClass
    {I : Type} [DecidableEq I] [Fintype I] (M : (wallCurve K w).Modules)
    (U : I → (wallCurve K w).Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)
    (E : ∀ i, SchemeLineFrame M (U i)) (D : WallAffineFrames K M) :
    wallDerivedCotangentTraceOfGround K w f hf (schemeLineFrameDerivedChernClass K f M U hA hU E) =
      (wallLineBundleDegree K D : K) := by
  subst f
  let f := wallStructureMap K w
  letI : IsSeparated f := wallStructureMap_separated K w
  let V := wallAffineCechOpen K w
  let hV := wallAffineCechOpen_iSup K w
  let hB := isAffineOpen_finsetInf_of_separated f V (wallAffineCechOpen_isAffine K w)
  rw [schemeLineFrameDerivedChernClass_eq_of_covers K f M U V hA hB hU hV E (wallAffineCechLineFrames K D)]
  exact wallDerivedCotangentChernClass_degree K D

end

end Uniruledness.AbelianCover
