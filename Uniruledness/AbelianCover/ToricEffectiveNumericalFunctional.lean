import Uniruledness.AbelianCover.ToricWeilEffectiveCoordinates
import Uniruledness.AbelianCover.ToricDerivedChernWallCoordinates
import Uniruledness.AppendixA.ToricWeilLineBundleComparison

/-!
# The toric effective functional as a combination of wall degrees
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K]

local instance numericalFunctionalBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K
local instance numericalFunctionalBaseNoetherian : IsNoetherian (toricScheme K) := by
  letI := toricScheme_compactSpace K
  letI := toricStructureMap_smooth K
  letI := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  exact AlgebraicGeometry.IsNoetherian.mk

local instance numericalFunctionalHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

/-- The effective-cone functional on a toric line bundle is computed by
degrees on the three invariant coordinate walls. -/
theorem toricWeilEffectiveFunctional_lineBundle_wallDegrees (b : ToricLineBundle K) :
    toricWeilEffectiveFunctional K (toricLineBundleWeilEquiv K (Quotient.mk _ b)) =
      b.wallDegree 0 + 2 * b.wallDegree 9 + b.wallDegree 3 := by
  let c := b.coordinates
  have h : toricLineBundleWeilEquiv K (Quotient.mk _ b) =
      geometricWeilClassEquiv K ![c.x, c.y, c.z] := rfl
  rw [h]
  change (let q := (geometricWeilClassEquiv K).symm (geometricWeilClassEquiv K ![c.x, c.y, c.z])
    q 0 + 2 * q 1 + q 2) = _
  rw [AddEquiv.symm_apply_apply]
  change c.x + 2 * c.y + c.z = _
  rw [show c = ⟨b.wallDegree 0, b.wallDegree 9, b.wallDegree 3⟩ from b.coordinates_eq_wallDegrees]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 8500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The same functional is read from the actual algebraic Chern class
on any finite affine cover trivializing the line bundle. -/
theorem toricWeilEffectiveFunctional_lineBundle_chernClass
    {I : Type} [DecidableEq I] [Fintype I] (U : I → (toricScheme K).Opens)
    (hA : ∀ T : Finset I, T.Nonempty → IsAffineOpen (T.inf U)) (hU : iSup U = ⊤)
    (b : ToricLineBundle K)
    (E : ∀ i, b.toModule.restrict (U i).ι ≅ structureModule (U i).toScheme) :
    letI := schemeModuleGroundLinear K (toricStructureMap K)
    let C := schemeLineFrameDerivedChernClass K (toricStructureMap K) b.toModule U hA hU
      (fun i => schemeLineFrameOfTrivialization _ (U i) (E i))
    (toricWeilEffectiveFunctional K (toricLineBundleWeilEquiv K (Quotient.mk _ b)) : K) =
      toricDerivedWallPairing K U hA hU 0 C + 2 * toricDerivedWallPairing K U hA hU 9 C +
        toricDerivedWallPairing K U hA hU 3 C := by
  letI := schemeModuleGroundLinear K (toricStructureMap K)
  dsimp only
  rw [toricWeilEffectiveFunctional_lineBundle_wallDegrees K b,
    toricDerivedWallPairing_chernClass K U hA hU b E,
    toricDerivedWallPairing_chernClass K U hA hU b E,
    toricDerivedWallPairing_chernClass K U hA hU b E]
  norm_num

end

end Uniruledness.AbelianCover
