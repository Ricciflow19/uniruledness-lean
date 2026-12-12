import Uniruledness.AbelianCover.SchemeCotangentAffineCover
import Uniruledness.AbelianCover.AffineQuasicoherentPresentations
import Mathlib.CategoryTheory.Adjunction.Limits

/-!
# Quasi-coherence of the cotangent sheaf on affine covers
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 8300000 in
set_option backward.isDefEq.respectTransparency false in
private def relativeCotangentPresentationOnAffineOpen (U : X.Opens) (hU : IsAffineOpen U) :
    ((schemeRelativeCotangentSheaf K f).over U).Presentation := by
  let M := schemeRelativeCotangentSheaf K f
  let A := Γ(X, U)
  let j := hU.fromSpec
  let g := hU.isoSpec.hom
  letI : IsOpenImmersion j := inferInstanceAs (IsOpenImmersion hU.fromSpec)
  letI : IsOpenImmersion g := inferInstanceAs (IsOpenImmersion hU.isoSpec.hom)
  letI : (M.restrict j).IsQuasicoherent :=
    schemeRelativeCotangentAffineChart_isQuasicoherent K f A j
  let P := affineQuasicoherentPresentation A (M.restrict j)
  have hg : g ≫ j = U.ι := hU.isoSpec_hom_fromSpec
  letI : Limits.PreservesColimitsOfSize.{u, u} (Scheme.Modules.restrictFunctor g) :=
    (Scheme.Modules.restrictAdjunction g).leftAdjoint_preservesColimits
  let Q := P.map (Scheme.Modules.restrictFunctor g) (Scheme.Modules.restrictUnitIso g).symm
  let D : (M.restrict j).restrict g ≅ M.restrict U.ι :=
    ((Scheme.Modules.restrictFunctorComp g j).app M).symm ≪≫
      (Scheme.Modules.restrictFunctorCongr hg).app M
  let Q' : (M.restrict U.ι).Presentation := Q.ofIsIso D.hom
  let E := Scheme.Modules.overEquiv U
  let e := (Scheme.Modules.overFunctorEquiv U).app M
  let EUnit := U.sheafOfModulesEquivOverInverseUnit X.ringCatSheaf
  let B := Q'.map E.inverse EUnit.symm
  let i : E.inverse.obj (M.restrict U.ι) ≅ M.over U :=
    E.inverse.mapIso e.symm ≪≫ (E.unitIso.app (M.over U)).symm
  exact B.ofIsIso i.hom

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative cotangent sheaf is quasi-coherent, as witnessed by
the ordinary affine presentations on any affine cover. -/
theorem schemeRelativeCotangentSheaf_isQuasicoherent_of_cover {ι : Type u}
    (U : ι → X.Opens) (hAff : ∀ i, IsAffineOpen (U i)) (hCover : iSup U = ⊤) :
    (schemeRelativeCotangentSheaf K f).IsQuasicoherent := by
  let M := schemeRelativeCotangentSheaf K f
  refine (show M.QuasicoherentData from
    { I := ι
      X := U
      coversTop := ?_
      presentation := fun i => relativeCotangentPresentationOnAffineOpen K f (U i) (hAff i) }).isQuasicoherent
  rw [Opens.coversTop_iff, IsOpenCover]
  exact hCover

end

end Uniruledness.AbelianCover
