import Uniruledness.AbelianCover.SchemeCotangentPresheaf
import Uniruledness.AbelianCover.CotangentCechFamilyDecomposition

/-!
# Pullback on the relative cotangent presheaf and its Čech complex
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (p : Y ⟶ X)

private def sectionsOverPreimages : X.Opensᵒᵖ ⥤ CommAlgCat.{u} K :=
  (TopologicalSpace.Opens.map p.base).op ⋙ schemeSectionsOver K (p ≫ f)

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPullback_ground (U : X.Opens) :
    schemeSectionsGroundHom K f U ≫ p.appLE U (p ⁻¹ᵁ U) le_rfl =
      schemeSectionsGroundHom K (p ≫ f) (p ⁻¹ᵁ U) := by
  simp only [schemeSectionsGroundHom, Category.assoc, Scheme.Hom.appLE_comp_appLE]

set_option backward.isDefEq.respectTransparency false in
private theorem sectionPullback_natural {U V : X.Opens} (h : V ≤ U) :
    X.presheaf.map (homOfLE h).op ≫ p.appLE V (p ⁻¹ᵁ V) le_rfl =
      p.appLE U (p ⁻¹ᵁ U) le_rfl ≫
        Y.presheaf.map (homOfLE (p.preimage_mono h)).op := by
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE_map]

set_option maxHeartbeats 3500000 in
set_option backward.isDefEq.respectTransparency false in
/-- Pullback of functions on opens, regarding both rings as algebras
over the same coefficient ring. -/
def schemeSectionsOverPullback :
    schemeSectionsOver K f ⟶ sectionsOverPreimages K f p where
  app U := (commAlgCatEquivUnder (CommRingCat.of K)).inverse.map
    (Under.homMk (p.appLE U.unop (p ⁻¹ᵁ U.unop) le_rfl) (sectionPullback_ground K f p U.unop))
  naturality U V i := by
    simp only [sectionsOverPreimages, schemeSectionsOver, Functor.comp_map, ← Functor.map_comp]
    congr 1
    apply Under.UnderMorphism.ext
    exact sectionPullback_natural p i.unop.le

/-- Pullback of relative differentials on each open and its preimage. -/
def schemeCotangentPresheafPullback :
    schemeCotangentPresheaf K f ⟶
      (TopologicalSpace.Opens.map p.base).op ⋙ schemeCotangentPresheaf K (p ≫ f) where
  app U := (cotangentModuleFunctor K).map ((schemeSectionsOverPullback K f p).app U)
  naturality U V i := by
    have h := congrArg ((cotangentModuleFunctor K).map) ((schemeSectionsOverPullback K f p).naturality i)
    simpa only [schemeCotangentPresheaf, sectionsOverPreimages, Functor.comp_map, Functor.map_comp] using h

/-- Pullback on each term of the finite-intersection cotangent complex
is the pullback of differentials along the corresponding section map. -/
def schemeCotangentPresheafCechPullback {I : Type} [DecidableEq I] (U : I → X.Opens) :=
  modulePresheafCechMap (schemeCotangentPresheafPullback K f p) U

end

end Uniruledness.AbelianCover
