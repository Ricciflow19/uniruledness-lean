import Uniruledness.AbelianCover.CotangentCechHOneMap
import Uniruledness.AbelianCover.CotangentCechPreimageComparison
import Uniruledness.AbelianCover.SchemeCotangentPresheafPullback

/-!
# Pullback from a Čech cover to its actual preimage cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable {K : Type u} [CommRing K] {X Y : Scheme.{u}} {I : Type} [DecidableEq I]
variable (p : Y ⟶ X) (P : Y.Opensᵒᵖ ⥤ ModuleCat.{u} K) (U : I → X.Opens)

private abbrev preimages := fun i => p ⁻¹ᵁ U i

/-- The canonical identifications of the intersections of the
preimage cover commute with the Čech differentials. -/
def cechPreimageComparison :
    modulePresheafCechComplex ((TopologicalSpace.Opens.map p.base).op ⋙ P) U ⟶
      modulePresheafCechComplex P (preimages p U) where
  τ₁ := ModuleCat.ofHom (cechPreimageEquivZero p P U).toLinearMap
  τ₂ := ModuleCat.ofHom (cechPreimageEquivOne p P U).toLinearMap
  τ₃ := ModuleCat.ofHom (cechPreimageEquivTwo p P U).toLinearMap
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (cechPreimageEquiv_comm_zero p P U x).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (cechPreimageEquiv_comm_one p P U x).symm

variable (K) (f : X ⟶ Spec (CommRingCat.of K))

/-- Pullback maps the first relative cotangent Čech group of a cover
to the first relative cotangent Čech group of its preimage cover. -/
def schemeCotangentCechHOnePullback :
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) U →ₗ[K]
      ModulePresheafCechHOne (schemeCotangentPresheaf K (p ≫ f)) (preimages p U) :=
  modulePresheafCechHOneMap (schemeCotangentPresheafCechPullback K f p U ≫
    cechPreimageComparison p (schemeCotangentPresheaf K (p ≫ f)) U)

end

end Uniruledness.AbelianCover
