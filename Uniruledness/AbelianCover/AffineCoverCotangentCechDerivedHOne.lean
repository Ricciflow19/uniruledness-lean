import Uniruledness.AbelianCover.AffineCoverCechDerivedHOne
import Uniruledness.AbelianCover.CotangentCechEquivOfSectionwiseBijective
import Uniruledness.AbelianCover.SchemeCotangentAffineSectionComparison
import Uniruledness.AbelianCover.SchemeCotangentQuasicoherent

/-!
# Compare the affine cotangent Čech complex with derived sheaf cohomology
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian Opposite Uniruledness.AppendixA

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable {Index : Type} [DecidableEq Index] [Fintype Index]

local instance cotangentCechDerivedHasExt (Y : Scheme.{u}) : HasExt.{u} Y.Modules :=
  hasExt_of_enoughInjectives Y.Modules

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a cover with affine finite intersections, the Čech complex of
ordinary differentials computes the first derived cohomology of the
relative cotangent sheaf. -/
def affineCoverCotangentCechDerivedHOneEquiv (U : Index → X.Opens)
    (hAff : ∀ J : Finset Index, J.Nonempty → IsAffineOpen (J.inf U)) (hCover : iSup U = ⊤) :
    letI := schemeModuleGroundLinear K f
    ModulePresheafCechHOne (schemeCotangentPresheaf K f) U ≃ₗ[K]
      moduleHOne (schemeRelativeCotangentSheaf K f) := by
  letI := schemeModuleGroundLinear K f
  let M := schemeRelativeCotangentSheaf K f
  have hA (i : Index) : IsAffineOpen (U i) := by
    simpa only [Finset.inf_singleton] using hAff {i} ⟨i, by simp⟩
  let W : ULift.{u} Index → X.Opens := fun i => U i.down
  have hW : iSup W = ⊤ := by
    rw [← hCover]
    apply le_antisymm
    · exact iSup_le (fun i => le_iSup U i.down)
    · exact iSup_le (fun i => le_iSup W (ULift.up i))
  letI : M.IsQuasicoherent :=
    schemeRelativeCotangentSheaf_isQuasicoherent_of_cover K f W (fun i => hA i.down) hW
  let S := modulePresheafCechHOneEquivOfSectionwiseBijective
    (schemeRelativeCotangentToSheafSections K f) U
      (fun J hJ => schemeRelativeCotangentToSheafSections_affine_bijective K f (hAff J hJ))
  exact S.trans (affineCoverCechDerivedHOneEquiv K f M U hA hCover)

end

end Uniruledness.AbelianCover
