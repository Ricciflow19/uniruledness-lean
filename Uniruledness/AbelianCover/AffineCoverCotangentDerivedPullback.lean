import Uniruledness.AbelianCover.AffineCoverCotangentCechDerivedHOne
import Uniruledness.AbelianCover.CotangentCechPreimagePullback
import Mathlib.AlgebraicGeometry.Morphisms.Affine

/-!
# Derived cotangent pullback computed on preimages of an affine cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Abelian

universe u

noncomputable section

local instance cotangentDerivedPullbackHasExt (X : Scheme.{u}) : HasExt.{u} X.Modules :=
  hasExt_of_enoughInjectives X.Modules

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))
variable (p : Y ⟶ X) [IsAffineHom p] {I : Type} [DecidableEq I] [Fintype I]

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
/-- On a finite affine cover with affine intersections, an affine
morphism pulls ordinary cotangent representatives back to the
corresponding complexes computing algebraic sheaf cohomology. -/
def affineCoverCotangentDerivedHOnePullback (U : I → X.Opens)
    (hAff : ∀ J : Finset I, J.Nonempty → IsAffineOpen (J.inf U)) (hU : iSup U = ⊤) :
    letI := schemeModuleGroundLinear K f
    letI := schemeModuleGroundLinear K (p ≫ f)
    moduleHOne (schemeRelativeCotangentSheaf K f) →ₗ[K]
      moduleHOne (schemeRelativeCotangentSheaf K (p ≫ f)) := by
  letI := schemeModuleGroundLinear K f
  letI := schemeModuleGroundLinear K (p ≫ f)
  let V (i : I) := p ⁻¹ᵁ U i
  have hV : iSup V = ⊤ := by
    apply top_unique
    intro y _
    have hy : p y ∈ iSup U := by rw [hU]; trivial
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hy
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨i, hi⟩
  have hAffV (J : Finset I) (hJ : J.Nonempty) : IsAffineOpen (J.inf V) := by
    rw [← schemePreimage_cechInf p U J]
    exact (hAff J hJ).preimage p
  let E := affineCoverCotangentCechDerivedHOneEquiv K f U hAff hU
  let F := affineCoverCotangentCechDerivedHOneEquiv K (p ≫ f) V hAffV hV
  exact F.toLinearMap.comp ((schemeCotangentCechHOnePullback (K := K) (p := p) (U := U) (f := f)).comp
    E.symm.toLinearMap)

end

end Uniruledness.AbelianCover
