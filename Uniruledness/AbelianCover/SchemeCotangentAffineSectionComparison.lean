import Uniruledness.AbelianCover.SchemeCotangentAffineDerivativeEquiv
import Uniruledness.AbelianCover.SchemeCotangentSheafSectionMap

/-!
# The canonical cotangent presheaf map is an isomorphism on affine opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of K))

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine open, the canonical map from the differentials of
its section ring to its relative cotangent sheaf sections is bijective. -/
theorem schemeRelativeCotangentToSheafSections_affine_bijective
    {U : X.Opens} (hU : IsAffineOpen U) :
    Function.Bijective ((schemeRelativeCotangentToSheafSections K f).app (op U)) := by
  let A := Γ(X, U)
  letI : Algebra K A := (schemeSectionsGroundHom K f U).hom.toAlgebra
  let M := schemeRelativeCotangentSheaf K f
  letI : Module A Γ(M, U) := (M.val.obj (op U)).isModule
  letI : Module K Γ(M, U) := schemeModuleGroundAction K f M U
  let d := schemeCotangentSheafUniversalDerivation K f
  obtain ⟨E, hD⟩ := schemeRelativeCotangentAffineDerivativeEquiv K f hU
  let m : Ω[A⁄K] →ₗ[K] Γ(M, U) := schemeCotangentDerivationSectionMap K f M d (op U)
  have heq (x : Ω[A⁄K]) : m x = E x := by
    have hx : x ∈ Submodule.span A (Set.range (D K A)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    refine Submodule.span_induction (p := fun x _ => m x = E x) ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨a, rfl⟩
      exact (schemeCotangentDerivationSectionMap_D K f M d (op U) a).trans (hD a).symm
    · simp only [map_zero]
    · intro x y _ _ hx hy
      simp only [map_add, hx, hy]
    · intro a x _ hx
      have hm : m (a • x) = a • m x :=
        schemeCotangentDerivationSectionMap_smul K f M d (op U) a x
      rw [hm, E.map_smul]
      exact congrArg (fun z : Γ(M, U) => a • z) hx
  change Function.Bijective (fun x : Ω[A⁄K] => (m x : Γ(M, U)))
  rw [show (fun x : Ω[A⁄K] => (m x : Γ(M, U))) = E from funext heq]
  exact E.bijective

end

end Uniruledness.AbelianCover
