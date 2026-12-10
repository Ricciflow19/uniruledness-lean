import Uniruledness.AbelianCover.SchemeCotangentPresheaf

/-!
# The structure-ring restrictions in affine relative cotangent coordinates
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

set_option maxHeartbeats 3300000 in
set_option backward.isDefEq.respectTransparency false in
/-- On an affine spectrum the ground map to an arbitrary open is obtained
by the affine ground algebra map followed by ordinary section restriction. -/
theorem schemeSectionsGroundHom_affine (U : (Spec A).Opens) :
    schemeSectionsGroundHom K (Spec.map (CommRingCat.ofHom (algebraMap K A))) U =
      CommRingCat.ofHom (algebraMap K A) ≫ (Scheme.ΓSpecIso A).inv ≫
        (Spec A).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op := by
  let a : CommRingCat.of K ⟶ A := CommRingCat.ofHom (algebraMap K A)
  let p := Spec.map a
  let h : U ⟶ (⊤ : (Spec A).Opens) := homOfLE le_top
  have he := schemeSectionsGroundHom_naturality K p h.op
  change schemeSectionsGroundHom K p ⊤ ≫ (Spec A).presheaf.map h.op = schemeSectionsGroundHom K p U at he
  rw [← he]
  have hTop : schemeSectionsGroundHom K p ⊤ = a ≫ (Scheme.ΓSpecIso A).inv := by
    have hApp : p.appLE ⊤ ⊤ (by simp) = p.appTop := p.appLE_eq_app (U := ⊤)
    unfold schemeSectionsGroundHom
    rw [hApp]
    exact (Scheme.ΓSpecIso_inv_naturality a).symm
  rw [hTop, Category.assoc]

end

end Uniruledness.AbelianCover
