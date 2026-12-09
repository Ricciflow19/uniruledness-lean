import Uniruledness.AppendixA.FrameFactorizations

/-!
# Restriction of global sections along an open immersion

Restriction of sections is functorial in the module and agrees with the
canonical comparison for two successive restrictions.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) [IsOpenImmersion f] (M : Y.Modules)

/-- Restrict a global section to the image of an open immersion. -/
noncomputable def restrictSection (x : Γ(M, ⊤)) : Γ(M.restrict f, ⊤) :=
  M.presheaf.map (homOfLE (le_top : f ''ᵁ (⊤ : X.Opens) ≤ ⊤)).op x

set_option backward.isDefEq.respectTransparency false in
theorem restrictSection_naturality {M N : Y.Modules} (φ : M ⟶ N) (x : Γ(M, ⊤)) :
    ((Scheme.Modules.restrictFunctor f).map φ).app ⊤ (restrictSection f M x) =
      restrictSection f N (φ.app ⊤ x) := by
  let U := f ''ᵁ (⊤ : X.Opens)
  let g : op (⊤ : Y.Opens) ⟶ op U := (homOfLE le_top).op
  exact congrArg (fun k : Γ(M, ⊤) ⟶ Γ(N, U) => k x)
    (((Scheme.Modules.toPresheaf Y).map φ).naturality g)

set_option backward.isDefEq.respectTransparency false in
theorem restrictSection_factorization (g : Y ⟶ Z) [IsOpenImmersion g] (k : X ⟶ Z)
    [IsOpenImmersion k] (h : f ≫ g = k) (N : Z.Modules) (x : Γ(N, ⊤)) :
    (restrictionFactorization f g k h N).hom.app ⊤ (restrictSection k N x) =
      restrictSection f (N.restrict g) (restrictSection g N x) := by
  rw [restrictionFactorization_hom_app]
  change N.presheaf.map (eqToHom (show g ''ᵁ (f ''ᵁ (⊤ : X.Opens)) = k ''ᵁ ⊤ by simp [← h])).op
      (N.presheaf.map (homOfLE (le_top : k ''ᵁ (⊤ : X.Opens) ≤ ⊤)).op x) =
    N.presheaf.map (homOfLE (g.image_mono (le_top : f ''ᵁ (⊤ : X.Opens) ≤ ⊤))).op
      (N.presheaf.map (homOfLE (le_top : g ''ᵁ (⊤ : Y.Opens) ≤ ⊤)).op x)
  simp_rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
theorem restrictSection_structureModule (x : Γ(Y, ⊤)) :
    (Scheme.Modules.restrictUnitIso f).hom.app ⊤ (restrictSection f (structureModule Y) x) = f.appTop x := by
  exact congrArg (fun a : Γ(Y, ⊤) ⟶ Γ(X, ⊤) => a x) (restrictTop_appIso_eq_appTop f)

end Uniruledness.AppendixA
