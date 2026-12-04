import Uniruledness.AppendixA.FrameRestriction

/-!
# Restriction through a factorization

The comparison between a direct restriction and two successive
restrictions is independent of how three open immersions are grouped.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory Opposite

universe u
variable {X Y Z W : Scheme.{u}}

/-- Compare restriction along an open immersion with restriction through a factorization. -/
noncomputable def restrictionFactorization (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (h : f ≫ g = k)
    (M : Z.Modules) : M.restrict k ≅ (M.restrict g).restrict f :=
  (Scheme.Modules.restrictFunctorCongr h.symm).app M ≪≫ (Scheme.Modules.restrictFunctorComp f g).app M

set_option backward.isDefEq.respectTransparency false in
theorem restrictionFactorization_hom_app (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (h : f ≫ g = k)
    (M : Z.Modules) (U : X.Opens) :
    (restrictionFactorization f g k h M).hom.app U =
      M.presheaf.map (eqToHom (show g ''ᵁ (f ''ᵁ U) = k ''ᵁ U by simp [← h])).op := by
  change (((Scheme.Modules.restrictFunctorCongr h.symm).hom.app M) ≫
    ((Scheme.Modules.restrictFunctorComp f g).hom.app M)).app U = _
  simp only [Scheme.Modules.Hom.comp_app,
    Scheme.Modules.restrictFunctorCongr_hom_app_app, Scheme.Modules.restrictFunctorComp_hom_app_app]
  rw [← Functor.map_comp] <;> congr 1

set_option backward.isDefEq.respectTransparency false in
theorem restrictionFactorization_assoc (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ W)
    (fg : X ⟶ Z) (gh : Y ⟶ W) (fgh : X ⟶ W)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion h]
    [IsOpenImmersion fg] [IsOpenImmersion gh] [IsOpenImmersion fgh]
    (e₁ : f ≫ g = fg) (e₂ : g ≫ h = gh) (e₃ : f ≫ gh = fgh) (e₄ : fg ≫ h = fgh)
    (M : W.Modules) :
    restrictionFactorization f gh fgh e₃ M ≪≫
      (Scheme.Modules.restrictFunctor f).mapIso (restrictionFactorization g h gh e₂ M) =
    restrictionFactorization fg h fgh e₄ M ≪≫ restrictionFactorization f g fg e₁ (M.restrict h) := by
  apply Iso.ext
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro V
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let U := unop V
  change ((restrictionFactorization f gh fgh e₃ M).hom.app U ≫
    (restrictionFactorization g h gh e₂ M).hom.app (f ''ᵁ U)) x =
    ((restrictionFactorization fg h fgh e₄ M).hom.app U ≫
      (restrictionFactorization f g fg e₁ (M.restrict h)).hom.app U) x
  simp only [restrictionFactorization_hom_app]
  change (M.presheaf.map (eqToHom (show gh ''ᵁ (f ''ᵁ U) = fgh ''ᵁ U by simp [← e₃])).op ≫
    M.presheaf.map (eqToHom (show h ''ᵁ (g ''ᵁ (f ''ᵁ U)) = gh ''ᵁ (f ''ᵁ U) by simp [← e₂])).op) x =
    (M.presheaf.map (eqToHom (show h ''ᵁ (fg ''ᵁ U) = fgh ''ᵁ U by simp [← e₄])).op ≫
      M.presheaf.map (eqToHom (show h ''ᵁ (g ''ᵁ (f ''ᵁ U)) = h ''ᵁ (fg ''ᵁ U) by simp [← e₁])).op) x
  rw [← Functor.map_comp, ← Functor.map_comp]
  congr 2

set_option backward.isDefEq.respectTransparency false in
private theorem restrictFrame_congr (f g : X ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]
    (h : f = g) {M : Y.Modules} (e : M ≅ structureModule Y) :
    (Scheme.Modules.restrictFunctorCongr h).app M ≪≫ restrictFrame g e = restrictFrame f e := by
  subst g
  have hh : (Scheme.Modules.restrictFunctorCongr (f := f) rfl).app M = Iso.refl (M.restrict f) := by
    apply Iso.ext
    apply SheafOfModules.hom_ext
    apply PresheafOfModules.hom_ext
    intro V
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    let U := unop V
    change ((Scheme.Modules.restrictFunctorCongr (f := f) rfl).hom.app M).app U x = x
    rw [Scheme.Modules.restrictFunctorCongr_hom_app_app]
    simp
    rfl
  rw [hh, Iso.refl_trans]

theorem restrictFrame_onFactorization (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] [IsOpenImmersion k] (h : f ≫ g = k)
    {M : Z.Modules} (e : M ≅ structureModule Z) :
    restrictionFactorization f g k h M ≪≫ restrictFrame f (restrictFrame g e) = restrictFrame k e := by
  rw [restrictionFactorization, Iso.trans_assoc, restrictFrame_comp]
  exact restrictFrame_congr k (f ≫ g) h.symm e

set_option backward.isDefEq.respectTransparency false in
theorem restrictFrame_precomp (f : X ⟶ Y) [IsOpenImmersion f] {M N : Y.Modules}
    (c : M ≅ N) (e : N ≅ structureModule Y) :
    restrictFrame f (c ≪≫ e) = (Scheme.Modules.restrictFunctor f).mapIso c ≪≫ restrictFrame f e := by
  apply Iso.ext
  simp [restrictFrame, Functor.mapIso, Functor.map_comp, Category.assoc]

end Uniruledness.AppendixA
