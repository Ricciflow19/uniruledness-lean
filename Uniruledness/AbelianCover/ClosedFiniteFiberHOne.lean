import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import Mathlib.CategoryTheory.Sites.Pullback
import Uniruledness.AbelianCover.ClosedFiniteFiberStalks
import Uniruledness.AbelianCover.TopologicalModuleCechSections
import Uniruledness.AbelianCover.TopologicalModuleHOneCokernel

/-!
# First cohomology and direct image along a closed finite-fiber map
-/

namespace Uniruledness.AbelianCover

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

noncomputable section

variable {R : Type u} [CommRing R] {X Y : TopCat.{u}}

private abbrev C (X : TopCat.{u}) := TopCat.Sheaf (ModuleCat.{u} R) X
private abbrev Site (X : TopCat.{u}) := Opens.grothendieckTopology X
private abbrev Γtop {X : TopCat.{u}} (F : C (R := R) X) := F.obj.obj (op (⊤ : Opens X))

private theorem modulePresheafSectionCongr_natural
    {F G : TopCat.Presheaf (ModuleCat.{u} R) X} (g : F ⟶ G) {U V : Opens X}
    (h : U = V) (x : F.obj (op U)) :
    modulePresheafSectionCongr G h (g.app (op U) x) =
      g.app (op V) (modulePresheafSectionCongr F h x) := by
  subst V
  rfl

attribute [local instance] reflectsLimits_of_reflectsIsomorphisms

set_option maxHeartbeats 4800000 in
set_option synthInstance.maxHeartbeats 180000 in
set_option backward.isDefEq.respectTransparency false in
private theorem moduleSheafPushforward_preservesInjectiveObjects
    [HasSheafify (Site X) (ModuleCat.{u} R)] [HasSheafify (Site Y) (ModuleCat.{u} R)] (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).PreservesInjectiveObjects := by
  let G := Opens.map f
  let L := TopCat.Sheaf.pullback (ModuleCat.{u} R) f
  let : PreservesFiniteLimits (G.op.lan :
      ((Opens Y)ᵒᵖ ⥤ ModuleCat.{u} R) ⥤ ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)) :=
    CategoryTheory.lan_preservesFiniteLimits_of_flat (ModuleCat.{u} R) G
  have : PreservesFiniteLimits L :=
    Functor.sheafPullbackConstruction.preservesFiniteLimits G (ModuleCat.{u} R) (Site Y) (Site X)
  exact Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (TopCat.Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) f)

set_option backward.isDefEq.respectTransparency false in
/-- A closed map with finite fibers preserves short exact sequences
of module sheaves under direct image. -/
theorem closedFiniteModuleSheafPushforward_shortExact [T2Space X]
    (f : X ⟶ Y) (hClosed : IsClosedMap f) (hFinite : ∀ y : Y, (⇑f ⁻¹' ({y} : Set Y)).Finite)
    (S : ShortComplex (C (R := R) X)) (hS : S.ShortExact) :
    (S.map (TopCat.Sheaf.pushforward (ModuleCat.{u} R) f)).ShortExact := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
  let : P.Additive := ⟨fun {_ _} g h => rfl⟩
  have hExact (T : ShortComplex (C (R := R) X)) (hT : T.Exact) : (T.map P).Exact :=
    closedFiniteModuleSheafPushforward_exact f hClosed hFinite T hT
  have hEquiv : (∀ T : ShortComplex (C (R := R) X), T.Exact → (T.map P).Exact) ↔
      (∀ T : ShortComplex (C (R := R) X), T.ShortExact → (T.map P).ShortExact) :=
    (Functor.exact_tfae P).out 2 1
  exact hEquiv.mp hExact S hS

variable [HasSheafify (Site X) (ModuleCat.{u} R)] [HasSheafify (Site Y) (ModuleCat.{u} R)]
  [HasExt.{u} (C (R := R) X)] [HasExt.{u} (C (R := R) Y)] [EnoughInjectives (C (R := R) X)]

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- For a closed map from a Hausdorff space with finite fibers, first
cohomology agrees with that of the direct image. -/
def topologicalModuleHOne_closedFinitePushforwardEquiv [T2Space X]
    (f : X ⟶ Y) (hClosed : IsClosedMap f) (hFinite : ∀ y : Y, (⇑f ⁻¹' ({y} : Set Y)).Finite)
    (F : C (R := R) X) :
    topologicalModuleHOne ((TopCat.Sheaf.pushforward (ModuleCat.{u} R) f).obj F) ≃ₗ[R]
      topologicalModuleHOne F := by
  let P := TopCat.Sheaf.pushforward (ModuleCat.{u} R) f
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel S.f) }
  letI : P.PreservesInjectiveObjects := moduleSheafPushforward_preservesInjectiveObjects (R := R) f
  let T := S.map P
  have hT := closedFiniteModuleSheafPushforward_shortExact f hClosed hFinite S hS
  letI : Injective T.X₂ := Functor.injective_obj_of_injective P (Injective.injective_under F)
  let E := topologicalModuleHOneCokernelEquiv (S := S) hS
  let G := topologicalModuleHOneCokernelEquiv (S := T) hT
  let eTop : (Opens.map f).obj (⊤ : Opens Y) = (⊤ : Opens X) := by simp
  let e₂ : Γtop T.X₂ ≃ₗ[R] Γtop S.X₂ := modulePresheafSectionCongr S.X₂.obj eTop
  let e₃ : Γtop T.X₃ ≃ₗ[R] Γtop S.X₃ := modulePresheafSectionCongr S.X₃.obj eTop
  let h₁ := (T.g.hom.app (op ⊤)).hom
  let h₂ := (S.g.hom.app (op ⊤)).hom
  have hNat (x : Γtop T.X₂) : e₃ (h₁ x) = h₂ (e₂ x) :=
    modulePresheafSectionCongr_natural S.g.hom eTop x
  have hRange : h₁.range.map e₃.toLinearMap = h₂.range := by
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨e₂ x, (hNat x).symm⟩
    · rintro ⟨x, rfl⟩
      refine ⟨h₁ (e₂.symm x), ⟨e₂.symm x, rfl⟩, ?_⟩
      change e₃ (h₁ (e₂.symm x)) = h₂ x
      rw [hNat, LinearEquiv.apply_symm_apply]
  exact (G.symm.trans (Submodule.Quotient.equiv _ _ e₃ hRange)).trans E

end

end Uniruledness.AbelianCover
