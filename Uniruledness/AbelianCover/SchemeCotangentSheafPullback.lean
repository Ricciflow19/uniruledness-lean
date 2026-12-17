import Uniruledness.AbelianCover.SchemeCotangentSheafOpenImmersion

/-!
# The functorial map on relative cotangent sheaves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] {X Y : Scheme.{u}}
variable (f : X ⟶ Spec (CommRingCat.of K)) (j : Y ⟶ X)

/-- A relative differential pulls back along a morphism over the
ground ring. This is the adjoint form of the map on cotangent sheaves. -/
def schemeCotangentSheafPushforwardMap :
    schemeRelativeCotangentSheaf K f ⟶
      (Scheme.Modules.pushforward j).obj (schemeRelativeCotangentSheaf K (j ≫ f)) :=
  (schemeCotangentSheafHomEquivDerivation K f _).symm
    (schemeCotangentDerivationPushforward K f j _ (schemeCotangentSheafUniversalDerivation K (j ≫ f)))

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The map sends a universal derivative to the derivative of the
actual pullback of the corresponding section. -/
theorem schemeCotangentSheafPushforwardMap_derivative (U : X.Opens) (a : Γ(X, U)) :
    (schemeCotangentSheafPushforwardMap K f j).app U
        ((schemeCotangentSheafUniversalDerivation K f).d a) =
      (schemeCotangentSheafUniversalDerivation K (j ≫ f)).d (j.app U a) := by
  let M := schemeRelativeCotangentSheaf K f
  let N := schemeRelativeCotangentSheaf K (j ≫ f)
  let g := schemeCotangentSheafPushforwardMap K f j
  let E := schemeCotangentSheafHomEquivDerivation K f ((Scheme.Modules.pushforward j).obj N)
  let d := schemeCotangentDerivationPushforward K f j N (schemeCotangentSheafUniversalDerivation K (j ≫ f))
  have h := schemeCotangentSheafHomEquivDerivation_natural K f (𝟙 M) g
  rw [Category.id_comp] at h
  have hd : schemeCotangentDerivationPostcomp K f g (schemeCotangentSheafUniversalDerivation K f) = d :=
    h.symm.trans (Equiv.apply_symm_apply E d)
  exact PresheafOfModulesOfCommRing.Derivation.congr_d hd a

/-- The map from the pullback of the base cotangent sheaf to the
relative cotangent sheaf of the source. -/
def schemeCotangentSheafPullbackMap :
    (Scheme.Modules.pullback j).obj (schemeRelativeCotangentSheaf K f) ⟶
      schemeRelativeCotangentSheaf K (j ≫ f) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction j).homEquiv _ _).symm
    (schemeCotangentSheafPushforwardMap K f j)

end

end Uniruledness.AbelianCover
