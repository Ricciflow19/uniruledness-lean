import Uniruledness.AbelianCover.AffineCotangentDerivationGlue

/-!
# Affine sheaf derivations and coordinate-ring derivations
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]
variable (M : (Spec A).Modules)

attribute [local instance] affineModuleSectionsOverCoordinates affineModuleSectionsOverGround

local instance (U : (Spec A).Opens) : Algebra A (AffineGroundSections K A U) :=
  affineGroundSectionsAlgebra K A U

set_option backward.isDefEq.respectTransparency false in
theorem affineGroundSections_algebraMap_top (a : A) :
    algebraMap A (AffineGroundSections K A ⊤) a = (Scheme.ΓSpecIso A).inv a := by
  have h := ConcreteCategory.congr_hom (Scheme.toOpen_eq A (⊤ : (Spec A).Opens)) a
  have hi : (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 _ :=
    Subsingleton.elim _ _
  rw [hi, (Spec A).presheaf.map_id, Category.comp_id] at h
  exact h

set_option maxHeartbeats 5200000 in
set_option backward.isDefEq.respectTransparency false in
/-- Evaluate a relative derivation on global coordinate functions. -/
def schemeAffineCotangentDerivationCoordinates
    (d : SchemeCotangentSheafDerivation K (affineStructureMorph K A) M) :
    Derivation K A Γ(M, ⊤) := by
  let U : (Spec A).Opens := ⊤
  let B := AffineGroundSections K A U
  letI : IsScalarTower K A B := affineGroundSectionsTower K A U
  letI : Module B Γ(M, U) := (M.val.obj (op U)).isModule
  letI : IsScalarTower A B Γ(M, U) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K B Γ(M, U) := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K A Γ(M, U) := affineModuleSectionsCoordinateTower K A M U
  let d₀ : Derivation K B Γ(M, U) := d.app (op U)
  exact d₀.compAlgebraMap A

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
theorem schemeAffineCotangentDerivationCoordinates_apply
    (d : SchemeCotangentSheafDerivation K (affineStructureMorph K A) M) (a : A) :
    schemeAffineCotangentDerivationCoordinates K A M d a = d.d ((Scheme.ΓSpecIso A).inv a) := by
  change d.d (algebraMap A (AffineGroundSections K A ⊤) a) = _
  rw [affineGroundSections_algebraMap_top]

set_option maxHeartbeats 4900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Relative derivations on an affine scheme are precisely derivations
of the coordinate ring into the global sections of the target module. -/
def schemeAffineCotangentDerivationEquiv :
    SchemeCotangentSheafDerivation K (affineStructureMorph K A) M ≃ Derivation K A Γ(M, ⊤) where
  toFun := schemeAffineCotangentDerivationCoordinates K A M
  invFun := schemeAffineCotangentDerivationExtend K A M
  left_inv d := by
    apply schemeAffineCotangentDerivation_eq_of_top K A M
    intro x
    obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso A).inv).2 x
    rw [schemeAffineCotangentDerivationExtend_top, schemeAffineCotangentDerivationCoordinates_apply]
  right_inv d := by
    apply DFunLike.ext
    intro a
    rw [schemeAffineCotangentDerivationCoordinates_apply, schemeAffineCotangentDerivationExtend_top]

end

end Uniruledness.AbelianCover
