import Uniruledness.AbelianCover.AffineCotangentPrincipalDerivation
import Uniruledness.AbelianCover.AffineCotangentDerivationRestriction

/-!
# Naturality for the derivations on principal opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]
variable (M : (Spec A).Modules)

attribute [local instance] affineModuleSectionsOverCoordinates affineModuleSectionsOverGround

set_option maxHeartbeats 7200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The localized coordinate derivations commute with every restriction
between principal opens. -/
theorem affinePrincipalDerivation_naturality (d : Derivation K A Γ(M, ⊤))
    {r s : A} (i : PrimeSpectrum.basicOpen s ⟶ PrimeSpectrum.basicOpen r)
    (x : Γ(Spec A, PrimeSpectrum.basicOpen r)) :
    affinePrincipalDerivation K A M d s ((Spec A).presheaf.map i.op x) =
      M.presheaf.map i.op (affinePrincipalDerivation K A M d r x) := by
  let U := PrimeSpectrum.basicOpen r
  let V := PrimeSpectrum.basicOpen s
  let B := AffineGroundSections K A U
  let C := AffineGroundSections K A V
  let P := Γ(M, U)
  let Q := Γ(M, V)
  letI : Algebra A B := affineGroundSectionsAlgebra K A U
  letI : Algebra A C := affineGroundSectionsAlgebra K A V
  letI : IsScalarTower K A B := affineGroundSectionsTower K A U
  letI : IsLocalization.Away r B :=
    inferInstanceAs (IsLocalization.Away r ((Spec.structureSheaf A).presheaf.obj (op U)))
  letI : Algebra B C := ((Spec A).presheaf.map i.op).hom.toAlgebra
  letI : IsScalarTower K B C := IsScalarTower.of_algebraMap_eq (fun k =>
    (ConcreteCategory.congr_hom
      (schemeSectionsGroundHom_naturality K (affineStructureMorph K A) i.op) k).symm)
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq (fun a =>
    (affineGroundSectionsMap_algebraMap K A i a).symm)
  letI : Module B P := (M.val.obj (op U)).isModule
  letI : Module C Q := (M.val.obj (op V)).isModule
  letI : Module K P := affineModuleSectionsOverGround K A M U
  letI : Module K Q := affineModuleSectionsOverGround K A M V
  letI : Module A Q := affineModuleSectionsOverCoordinates A M V
  letI : Module B Q := Module.compHom Q (algebraMap B C)
  letI : IsScalarTower K B P := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K C Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower B C Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower A C Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K A Q := affineModuleSectionsCoordinateTower K A M V
  letI : IsScalarTower K B Q := IsScalarTower.of_algebraMap_smul (fun k y => by
    change algebraMap B C (algebraMap K B k) • y = algebraMap K C k • y
    rw [← IsScalarTower.algebraMap_apply K B C])
  letI : IsScalarTower A B Q := IsScalarTower.of_algebraMap_smul (fun a y => by
    change algebraMap B C (algebraMap A B a) • y = algebraMap A C a • y
    rw [← IsScalarTower.algebraMap_apply A B C])
  let q : P →ₗ[B] Q :=
    { toFun := fun y => M.presheaf.map i.op y
      map_add' := (M.presheaf.map i.op).hom.map_add
      map_smul' := fun b y => M.val.map_smul i.op b y }
  apply derivation_restrict_compatible_of_isLocalization (Submonoid.powers r)
    (affinePrincipalDerivation K A M d r) (affinePrincipalDerivation K A M d s) q _ x
  intro a
  have ha : algebraMap B C (algebraMap A B a) = algebraMap A C a :=
    (IsScalarTower.algebraMap_apply A B C a).symm
  rw [ha, affinePrincipalDerivation_algebraMap K A M d s]
  change _ = M.presheaf.map i.op (affinePrincipalDerivation K A M d r (algebraMap A B a))
  rw [affinePrincipalDerivation_algebraMap K A M d r]
  let jU : op (⊤ : (Spec A).Opens) ⟶ op U := (homOfLE le_top).op
  let jV : op (⊤ : (Spec A).Opens) ⟶ op V := (homOfLE le_top).op
  have h : jU ≫ i.op = jV := Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom
    (((M.presheaf.map_comp jU i.op).symm.trans (congrArg M.presheaf.map h))).symm (d a)

end

end Uniruledness.AbelianCover
