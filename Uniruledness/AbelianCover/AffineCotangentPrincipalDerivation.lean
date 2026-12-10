import Uniruledness.AbelianCover.AffineCotangentDerivationTopUniqueness

/-!
# Extend coordinate-ring derivations to the principal opens
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]
variable (M : (Spec A).Modules)

local instance (U : (Spec A).Opens) : Algebra A (AffineGroundSections K A U) :=
  affineGroundSectionsAlgebra K A U

local instance (U : (Spec A).Opens) : IsScalarTower K A (AffineGroundSections K A U) :=
  affineGroundSectionsTower K A U

/-- Restrict the module action on sections to the coordinate ring. -/
abbrev affineModuleSectionsOverCoordinates (U : (Spec A).Opens) : Module A Γ(M, U) := by
  let B := ((Spec.structureSheaf A).presheaf.obj (op U))
  let N := Γ(M, U)
  letI : Module B N := (M.val.obj (op U)).isModule
  exact Module.compHom N (algebraMap A B)

attribute [local instance] affineModuleSectionsOverCoordinates

/-- Restrict the module action on sections to the ground ring. -/
abbrev affineModuleSectionsOverGround (U : (Spec A).Opens) : Module K Γ(M, U) := by
  let B := AffineGroundSections K A U
  let N := Γ(M, U)
  letI : Module B N := (M.val.obj (op U)).isModule
  exact Module.compHom N (algebraMap K B)

attribute [local instance] affineModuleSectionsOverGround

local instance (U : (Spec A).Opens) :
    Module (AffineGroundSections K A U) Γ(M, U) :=
  (M.val.obj (op U)).isModule

local instance (U : (Spec A).Opens) :
    IsScalarTower A (AffineGroundSections K A U) Γ(M, U) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance (U : (Spec A).Opens) :
    IsScalarTower K (AffineGroundSections K A U) Γ(M, U) :=
  IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)

local instance affineModuleSectionsCoordinateTower (U : (Spec A).Opens) : IsScalarTower K A Γ(M, U) := by
  constructor
  intro k a x
  let B := AffineGroundSections K A U
  change algebraMap A B (k • a) • x = algebraMap K B k • (algebraMap A B a • x)
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A B, mul_smul]

set_option backward.isDefEq.respectTransparency false in
/-- Restriction of functions sends a coordinate function to the same
coordinate function in the smaller section ring. -/
theorem affineGroundSectionsMap_algebraMap {U V : (Spec A).Opens} (i : V ⟶ U) (a : A) :
    (Spec A).presheaf.map i.op (algebraMap A (AffineGroundSections K A U) a) =
      algebraMap A (AffineGroundSections K A V) a := by
  let jU : op (⊤ : (Spec A).Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
  let jV : op (⊤ : (Spec A).Opens) ⟶ op V := (homOfLE (le_top : V ≤ ⊤)).op
  have hU : algebraMap A (AffineGroundSections K A U) a =
      (Spec A).presheaf.map jU ((Scheme.ΓSpecIso A).inv a) :=
    ConcreteCategory.congr_hom (Scheme.toOpen_eq A U) a
  have hV : algebraMap A (AffineGroundSections K A V) a =
      (Spec A).presheaf.map jV ((Scheme.ΓSpecIso A).inv a) :=
    ConcreteCategory.congr_hom (Scheme.toOpen_eq A V) a
  rw [hU, hV]
  have h : jU ≫ i.op = jV := Subsingleton.elim _ _
  exact ConcreteCategory.congr_hom
    (((Spec A).presheaf.map_comp jU i.op).symm.trans
      (congrArg (Spec A).presheaf.map h)) ((Scheme.ΓSpecIso A).inv a)

set_option backward.isDefEq.respectTransparency false in
/-- Module restriction is linear for the action of the coordinate ring. -/
def affineModuleRestrictionOverCoordinates {U V : (Spec A).Opens} (i : V ⟶ U) :
    Γ(M, U) →ₗ[A] Γ(M, V) where
  toFun := fun x => M.presheaf.map i.op x
  map_add' := (M.presheaf.map i.op).hom.map_add
  map_smul' a x := by
    let B := AffineGroundSections K A U
    let C := AffineGroundSections K A V
    let P := Γ(M, U)
    let Q := Γ(M, V)
    letI : Module B P := (M.val.obj (op U)).isModule
    letI : Module C Q := (M.val.obj (op V)).isModule
    let y : Q := M.val.map i.op x
    change (M.presheaf.map i.op (algebraMap A B a • (x : P)) : Q) = algebraMap A C a • y
    have h := M.val.map_smul i.op (algebraMap A B a) x
    change (M.presheaf.map i.op (algebraMap A B a • (x : P)) : Q) =
      ((Spec A).presheaf.map i.op (algebraMap A B a) : C) • y at h
    exact h.trans (congrArg (fun t : C => t • y) (affineGroundSectionsMap_algebraMap K A i a))

set_option maxHeartbeats 4100000 in
set_option backward.isDefEq.respectTransparency false in
/-- Extend a global coordinate-ring derivation to the actual ring of
functions on a principal open. -/
def affinePrincipalDerivation (d : Derivation K A Γ(M, ⊤)) (r : A) :
    Derivation K (AffineGroundSections K A (PrimeSpectrum.basicOpen r))
      Γ(M, PrimeSpectrum.basicOpen r) := by
  let U := PrimeSpectrum.basicOpen r
  let B := AffineGroundSections K A U
  letI : IsLocalization.Away r B :=
    inferInstanceAs (IsLocalization.Away r ((Spec.structureSheaf A).presheaf.obj (op U)))
  let j : U ⟶ ⊤ := homOfLE le_top
  exact (derivationEquivOfIsLocalization (B := B) (Submonoid.powers r)).symm
    ((affineModuleRestrictionOverCoordinates K A M j).compDer d)

set_option maxHeartbeats 4400000 in
set_option backward.isDefEq.respectTransparency false in
/-- On coordinate functions the extension is the restriction of the
given global derivation. -/
theorem affinePrincipalDerivation_algebraMap (d : Derivation K A Γ(M, ⊤)) (r a : A) :
    affinePrincipalDerivation K A M d r
      (algebraMap A (AffineGroundSections K A (PrimeSpectrum.basicOpen r)) a) =
      M.presheaf.map ((homOfLE (le_top : PrimeSpectrum.basicOpen r ≤ ⊤)).op) (d a) := by
  let U := PrimeSpectrum.basicOpen r
  let B := AffineGroundSections K A U
  letI : IsLocalization.Away r B :=
    inferInstanceAs (IsLocalization.Away r ((Spec.structureSheaf A).presheaf.obj (op U)))
  let j : U ⟶ ⊤ := homOfLE le_top
  let E := derivationEquivOfIsLocalization (K := K) (B := B) (M := Γ(M, U)) (Submonoid.powers r)
  let d' := (affineModuleRestrictionOverCoordinates K A M j).compDer d
  have h := DFunLike.congr_fun (E.apply_symm_apply d') a
  exact h

end

end Uniruledness.AbelianCover
