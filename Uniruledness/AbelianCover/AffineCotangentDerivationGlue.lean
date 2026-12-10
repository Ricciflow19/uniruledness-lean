import Uniruledness.AbelianCover.AffineCotangentDerivationGluedValues

/-!
# Global coordinate derivations extend to the affine structure sheaf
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

set_option maxHeartbeats 7600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The glued principal-open values define a relative derivation of the
whole affine structure sheaf. -/
def schemeAffineCotangentDerivationExtend (d : Derivation K A Γ(M, ⊤)) :
    SchemeCotangentSheafDerivation K (affineStructureMorph K A) M where
  d {U} := AddMonoidHom.mk'
    (affineDerivationGluedValue K A M d U.unop) (fun x y => by
      apply affineModuleSections_ext_basic A M
      intro r j
      rw [affineDerivationGluedValue_restrict_basic K A M d]
      change _ = (M.presheaf.map j.op).hom
        (affineDerivationGluedValue K A M d U.unop x + affineDerivationGluedValue K A M d U.unop y)
      rw [(M.presheaf.map j.op).hom.map_add, affineDerivationGluedValue_restrict_basic K A M d,
        affineDerivationGluedValue_restrict_basic K A M d]
      simp only [map_add])
  d_mul {U} x y := by
    let B := Γ(Spec A, U.unop)
    let N := Γ(M, U.unop)
    letI : Module B N := (M.val.obj U).isModule
    let g := affineDerivationGluedValue K A M d U.unop
    change affineDerivationGluedValue K A M d U.unop (x * y) =
      (x : B) • (g y : N) + (y : B) • (g x : N)
    apply affineModuleSections_ext_basic A M
    intro r j
    let V := PrimeSpectrum.basicOpen r
    let C := Γ(Spec A, V)
    let Q := Γ(M, V)
    letI : Module C Q := (M.val.obj (op V)).isModule
    rw [affineDerivationGluedValue_restrict_basic K A M d]
    change _ = (M.presheaf.map j.op ((x : B) • g y + (y : B) • g x) : Q)
    have hx := M.val.map_smul j.op x (g y)
    have hy := M.val.map_smul j.op y (g x)
    change (M.presheaf.map j.op ((x : B) • g y) : Q) =
      ((Spec A).presheaf.map j.op x : C) • (M.presheaf.map j.op (g y) : Q) at hx
    change (M.presheaf.map j.op ((y : B) • g x) : Q) =
      ((Spec A).presheaf.map j.op y : C) • (M.presheaf.map j.op (g x) : Q) at hy
    rw [(M.presheaf.map j.op).hom.map_add, hx, hy]
    change _ = ((Spec A).presheaf.map j.op x : C) •
        M.presheaf.map j.op (affineDerivationGluedValue K A M d U.unop y) +
      ((Spec A).presheaf.map j.op y : C) •
        M.presheaf.map j.op (affineDerivationGluedValue K A M d U.unop x)
    rw [affineDerivationGluedValue_restrict_basic K A M d,
      affineDerivationGluedValue_restrict_basic K A M d]
    rw [map_mul, Derivation.leibniz]
  d_map {U V} i x := by
    change affineDerivationGluedValue K A M d V.unop ((Spec A).presheaf.map i x) =
      M.presheaf.map i (affineDerivationGluedValue K A M d U.unop x)
    apply affineModuleSections_ext_basic A M
    intro r j
    rw [affineDerivationGluedValue_restrict_basic K A M d]
    let j' : PrimeSpectrum.basicOpen r ⟶ U.unop := j ≫ i.unop
    have hj : (j').op = i ≫ j.op := rfl
    have hm := ConcreteCategory.congr_hom (M.presheaf.map_comp i j.op)
      (affineDerivationGluedValue K A M d U.unop x)
    rw [← hm, ← hj, affineDerivationGluedValue_restrict_basic K A M d, hj,
      (Spec A).presheaf.map_comp i j.op, ConcreteCategory.comp_apply]
  d_app {U} k := by
    let f := affineStructureMorph K A
    change affineDerivationGluedValue K A M d U.unop (schemeSectionsGroundHom K f U.unop k) = 0
    apply affineModuleSections_ext_basic A M
    intro r j
    rw [affineDerivationGluedValue_restrict_basic K A M d]
    have h := ConcreteCategory.congr_hom (schemeSectionsGroundHom_naturality K f j.op) k
    change (Spec A).presheaf.map j.op (schemeSectionsGroundHom K f U.unop k) =
      schemeSectionsGroundHom K f (PrimeSpectrum.basicOpen r) k at h
    rw [h, (M.presheaf.map j.op).hom.map_zero]
    exact (affinePrincipalDerivation K A M d r).map_algebraMap k

set_option maxHeartbeats 5300000 in
set_option backward.isDefEq.respectTransparency false in
/-- The relative derivation extends the chosen coordinate-ring
derivation on global functions. -/
theorem schemeAffineCotangentDerivationExtend_top (d : Derivation K A Γ(M, ⊤)) (a : A) :
    (schemeAffineCotangentDerivationExtend K A M d).d ((Scheme.ΓSpecIso A).inv a) = d a := by
  change affineDerivationGluedValue K A M d ⊤ ((Scheme.ΓSpecIso A).inv a) = d a
  apply affineModuleSections_ext_basic A M
  intro r j
  rw [affineDerivationGluedValue_restrict_basic K A M d]
  have h : (Spec A).presheaf.map j.op ((Scheme.ΓSpecIso A).inv a) =
      algebraMap A (AffineGroundSections K A (PrimeSpectrum.basicOpen r)) a :=
    (ConcreteCategory.congr_hom (Scheme.toOpen_eq A (PrimeSpectrum.basicOpen r)) a).symm
  rw [h, affinePrincipalDerivation_algebraMap K A M d r a] <;> rfl

end

end Uniruledness.AbelianCover
