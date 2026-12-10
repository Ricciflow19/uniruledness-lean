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
    let g : B → N := affineDerivationGluedValue K A M d U.unop
    let x₀ : B := x
    let y₀ : B := y
    change g (x₀ * y₀) = x₀ • g y₀ + y₀ • g x₀
    apply affineModuleSections_ext_basic A M
    intro r j
    let V := PrimeSpectrum.basicOpen r
    let C := AffineGroundSections K A V
    let Q := Γ(M, V)
    letI : Module C Q := (M.val.obj (op V)).isModule
    letI : Module K Q := affineModuleSectionsOverGround K A M V
    let t : B →+* C := ((Spec A).presheaf.map j.op).hom
    let m : N →+ Q := (M.presheaf.map j.op).hom
    let dV : C → Q := affinePrincipalDerivation K A M d r
    have hr (z : B) : m (g z) = dV (t z) :=
      affineDerivationGluedValue_restrict_basic K A M d z r j
    have hx : m (x₀ • g y₀) = t x₀ • m (g y₀) := M.val.map_smul j.op x₀ (g y₀)
    have hy : m (y₀ • g x₀) = t y₀ • m (g x₀) := M.val.map_smul j.op y₀ (g x₀)
    change m (g (x₀ * y₀)) = m (x₀ • g y₀ + y₀ • g x₀)
    calc
      _ = dV (t (x₀ * y₀)) := hr _
      _ = dV (t x₀ * t y₀) := congrArg dV (t.map_mul x₀ y₀)
      _ = t x₀ • dV (t y₀) + t y₀ • dV (t x₀) :=
        (affinePrincipalDerivation K A M d r).leibniz (t x₀) (t y₀)
      _ = m (x₀ • g y₀) + m (y₀ • g x₀) := by rw [hx, hy, hr, hr]
      _ = _ := (m.map_add _ _).symm
  d_map {U V} i x := by
    change affineDerivationGluedValue K A M d V.unop ((Spec A).presheaf.map i x) =
      M.presheaf.map i (affineDerivationGluedValue K A M d U.unop x)
    apply affineModuleSections_ext_basic A M
    intro r j
    rw [affineDerivationGluedValue_restrict_basic K A M d]
    let j' : PrimeSpectrum.basicOpen r ⟶ U.unop := j ≫ i.unop
    have hj : (j').op = i ≫ j.op := rfl
    let y := affineDerivationGluedValue K A M d U.unop x
    have hm : M.presheaf.map (i ≫ j.op) y = M.presheaf.map j.op (M.presheaf.map i y) :=
      ConcreteCategory.congr_hom (M.presheaf.map_comp i j.op) y
    have hx : (Spec A).presheaf.map j'.op x =
        (Spec A).presheaf.map j.op ((Spec A).presheaf.map i x) := by
      rw [hj]
      exact ConcreteCategory.congr_hom ((Spec A).presheaf.map_comp i j.op) x
    calc
      _ = affinePrincipalDerivation K A M d r ((Spec A).presheaf.map j'.op x) :=
        congrArg (fun z : AffineGroundSections K A (PrimeSpectrum.basicOpen r) =>
          affinePrincipalDerivation K A M d r z) hx.symm
      _ = M.presheaf.map j'.op y := (affineDerivationGluedValue_restrict_basic K A M d x r j').symm
      _ = _ := by
        rw [hj]
        exact hm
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
    let V := PrimeSpectrum.basicOpen r
    let B := AffineGroundSections K A V
    let N := Γ(M, V)
    letI : Module B N := (M.val.obj (op V)).isModule
    letI : Module K N := affineModuleSectionsOverGround K A M V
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
