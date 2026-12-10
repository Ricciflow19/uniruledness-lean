import Uniruledness.AbelianCover.AffineCotangentDerivationEquivalence
import Uniruledness.AbelianCover.AffineCotangentSheaf
import Uniruledness.AbelianCover.RepresentableHomEquiv

/-!
# The relative cotangent sheaf on an affine spectrum is tilde of differentials
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite KaehlerDifferential PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

attribute [local instance] affineModuleSectionsOverCoordinates affineModuleSectionsOverGround

local instance affineCotangentGlobalCoordinateTower (M : (Spec A).Modules) :
    IsScalarTower K A Γ(M, ⊤) := affineModuleSectionsCoordinateTower K A M ⊤

private abbrev C := schemeRelativeCotangentSheaf K (affineStructureMorph K A)

set_option maxHeartbeats 3800000 in
set_option backward.isDefEq.respectTransparency false in
private def affineCotangentGlobalModuleEquiv (M : (Spec A).Modules) :
    Γ(M, ⊤) ≃ₗ[A] ((moduleSpecΓFunctor (R := A)).obj M) where
  toFun := fun x => x
  invFun := fun x => x
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  map_add' := fun _ _ => rfl
  map_smul' := fun a x => by
    let B := AffineGroundSections K A ⊤
    let N := Γ(M, ⊤)
    letI : Algebra A B := affineGroundSectionsAlgebra K A ⊤
    letI : Module B N := (M.val.obj (op ⊤)).isModule
    change (algebraMap A B a) • (x : N) = ((Scheme.ΓSpecIso A).inv a : B) • x
    rw [affineGroundSections_algebraMap_top K A]

set_option maxHeartbeats 4800000 in
set_option backward.isDefEq.respectTransparency false in
private def affineCotangentCoordinateHomEquiv (M : (Spec A).Modules) :
    (Ω[A⁄K] →ₗ[A] Γ(M, ⊤)) ≃
      (ModuleCat.of A Ω[A⁄K] ⟶ (moduleSpecΓFunctor (R := A)).obj M) where
  toFun g := by
    let N := (moduleSpecΓFunctor (R := A)).obj M
    letI : Module A N := N.isModule
    exact ModuleCat.ofHom (Y := N) ((affineCotangentGlobalModuleEquiv K A M).toLinearMap.comp g)
  invFun g := (affineCotangentGlobalModuleEquiv K A M).symm.toLinearMap.comp g.hom
  left_inv g := by
    apply LinearMap.ext
    intro x
    exact (affineCotangentGlobalModuleEquiv K A M).symm_apply_apply (g x)
  right_inv g := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact (affineCotangentGlobalModuleEquiv K A M).apply_symm_apply (g x)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private def affineCotangentHomEquiv (M : (Spec A).Modules) :
    (C K A ⟶ M) ≃ (affineCotangentSheaf K A ⟶ M) :=
  (schemeCotangentSheafHomEquivDerivation K (affineStructureMorph K A) M).trans
    ((schemeAffineCotangentDerivationEquiv K A M).trans
      (((KaehlerDifferential.linearMapEquivDerivation K A).symm.toEquiv).trans
        ((affineCotangentCoordinateHomEquiv K A M).trans
          ((tilde.adjunction (R := A)).homEquiv (ModuleCat.of A Ω[A⁄K]) M).symm)))

set_option maxHeartbeats 5500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineCotangentHomEquiv_apply_derivative (M : (Spec A).Modules)
    (g : C K A ⟶ M) (a : A) :
    ((tilde.adjunction (R := A)).homEquiv (ModuleCat.of A Ω[A⁄K]) M
      (affineCotangentHomEquiv K A M g)) (D K A a) =
    (schemeCotangentSheafHomEquivDerivation K (affineStructureMorph K A) M g).d
      ((Scheme.ΓSpecIso A).inv a) := by
  let d := schemeCotangentSheafHomEquivDerivation K (affineStructureMorph K A) M g
  let e := schemeAffineCotangentDerivationCoordinates K A M d
  let Φ := (tilde.adjunction (R := A)).homEquiv (ModuleCat.of A Ω[A⁄K]) M
  let ψ := affineCotangentCoordinateHomEquiv K A M e.liftKaehlerDifferential
  change (Φ (Φ.symm ψ)) (D K A a) = d.d ((Scheme.ΓSpecIso A).inv a)
  calc
    _ = ψ (D K A a) := ConcreteCategory.congr_hom (Φ.apply_symm_apply ψ) _
    _ = e.liftKaehlerDifferential (D K A a) := rfl
    _ = _ := (e.liftKaehlerDifferential_comp_D a).trans
      (schemeAffineCotangentDerivationCoordinates_apply K A M d a)

set_option maxHeartbeats 6000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem relativeCotangentSheafHomDerivation_comp
    {M N : (Spec A).Modules} (g : C K A ⟶ M) (p : M ⟶ N)
    (U : (Spec A).Opens) (x : Γ(Spec A, U)) :
    (schemeCotangentSheafHomEquivDerivation K (affineStructureMorph K A) N (g ≫ p)).d x =
      p.app U ((schemeCotangentSheafHomEquivDerivation K (affineStructureMorph K A) M g).d x) := by
  let S := (Spec A).ringCatSheaf
  let J := PresheafOfModules.sheafificationAdjunction (R := S) (𝟙 S.obj)
  let F := schemeRelativeCotangentPresheaf K (affineStructureMorph K A)
  have h := J.homEquiv_naturality_right (X := F) g p
  change ((schemeRelativeCotangentDerivation K (affineStructureMorph K A)).postcomp
      (J.homEquiv F N (g ≫ p))).d x = _
  rw [h] <;> rfl

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem affineCotangentHomEquiv_natural {M N : (Spec A).Modules}
    (g : C K A ⟶ M) (p : M ⟶ N) :
    affineCotangentHomEquiv K A N (g ≫ p) = affineCotangentHomEquiv K A M g ≫ p := by
  let J := tilde.adjunction (R := A)
  let P := ModuleCat.of A Ω[A⁄K]
  let Q := (moduleSpecΓFunctor (R := A)).obj N
  letI : Module K Q := Module.compHom Q (algebraMap K A)
  letI : IsScalarTower K A Q := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  apply (J.homEquiv P N).injective
  rw [J.homEquiv_naturality_right]
  apply ModuleCat.hom_ext
  apply Derivation.liftKaehlerDifferential_unique
  apply DFunLike.ext
  intro a
  change (J.homEquiv P N (affineCotangentHomEquiv K A N (g ≫ p))) (D K A a) =
    p.app ⊤ ((J.homEquiv P M (affineCotangentHomEquiv K A M g)) (D K A a))
  rw [affineCotangentHomEquiv_apply_derivative, affineCotangentHomEquiv_apply_derivative,
    relativeCotangentSheafHomDerivation_comp]

set_option maxHeartbeats 7000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The sheafified module of relative differentials on an affine
spectrum is its usual quasi-coherent cotangent module. -/
def schemeAffineCotangentSheafIso :
    schemeRelativeCotangentSheaf K (affineStructureMorph K A) ≅ affineCotangentSheaf K A :=
  (representableHomEquivIso (affineCotangentHomEquiv K A)
    (fun g p => affineCotangentHomEquiv_natural K A g p)).symm

set_option maxHeartbeats 6100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The affine comparison identifies the derivative of a coordinate
function with its image under the universal sheaf derivation. -/
theorem schemeAffineCotangentSheafIso_inv_derivative (a : A) :
    (schemeAffineCotangentSheafIso K A).inv.app ⊤
      (affineCotangentSheafSectionsEquiv K A (D K A a)) =
      (schemeCotangentSheafUniversalDerivation K (affineStructureMorph K A)).d ((Scheme.ΓSpecIso A).inv a) := by
  have h : (schemeAffineCotangentSheafIso K A).inv =
      affineCotangentHomEquiv K A (C K A) (𝟙 _) := rfl
  have he := affineCotangentHomEquiv_apply_derivative K A (C K A) (𝟙 _) a
  rw [← h, Adjunction.homEquiv_unit] at he
  exact he

instance schemeAffineCotangentSheaf_isQuasicoherent :
    (schemeRelativeCotangentSheaf K (affineStructureMorph K A)).IsQuasicoherent :=
  (SheafOfModules.isQuasicoherent (Spec A).ringCatSheaf).prop_of_iso
    (schemeAffineCotangentSheafIso K A).symm inferInstance

end

end Uniruledness.AbelianCover
