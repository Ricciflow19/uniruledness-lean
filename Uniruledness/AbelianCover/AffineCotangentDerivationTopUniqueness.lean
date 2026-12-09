import Uniruledness.AbelianCover.AffineCotangentDerivationPrincipalCover
import Uniruledness.AbelianCover.AffineCotangentDerivationsLocalize
import Uniruledness.AbelianCover.SchemeCotangentAffinePrincipal

/-!
# Affine sheaf-valued derivations are determined by their global values
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite PresheafOfModulesOfCommRing

universe u

noncomputable section

variable (K : Type u) [CommRing K] (A : CommRingCat.{u}) [Algebra K A]

set_option maxHeartbeats 6600000 in
set_option backward.isDefEq.respectTransparency false in
/-- A relative derivation on the structure sheaf of an affine scheme
is uniquely determined by its values on global functions. -/
theorem schemeAffineCotangentDerivation_eq_of_top (M : (Spec A).Modules)
    (d e : SchemeCotangentSheafDerivation K (affineStructureMorph K A) M)
    (hTop : ∀ (x : Γ(Spec A, ⊤)), d.d x = e.d x) :
    d = e := by
  apply schemeAffineCotangentDerivation_eq_of_basicOpen K A M d e
  intro r x
  let U := PrimeSpectrum.basicOpen r
  let B := AffineGroundSections K A U
  let N := Γ(M, U)
  letI := affineGroundSectionsAlgebra K A U
  letI := affineGroundSectionsTower K A U
  letI : IsLocalization.Away r B :=
    inferInstanceAs (IsLocalization.Away r ((Spec.structureSheaf A).presheaf.obj (op U)))
  letI : Module B N := inferInstanceAs (Module Γ(Spec A, U) Γ(M, U))
  letI : Module A N := Module.compHom N (algebraMap A B)
  letI : Module K N := Module.compHom N (algebraMap K B)
  letI : IsScalarTower A B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K B N := IsScalarTower.of_algebraMap_smul (fun _ _ => rfl)
  letI : IsScalarTower K A N := by
    constructor
    intro k a x
    change algebraMap A B (k • a) • x = algebraMap K B k • (algebraMap A B a • x)
    rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply K A B, mul_smul]
  let du : Derivation K B N := d.app (op U)
  let eu : Derivation K B N := e.app (op U)
  have h : du.compAlgebraMap A = eu.compAlgebraMap A := by
    apply DFunLike.ext
    intro a
    let i : op (⊤ : (Spec A).Opens) ⟶ op U := (homOfLE (le_top : U ≤ ⊤)).op
    let b := (Scheme.ΓSpecIso A).inv a
    have hb : algebraMap A B a = (Spec A).presheaf.map i b :=
      ConcreteCategory.congr_hom (Scheme.toOpen_eq A U) a
    change (d.d (algebraMap A B a) : N) = e.d (algebraMap A B a)
    rw [hb]
    have hd := d.d_map i b
    have he := e.d_map i b
    change (d.d ((Spec A).presheaf.map i b) : N) = M.presheaf.map i (d.d b) at hd
    change (e.d ((Spec A).presheaf.map i b) : N) = M.presheaf.map i (e.d b) at he
    exact hd.trans ((congrArg (M.presheaf.map i) (hTop b)).trans he.symm)
  have heq := derivation_compAlgebraMap_injective_of_isLocalization (K := K) (M := N)
    (B := B) (Submonoid.powers r) h
  exact DFunLike.congr_fun heq x

end

end Uniruledness.AbelianCover
