import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Uniruledness.AppendixA.AffineSheafLocalization

/-!
# Presentations of sums of quasi-coherent modules on affine schemes
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

noncomputable section

variable (A : CommRingCat.{u})

set_option backward.isDefEq.respectTransparency false in
/-- A quasi-coherent sheaf on an affine scheme has a presentation on
the entire spectrum, obtained from its global section module. -/
def affineQuasicoherentPresentation (M : (Spec A).Modules) [M.IsQuasicoherent] : M.Presentation := by
  let F := tilde.functor A
  let P := (moduleSpecΓFunctor (R := A)).obj M
  let e : F.obj P ≅ M := asIso M.fromTildeΓ
  exact SheafOfModules.Presentation.ofIsIso e.hom
    (presentationTilde P Set.univ (by simp) _ (Submodule.span_eq _))

set_option maxHeartbeats 2900000 in
set_option backward.isDefEq.respectTransparency false in
/-- A sum of two quasi-coherent sheaves on an affine scheme is presented
by the sum of their affine section modules. -/
def affineQuasicoherentBiprodPresentation (M N : (Spec A).Modules) [M.IsQuasicoherent] [N.IsQuasicoherent] :
    (M ⊞ N).Presentation := by
  let F := tilde.functor A
  let P := (moduleSpecΓFunctor (R := A)).obj M
  let Q := (moduleSpecΓFunctor (R := A)).obj N
  let E : F.obj (P ⊞ Q) ≅ M ⊞ N :=
    F.mapIso (biprod.isoCoprod P Q) ≪≫ (PreservesColimitPair.iso F P Q).symm ≪≫
      (biprod.isoCoprod (F.obj P) (F.obj Q)).symm ≪≫ biprod.mapIso (asIso M.fromTildeΓ) (asIso N.fromTildeΓ)
  exact SheafOfModules.Presentation.ofIsIso E.hom
    (presentationTilde (P ⊞ Q) Set.univ (by simp) _ (Submodule.span_eq _))

end

end Uniruledness.AbelianCover
