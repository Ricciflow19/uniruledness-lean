import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.AlgebraicGeometry.Scheme

/-!
# Multiplicative transition functions on a scheme cover
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite

universe u v

noncomputable section

variable {K : Type u} [Field K] {X : Scheme.{u}}
variable (A : X.Opensᵒᵖ ⥤ CommAlgCat.{u} K)
variable {I : Type v} [DecidableEq I] (U : I → X.Opens)

abbrev CechSectionUnit (J : Finset I) := (A.obj (op (J.inf U)))ˣ

/-- Restriction of a unit to a smaller intersection. -/
def cechSectionUnitRes {J T : Finset I} (h : J ⊆ T) :
    CechSectionUnit A U J →* CechSectionUnit A U T :=
  Units.map (A.map (homOfLE (Finset.le_inf fun _ hi => Finset.inf_le (h hi))).op).hom.toMonoidHom

/-- Transition units on the pair intersections with the multiplicative
cocycle equation on the triple intersections. -/
structure CechUnitTransitions where
  unit (i j : I) : CechSectionUnit A U {i, j}
  cocycle (i j k : I) :
    cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit i j) *
      cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit j k) =
    cechSectionUnitRes A U (T := {i, j, k}) (by simp) (unit i k)

end

end Uniruledness.AbelianCover
