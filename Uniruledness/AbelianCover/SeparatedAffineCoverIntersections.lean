import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-!
# Finite affine intersections over an affine base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Any nonempty finite intersection of affine opens in a separated
scheme over an affine base is affine. -/
theorem isAffineOpen_finsetInf_of_separated {X Y : Scheme.{u}} [IsAffine Y]
    (f : X ⟶ Y) [IsSeparated f] {I : Type*} (U : I → X.Opens)
    (hU : ∀ i, IsAffineOpen (U i)) (J : Finset I) (hJ : J.Nonempty) :
    IsAffineOpen (J.inf U) := by
  classical
  have hInf (V W : X.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W) :
      IsAffineOpen (V ⊓ W) :=
    (isAffineHom_diagonal_iff (f := f)).mp inferInstance
      ⊤ (isAffineOpen_top _) V (by simp) W (by simp) hV hW
  induction J using Finset.induction_on with
  | empty => simp at hJ
  | @insert i J hi ih =>
    rw [Finset.inf_insert]
    rcases J.eq_empty_or_nonempty with rfl | h
    · simpa only [Finset.inf_empty, inf_top_eq] using hU i
    · exact hInf _ _ (hU i) (ih h)

end Uniruledness.AbelianCover
