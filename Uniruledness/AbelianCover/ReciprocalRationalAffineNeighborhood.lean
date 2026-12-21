import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.AffineScheme
import Mathlib.RingTheory.Valuation.ValuationRing

/-!
# Local affine representations of a rational parameter or its reciprocal
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

/-- An affine neighborhood of a point on which a rational parameter,
or its inverse, is represented by an actual section. -/
structure ReciprocalRationalAffineNeighborhood (X : Scheme.{u}) [IsIntegral X]
    (v : X.functionField) (x : X) where
  U : X.Opens
  mem : x ∈ U
  affine : IsAffineOpen U
  side : Fin 2
  value : Γ(X,U)
  value_eq : letI : Nonempty U := ⟨⟨x,mem⟩⟩
    X.germToFunctionField U value = if side = 0 then v else v⁻¹

variable (X : Scheme.{u}) [IsIntegral X] (v : X.functionField)

/-- If the stalk at a point is a valuation ring, either the parameter
or its reciprocal has an actual affine representative near the point. -/
theorem reciprocalRationalAffineNeighborhood_nonempty (x : X)
    (h : ValuationRing (X.presheaf.stalk x)) :
    Nonempty (ReciprocalRationalAffineNeighborhood X v x) := by
  let R := X.presheaf.stalk x
  letI : ValuationRing R := h
  have hx := (ValuationRing.iff_isInteger_or_isInteger R X.functionField).mp h v
  rcases hx with ⟨a,ha⟩ | ⟨a,ha⟩
  · obtain ⟨U,hU,hAffine,b,hb⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf x a
    letI : Nonempty U := ⟨⟨x,hU⟩⟩
    refine ⟨⟨U,hU,hAffine,0,b,?_⟩⟩
    simp only [if_pos rfl]
    rw [← X.algebraMap_germ_eq_germToFunctionField hU b, hb]
    exact ha
  · obtain ⟨U,hU,hAffine,b,hb⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens X.presheaf x a
    letI : Nonempty U := ⟨⟨x,hU⟩⟩
    refine ⟨⟨U,hU,hAffine,1,b,?_⟩⟩
    simp only [if_neg (by decide : (1 : Fin 2) ≠ 0)]
    rw [← X.algebraMap_germ_eq_germToFunctionField hU b, hb]
    exact ha

end

end Uniruledness.AbelianCover
