import Uniruledness.AbelianCover.FramedGlobalSectionCartier

/-!
# The regular coefficients of global sections in line frames
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Opposite Uniruledness.AppendixA

noncomputable section

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

universe u v

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens} (E : SchemeLineFrame M U)

/-- The unique regular coefficient of the restriction of a global
section in a chosen line frame. -/
def lineFrameGlobalCoefficient (s : Γ(M,⊤)) : Γ(X,U) :=
  ((E.isGenerator U le_rfl).surjective (moduleSectionRestriction M (le_top : U ≤ ⊤) s)).choose

theorem lineFrameGlobalCoefficient_spec (s : Γ(M,⊤)) :
    lineFrameGlobalCoefficient E s • E.sectionValue = moduleSectionRestriction M (le_top : U ≤ ⊤) s := by
  have h := ((E.isGenerator U le_rfl).surjective (moduleSectionRestriction M (le_top : U ≤ ⊤) s)).choose_spec
  change lineFrameGlobalCoefficient E s • moduleSectionRestriction M (le_rfl : U ≤ U) E.sectionValue = _ at h
  simpa [moduleSectionRestriction] using h

theorem lineFrameGlobalCoefficient_eq (s : Γ(M,⊤)) (a : Γ(X,U))
    (h : a • E.sectionValue = moduleSectionRestriction M (le_top : U ≤ ⊤) s) :
    lineFrameGlobalCoefficient E s = a := by
  apply (E.isGenerator U le_rfl).injective
  simpa [moduleSectionRestriction] using (lineFrameGlobalCoefficient_spec E s).trans h.symm

theorem lineFrameGlobalCoefficient_add (s t : Γ(M,⊤)) :
    lineFrameGlobalCoefficient E (s+t) = lineFrameGlobalCoefficient E s + lineFrameGlobalCoefficient E t := by
  apply lineFrameGlobalCoefficient_eq
  rw [add_smul,lineFrameGlobalCoefficient_spec,lineFrameGlobalCoefficient_spec]
  exact (map_add (ConcreteCategory.hom (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op)) s t).symm

theorem lineFrameGlobalCoefficient_zero : lineFrameGlobalCoefficient E 0 = 0 := by
  apply lineFrameGlobalCoefficient_eq
  rw [zero_smul]
  exact (map_zero (ConcreteCategory.hom (M.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op))).symm

theorem lineFrameGlobalCoefficient_smul (a : Γ(X,⊤)) (s : Γ(M,⊤)) :
    lineFrameGlobalCoefficient E (a • s) =
      X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op a * lineFrameGlobalCoefficient E s := by
  apply lineFrameGlobalCoefficient_eq
  rw [mul_smul,lineFrameGlobalCoefficient_spec]
  exact (M.val.map_smul (homOfLE (le_top : U ≤ ⊤)).op a s).symm

variable (M)

variable [IsIntegral X]

/-- The rational Cartier equations constructed from frames are the
generic values of their regular section coefficients. -/
theorem framedGlobalSectionCartier_equation_eq_coefficient {I : Type v}
    (U : I → X.Opens) (E : ∀ i, SchemeLineFrame M (U i)) (hU : iSup U = ⊤)
    [∀ i, Nonempty (U i)] (s : Γ(M,⊤)) (hs : s ≠ 0) (i : I) :
    ((framedGlobalSectionCartier U E hU s hs).equation i : X.functionField) =
      X.germToFunctionField (U i) (lineFrameGlobalCoefficient (E i) s) := rfl

end

end Uniruledness.AbelianCover
