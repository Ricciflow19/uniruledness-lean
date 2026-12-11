import Mathlib.AlgebraicGeometry.Morphisms.Immersion
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Closing local immersions over a separated base
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits

universe u

set_option backward.isDefEq.respectTransparency false in
/-- A map from a proper source to a separated target over the same base
is a closed immersion if its restrictions to an open target cover
are immersions. -/
theorem closedImmersion_of_proper_source_on_openCover {X Y S : Scheme.{u}}
    (x : X ⟶ S) (y : Y ⟶ S) (f : X ⟶ Y) (hf : f ≫ y = x)
    [IsProper x] [IsSeparated y] (C : Y.OpenCover)
    (h : ∀ i, IsImmersion (C.pullbackHom f i)) : IsClosedImmersion f := by
  letI : IsProper (f ≫ y) := hf.symm ▸ inferInstanceAs (IsProper x)
  letI : IsProper f := IsProper.of_comp f y
  apply (IsZariskiLocalAtTarget.iff_of_openCover (P := @IsClosedImmersion) C).mpr
  intro i
  let q := C.pullbackHom f i
  letI : IsImmersion q := h i
  letI : IsProper q := by
    unfold q Scheme.Cover.pullbackHom
    infer_instance
  exact IsClosedImmersion.of_isPreimmersion q q.isClosedMap.isClosed_range

end Uniruledness.AbelianCover
