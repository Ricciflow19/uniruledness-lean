import Uniruledness.AbelianCover.AffineOpenIdealCoordinates

/-!
# Factoring morphisms from reduced schemes using their support
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set

universe u

set_option backward.isDefEq.respectTransparency false in
/-- The kernel ideal of a quasi-compact morphism from a reduced
scheme is already radical. -/
theorem schemeHom_radical_ker_eq_of_reduced {X Y : Scheme.{u}} [IsReduced X]
    (f : X ⟶ Y) [QuasiCompact f] : f.ker.radical = f.ker := by
  ext U : 2
  rw [Scheme.IdealSheafData.radical_ideal, f.ker_apply]
  apply le_antisymm _ Ideal.le_radical
  intro x hx
  obtain ⟨n, hn⟩ := hx
  rw [RingHom.mem_ker, map_pow] at hn
  exact RingHom.mem_ker.mpr (isNilpotent_iff_eq_zero.mp ⟨n, hn⟩)

set_option backward.isDefEq.respectTransparency false in
/-- A morphism from a reduced scheme factors through a closed
immersion if its set-theoretic range lies in the closed subscheme. -/
theorem closedImmersion_exists_lift_of_range_subset {X Y Z : Scheme.{u}} [IsReduced X]
    (f : Y ⟶ Z) [IsClosedImmersion f] (g : X ⟶ Z) [QuasiCompact g]
    (h : range g ⊆ range f) :
    ∃ l : X ⟶ Y, l ≫ f = g := by
  have hSupport : g.ker.support ≤ f.ker.support := by
    change (g.ker.support : Set Z) ⊆ (f.ker.support : Set Z)
    rw [Scheme.Hom.support_ker, Scheme.Hom.support_ker]
    exact closure_mono h
  have hIdeal := Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.mp hSupport
  rw [Scheme.IdealSheafData.vanishingIdeal_support, schemeHom_radical_ker_eq_of_reduced] at hIdeal
  exact ⟨IsClosedImmersion.lift f g hIdeal, IsClosedImmersion.lift_fac f g hIdeal⟩

end Uniruledness.AbelianCover
