import Mathlib.LinearAlgebra.Dimension.Constructions
import Uniruledness.AbelianCover.ToricBoundarySectionsGluing

/-!
# Dimensions of compatible twisted sections on each toric boundary
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (K : Type*) [Field K]

/-- The Laurent space of boundary sections in the negative-H frame.
Allowed support is either the constant weight or the empty set. -/
noncomputable def toricBoundaryLaurentSpace (k : ℤ) (a : Fin 6) : Submodule K (TorusRing K) :=
  AddMonoidAlgebra.supported K K (if a = 0 ∨ k = 0 then {(0 : Character)} else ∅)

theorem mem_toricBoundaryLaurentSpace_iff (k : ℤ) (hk : 0 ≤ k) (a : Fin 6) (f : TorusRing K) :
    f ∈ toricBoundaryLaurentSpace K k a ↔
      ∀ i : BoundaryChart a,
        f ∈ Set.range (boundarySectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩)
          i.val (chartFacets i.val) a) := by
  have hSubtype :
      (∀ i : BoundaryChart a, f ∈ Set.range (boundarySectionOnTorus K
        (liftCoordinates ⟨0, 0, -k⟩) i.val (chartFacets i.val) a)) ↔
      ∀ i : MaximalChart, a ∈ chartFacets i →
        f ∈ Set.range (boundarySectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) i (chartFacets i) a) :=
    ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.property⟩
  rw [hSubtype, boundaryLaurentSection_negH_support_iff K k hk a, toricBoundaryLaurentSpace,
    AddMonoidAlgebra.mem_supported, Set.subset_def]
  by_cases h : a = 0 ∨ k = 0 <;> simp [h]

/-- The Laurent space is exactly the space of compatible local sections
of the twisted boundary chart rings. -/
theorem toricBoundaryLaurentSpace_iff_exists_section (k : ℤ) (hk : 0 ≤ k)
    (a : Fin 6) (f : TorusRing K) :
    f ∈ toricBoundaryLaurentSpace K k a ↔
      ∃ σ : ToricBoundarySection K (liftCoordinates ⟨0, 0, -k⟩) a,
        ∀ i : BoundaryChart a, boundarySectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩)
          i.val (chartFacets i.val) a (σ.onChart i) = f := by
  rw [mem_toricBoundaryLaurentSpace_iff K k hk a]
  exact ⟨toricBoundarySection_exists_of_laurent K f, fun ⟨σ, hσ⟩ i => ⟨σ.onChart i, hσ i⟩⟩

theorem toricBoundaryLaurentSpace_finrank (k : ℤ) (a : Fin 6) :
    Module.finrank K (toricBoundaryLaurentSpace K k a) = if a = 0 ∨ k = 0 then 1 else 0 := by
  classical
  by_cases h : a = 0 ∨ k = 0
  · rw [toricBoundaryLaurentSpace, if_pos h, if_pos h]
    let s : Set Character := {0}
    letI : Fintype s := (Set.finite_singleton (0 : Character)).fintype
    rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) s).finrank_eq, Module.finrank_finsupp_self]
    let e : s ≃ PUnit.{1} :=
      { toFun := fun _ => PUnit.unit
        invFun := fun _ => ⟨0, rfl⟩
        left_inv := fun m => Subtype.ext (show 0 = m.val from (show m.val = 0 from m.property).symm)
        right_inv := fun _ => Subsingleton.elim _ _ }
    exact (Fintype.card_congr e).trans (by decide)
  · rw [toricBoundaryLaurentSpace, if_neg h, if_neg h]
    let s : Set Character := ∅
    letI : Fintype s := Set.finite_empty.fintype
    rw [(AddMonoidAlgebra.supportedEquivFinsupp (R := K) (S := K) s).finrank_eq, Module.finrank_finsupp_self]
    exact Fintype.card_of_isEmpty

end Uniruledness.AbelianCover
