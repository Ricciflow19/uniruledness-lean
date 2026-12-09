import Uniruledness.AbelianCover.ToricBoundaryLaurentSections

/-!
# Gluing the twisted boundary sections in their Laurent coordinates
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

variable (R : Type*) [CommRing R]

theorem boundarySectionOnTorus_injective (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (a : Fin 6) :
    Function.Injective (boundarySectionOnTorus R d i s a) :=
  AddMonoidAlgebra.mapDomain_injective (by
    intro m n h
    apply Subtype.ext
    exact (sectionWeight d i s).injective h)

@[simp]
theorem boundarySectionOnTorus_single (d : InvariantDivisor) (i : MaximalChart)
    (s : Finset (Fin 6)) (a : Fin 6) (m : boundaryFaceMonoid s a) (r : R) :
    boundarySectionOnTorus R d i s a (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single ((m.val : Character) - divisorLocalCharacter d i) r :=
  AddMonoidAlgebra.mapDomain_single

set_option backward.isDefEq.respectTransparency false in
theorem boundarySectionOnTorus_restrict (d : InvariantDivisor) (i : MaximalChart)
    {s t : Finset (Fin 6)} (h : t ⊆ s) (a : Fin 6) (x : BoundaryFaceRing R s a) :
    boundarySectionOnTorus R d i t a (restrictBoundaryFaceRing R h a x) =
      boundarySectionOnTorus R d i s a x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single m r =>
    change boundarySectionOnTorus R d i t a (AddMonoidAlgebra.mapDomain _
      (AddMonoidAlgebra.single m r)) = _
    rw [AddMonoidAlgebra.mapDomain_single, boundarySectionOnTorus_single, boundarySectionOnTorus_single]
    rfl

set_option backward.isDefEq.respectTransparency false in
/-- Reducing a Cartier transition onto the boundary gives the same
Laurent expansion as reading the section in the other chart frame. -/
theorem boundarySectionOnTorus_transition (d : InvariantDivisor) {i j : MaximalChart}
    {s : Finset (Fin 6)} (hi : s ⊆ chartFacets i) (hj : s ⊆ chartFacets j)
    {a : Fin 6} (ha : a ∈ s) (x : BoundaryFaceRing R s a) :
    boundarySectionOnTorus R d i s a
        (boundaryResidueMap R ha (divisorTransition R d hi hj : ChartRing R s) * x) =
      boundarySectionOnTorus R d j s a x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [mul_add, hx, hy]
  | single m r =>
    have hExp : rayPairing a (divisorLocalCharacter d i - divisorLocalCharacter d j) = 0 := by
      rw [map_sub, divisorLocalCharacter_pairing d i (hi ha), divisorLocalCharacter_pairing d j (hj ha),
        sub_self]
    rw [divisorTransition, characterUnit_val, boundaryResidueMap_single, dif_pos hExp,
      AddMonoidAlgebra.single_mul_single, one_mul, boundarySectionOnTorus_single, boundarySectionOnTorus_single]
    congr 1
    change divisorLocalCharacter d i - divisorLocalCharacter d j + (m.val : Character) -
      divisorLocalCharacter d i = (m.val : Character) - divisorLocalCharacter d j
    abel

abbrev BoundaryChart (a : Fin 6) := {i : MaximalChart // a ∈ chartFacets i}

/-- Compatible local sections of the restriction of the Cartier data to
the given toric boundary. -/
structure ToricBoundarySection (d : InvariantDivisor) (a : Fin 6) where
  onChart (i : BoundaryChart a) : BoundaryFaceRing R (chartFacets i.val) a
  compatible (i j : BoundaryChart a) :
    let s := chartFacets i.val ∩ chartFacets j.val
    let hi : s ⊆ chartFacets i.val := Finset.inter_subset_left
    let hj : s ⊆ chartFacets j.val := Finset.inter_subset_right
    let ha : a ∈ s := Finset.mem_inter.mpr ⟨i.property, j.property⟩
    boundaryResidueMap R ha (divisorTransition R d hi hj : ChartRing R s) *
        restrictBoundaryFaceRing R hj a (onChart j) =
      restrictBoundaryFaceRing R hi a (onChart i)

set_option backward.isDefEq.respectTransparency false in
theorem ToricBoundarySection.expansion_eq {d : InvariantDivisor} {a : Fin 6}
    (σ : ToricBoundarySection R d a) (i j : BoundaryChart a) :
    boundarySectionOnTorus R d i.val _ a (σ.onChart i) =
      boundarySectionOnTorus R d j.val _ a (σ.onChart j) := by
  let s := chartFacets i.val ∩ chartFacets j.val
  let hi : s ⊆ chartFacets i.val := Finset.inter_subset_left
  let hj : s ⊆ chartFacets j.val := Finset.inter_subset_right
  let ha : a ∈ s := Finset.mem_inter.mpr ⟨i.property, j.property⟩
  calc
    _ = boundarySectionOnTorus R d i.val s a (restrictBoundaryFaceRing R hi a (σ.onChart i)) :=
      (boundarySectionOnTorus_restrict R d i.val hi a (σ.onChart i)).symm
    _ = boundarySectionOnTorus R d i.val s a
        (boundaryResidueMap R ha (divisorTransition R d hi hj : ChartRing R s) *
          restrictBoundaryFaceRing R hj a (σ.onChart j)) :=
      congrArg (boundarySectionOnTorus R d i.val s a) (σ.compatible i j).symm
    _ = boundarySectionOnTorus R d j.val s a (restrictBoundaryFaceRing R hj a (σ.onChart j)) :=
      boundarySectionOnTorus_transition R d hi hj ha _
    _ = _ := boundarySectionOnTorus_restrict R d j.val hj a (σ.onChart j)

set_option backward.isDefEq.respectTransparency false in
/-- A Laurent polynomial with a regular boundary expression in every
containing chart glues to a compatible section of the twisted boundary. -/
theorem toricBoundarySection_exists_of_laurent {d : InvariantDivisor} {a : Fin 6}
    (f : TorusRing R) (h : ∀ i : BoundaryChart a,
      f ∈ Set.range (boundarySectionOnTorus R d i.val (chartFacets i.val) a)) :
    ∃ σ : ToricBoundarySection R d a, ∀ i : BoundaryChart a,
      boundarySectionOnTorus R d i.val _ a (σ.onChart i) = f := by
  choose x hx using h
  refine ⟨⟨x, fun i j => ?_⟩, hx⟩
  let s := chartFacets i.val ∩ chartFacets j.val
  let hi : s ⊆ chartFacets i.val := Finset.inter_subset_left
  let hj : s ⊆ chartFacets j.val := Finset.inter_subset_right
  let ha : a ∈ s := Finset.mem_inter.mpr ⟨i.property, j.property⟩
  apply boundarySectionOnTorus_injective R d i.val s a
  rw [boundarySectionOnTorus_transition R d hi hj ha,
    boundarySectionOnTorus_restrict R d j.val hj, boundarySectionOnTorus_restrict R d i.val hi, hx, hx]

end Uniruledness.AbelianCover
