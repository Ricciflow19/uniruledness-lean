import Uniruledness.AbelianCover.FiniteTypeClosedPointDimension
import Uniruledness.AppendixA.BoundaryDivisors

/-!
# The reduced closure of an actual scheme point and its dimension
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order TopologicalSpace Uniruledness.AppendixA

noncomputable section

universe u

variable (X : Scheme.{u}) (x : X)

private def pointClosureSet : Closeds X := ⟨closure ({x} : Set X),isClosed_closure⟩

/-- The closed subscheme defined by the radical ideal of the closure
of the point. -/
def reducedPointClosure : Scheme.{u} :=
  (Scheme.IdealSheafData.vanishingIdeal (pointClosureSet X x)).subscheme

/-- Its genuine closed immersion into the original scheme. -/
def reducedPointClosureInclusion : reducedPointClosure X x ⟶ X :=
  (Scheme.IdealSheafData.vanishingIdeal (pointClosureSet X x)).subschemeι

instance reducedPointClosure_isClosedImmersion : IsClosedImmersion (reducedPointClosureInclusion X x) :=
  inferInstanceAs (IsClosedImmersion
    (Scheme.IdealSheafData.vanishingIdeal (pointClosureSet X x)).subschemeι)

/-- The image is exactly the topological closure of the point. -/
theorem reducedPointClosure_range :
    Set.range (reducedPointClosureInclusion X x) = closure ({x} : Set X) :=
  Scheme.IdealSheafData.range_subschemeι _

/-- A reduced point closure is integral. -/
theorem reducedPointClosure_isIntegral : IsIntegral (reducedPointClosure X x) := by
  let C := reducedPointClosure X x
  let c := reducedPointClosureInclusion X x
  have hIrred : IsIrreducible (Set.range c) := by
    rw [reducedPointClosure_range]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace (Set.range c) := Subtype.irreducibleSpace hIrred
  let e := c.isClosedEmbedding.isEmbedding.toHomeomorph
  exact (isIntegral_iff_irreducibleSpace_and_isReduced C).mpr
    ⟨e.irreducibleSpace_iff.mpr inferInstance,vanishingSubscheme_isReduced (pointClosureSet X x)⟩

/-- The generic point of a reduced point closure maps to that point. -/
theorem reducedPointClosure_genericPoint :
    letI := reducedPointClosure_isIntegral X x
    reducedPointClosureInclusion X x (genericPoint (reducedPointClosure X x)) = x := by
  let C := reducedPointClosure X x
  let c := reducedPointClosureInclusion X x
  letI : IsIntegral C := reducedPointClosure_isIntegral X x
  have h := (genericPoint_spec C).image c.continuous
  rw [Set.image_univ,c.isClosedEmbedding.isClosed_range.closure_eq,reducedPointClosure_range] at h
  exact h.eq isGenericPoint_closure

/-- A reduced point closure of a Noetherian scheme is Noetherian. -/
theorem reducedPointClosure_isNoetherian [IsNoetherian X] :
    IsNoetherian (reducedPointClosure X x) := by
  let c := reducedPointClosureInclusion X x
  letI := LocallyOfFiniteType.isLocallyNoetherian c
  letI := QuasiCompact.compactSpace_of_compactSpace c
  exact AlgebraicGeometry.IsNoetherian.mk

/-- If the point is not closed then its integral closure has a point
other than its generic point. -/
theorem reducedPointClosure_exists_nonGeneric (hx : ¬IsClosed ({x} : Set X)) :
    letI := reducedPointClosure_isIntegral X x
    ∃ y : reducedPointClosure X x, y ≠ genericPoint (reducedPointClosure X x) := by
  classical
  let C := reducedPointClosure X x
  let c := reducedPointClosureInclusion X x
  letI : IsIntegral C := reducedPointClosure_isIntegral X x
  by_contra! h
  have he : closure ({x} : Set X) = {x} := by
    apply le_antisymm ?_ subset_closure
    intro y hy
    have hRange : y ∈ Set.range c := (reducedPointClosure_range X x).symm ▸ hy
    obtain ⟨v,rfl⟩ := hRange
    change c v = x
    rw [h v,reducedPointClosure_genericPoint]
  exact hx (he ▸ isClosed_closure)

variable {X} [IsIntegral X]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A closed integral subscheme missing the ambient generic point
has dimension at least one less than the ambient dimension bound. -/
theorem closedImmersion_coheight_le_of_avoids_generic
    {C : Scheme.{u}} (c : C ⟶ X) [IsClosedImmersion c]
    (n : ℕ) (hDim : ∀ x : X, coheight x ≤ (n+1 : ℕ))
    (hGeneric : genericPoint X ∉ Set.range c) (y : C) : coheight y ≤ n := by
  have hc : StrictMono c := finiteSchemeMap_strictMono c
  apply coheight_le_iff.mpr
  intro s hs
  let q := s.map c hc
  have hLast : q.last < genericPoint X := by
    change c s.last < genericPoint X
    have hle := integralScheme_le_genericPoint X (c s.last)
    refine ⟨hle,fun hrev => hGeneric ⟨s.last,?_⟩⟩
    exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm
      (Scheme.le_iff_specializes.mp hle))
  let t := q.snoc (genericPoint X) hLast
  have ht : c y ≤ t.head := by
    rw [RelSeries.head_snoc]
    change c y ≤ c s.head
    exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp hs).map c.continuous)
  have hLen := (coheight_le_iff.mp (hDim (c y))) ht
  change ((s.length + 1 : ℕ) : ℕ∞) ≤ (n+1 : ℕ) at hLen
  have hNat : s.length+1 ≤ n+1 := by exact_mod_cast hLen
  exact_mod_cast (Nat.succ_le_succ_iff.mp hNat)

/-- In a bounded-dimensional integral scheme, the reduced closure of
a nongeneric point has dimension at most one less. -/
theorem reducedPointClosure_coheight_le_of_nonGeneric
    (n : ℕ) (hDim : ∀ x : X, coheight x ≤ (n+1 : ℕ))
    (hx : x ≠ genericPoint X) (y : reducedPointClosure X x) :
    coheight y ≤ n := by
  let c := reducedPointClosureInclusion X x
  apply closedImmersion_coheight_le_of_avoids_generic c n hDim ?_ y
  intro h
  rw [reducedPointClosure_range] at h
  have hle : genericPoint X ≤ x := Scheme.le_iff_specializes.mpr
    (specializes_iff_mem_closure.mpr h)
  exact hx (inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hle).antisymm
    (Scheme.le_iff_specializes.mp (integralScheme_le_genericPoint X x))))

end

end Uniruledness.AbelianCover
