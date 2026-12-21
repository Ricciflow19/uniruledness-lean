import Uniruledness.AbelianCover.ProperIntegralCurvePrincipalDegree
import Uniruledness.AppendixA.CartierWeilComparison

/-!
# Actual algebraic zero-cycles supported at closed points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (X : Scheme.{u})

/-- The subgroup of algebraic cycles supported at genuine closed points. -/
def geometricZeroCycles : AddSubgroup (AlgebraicCycle X ℤ) where
  carrier := {D | ∀ x : X, D x ≠ 0 → IsClosed ({x} : Set X)}
  zero_mem' := by
    intro x hx
    exact (hx rfl).elim
  add_mem' := by
    intro D E hD hE x hx
    by_cases hd : D x = 0
    · apply hE x
      intro he
      apply hx
      change D x + E x = 0
      rw [hd,he,add_zero]
    · exact hD x hd
  neg_mem' := by
    intro D hD x hx
    apply hD x
    intro he
    apply hx
    change -D x = 0
    rw [he,neg_zero]

open Classical in
/-- The algebraic point cycle of a closed point. -/
def geometricPointCycle (x : X) (hx : IsClosed ({x} : Set X)) : geometricZeroCycles X :=
  ⟨Function.locallyFinsuppWithin.single x 1, by
    intro y hy
    by_cases h : y = x
    · exact h.symm ▸ hx
    · exact (hy (by simp [Function.locallyFinsuppWithin.single_apply,h])).elim⟩

/-- Every principal divisor on an integral curve of dimension at
most one is supported at its closed points. -/
theorem principalCycle_mem_geometricZeroCycles [IsIntegral X] [IsNoetherian X]
    (hDim : ∀ x : X, coheight x ≤ 1) (v : X.functionField) :
    rationalFunctionCycle v ∈ geometricZeroCycles X := by
  intro x hx
  change Scheme.ord v x ≠ 0 at hx
  apply integralCurve_nonGeneric_isClosed X hDim x
  intro h
  have hη : coheight (genericPoint X) = 0 := coheight_eq_zero.mpr
    (fun y _ => integralScheme_le_genericPoint X y)
  apply hx
  rw [h,Scheme.ord_eq_zero_of_coheight_neq_one (hη ▸ zero_ne_one)]

variable {X} {Y : Scheme.{u}} (g : X ⟶ Y) [IsClosedImmersion g] [CompactSpace X]

/-- Pushing an algebraic cycle along a closed immersion preserves
its coefficient at the corresponding point. -/
theorem closedImmersion_cycle_map_apply_image
    (hDegree : ∀ x : X, g.residueDegree x = 1) (D : AlgebraicCycle X ℤ) (x : X) :
    AlgebraicCycle.map g (fun _ => ()) (fun _ => ()) D (g x) = D x := by
  change (∑ᶠ y ∈ g ⁻¹' {g x}, D y * (AlgebraicCycle.mapCoeff g (fun _ => ()) (fun _ => ()) y : ℤ)) = _
  have h : g ⁻¹' {g x} = {x} := by
    ext y
    exact g.isClosedEmbedding.injective.eq_iff
  rw [h,finsum_mem_singleton]
  simp [AlgebraicCycle.mapCoeff,hDegree]

/-- The pushforward coefficient is zero away from the image. -/
theorem closedImmersion_cycle_map_apply_outside (D : AlgebraicCycle X ℤ) (y : Y)
    (hy : y ∉ Set.range g) :
    AlgebraicCycle.map g (fun _ => ()) (fun _ => ()) D y = 0 := by
  change (∑ᶠ x ∈ g ⁻¹' {y}, D x * (AlgebraicCycle.mapCoeff g (fun _ => ()) (fun _ => ()) x : ℤ)) = 0
  have he : g ⁻¹' {y} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact hy ⟨x,hx⟩
  simp [he]

/-- A closed immersion takes zero-cycles to zero-cycles. -/
theorem closedImmersion_cycle_map_mem_geometricZeroCycles
    (hDegree : ∀ x : X, g.residueDegree x = 1)
    (D : AlgebraicCycle X ℤ) (hD : D ∈ geometricZeroCycles X) :
    AlgebraicCycle.map g (fun _ => ()) (fun _ => ()) D ∈ geometricZeroCycles Y := by
  intro y hy
  by_cases h : y ∈ Set.range g
  · obtain ⟨x,rfl⟩ := h
    have hx : D x ≠ 0 := fun hd => hy ((closedImmersion_cycle_map_apply_image g hDegree D x).trans hd)
    have hC := g.isClosedMap {x} (hD x hx)
    rw [Set.image_singleton] at hC
    exact hC
  · exact (hy (closedImmersion_cycle_map_apply_outside g D y h)).elim

variable (K : Type u) [Field K] [IsAlgClosed K]
variable [IsIntegral Y] [IsNoetherian Y]
  (f : Y ⟶ Spec (CommRingCat.of K)) [LocallyOfFiniteType f]

/-- On any projective scheme over an algebraically closed field,
a closed-point cycle has ordinary degree equal to its coefficient sum. -/
theorem geometricZeroCycle_degree_eq_finsum
    (D : AlgebraicCycle Y ℤ) (hD : D ∈ geometricZeroCycles Y) :
    AlgebraicCycle.degree f D = ∑ᶠ y : Y, D y := by
  rw [AlgebraicCycle.degree_apply]
  apply finsum_congr
  intro y
  by_cases hy : D y = 0
  · rw [hy,smul_zero]
  · rw [closedPoint_geometric_residueDegree_one K f y (hD y hy),one_nsmul]

open Classical in
/-- The degree of a single closed point is one. -/
theorem geometricPointCycle_degree (y : Y) (hy : IsClosed ({y} : Set Y)) :
    AlgebraicCycle.degree f (geometricPointCycle Y y hy).val = 1 := by
  have h := closedPoint_geometric_residueDegree_one K f y hy
  simp [geometricPointCycle,h]

end

end Uniruledness.AbelianCover
