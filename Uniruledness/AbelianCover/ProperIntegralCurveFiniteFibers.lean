import Uniruledness.AbelianCover.DominantFunctionFieldPullback
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Finiteness of fibers of proper dominant morphisms of integral curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

noncomputable section

universe u

variable (X : Scheme.{u}) [IsIntegral X]

/-- The actual generic point is above every point in the
specialization order. -/
theorem integralScheme_le_genericPoint (x : X) : x ≤ genericPoint X :=
  Scheme.le_iff_specializes.mpr ((genericPoint_spec X).specializes (Set.mem_univ x))

/-- Every nongeneric point of an integral scheme of dimension at most
one has codimension one. -/
theorem integralCurve_nonGeneric_coheight_one
    (hDim : ∀ x : X, coheight x ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    coheight x = 1 := by
  have hzero : coheight (genericPoint X) = 0 := coheight_eq_zero.mpr
    (fun y _ => integralScheme_le_genericPoint X y)
  have hle' := integralScheme_le_genericPoint X x
  have hlt : x < genericPoint X := by
    refine ⟨hle',fun hrev => hx ?_⟩
    exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm
      (Scheme.le_iff_specializes.mp hle'))
  have hle := coheight_add_one_le hlt
  rw [hzero, zero_add] at hle
  exact le_antisymm (hDim x) hle

/-- A nongeneric point of an integral curve is closed. -/
theorem integralCurve_nonGeneric_isClosed
    (hDim : ∀ x : X, coheight x ≤ 1) (x : X) (hx : x ≠ genericPoint X) :
    IsClosed ({x} : Set X) := by
  have he : closure ({x} : Set X) = {x} := by
    apply le_antisymm ?_ subset_closure
    intro y hy
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    have hyx : y ≤ x := Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr hy)
    have hlt : y < x := by
      refine ⟨hyx,fun hrev => hne ?_⟩
      exact inseparable_iff_eq.mp ((Scheme.le_iff_specializes.mp hrev).antisymm
        (Scheme.le_iff_specializes.mp hyx))
    have hle := coheight_add_one_le hlt
    rw [integralCurve_nonGeneric_coheight_one X hDim x hx] at hle
    have hbad := hle.trans (hDim y)
    norm_num at hbad
  rw [← he]
  exact isClosed_closure

variable {X} {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian X]
  (f : X ⟶ Y) [IsProper f] [IsDominant f]

/-- Proper dominant maps between integral curves have finite fibers.
The target is assumed to be a curve with a point other than its
generic point. -/
theorem properDominantIntegralCurve_finite_fibers
    (hX : ∀ x : X, coheight x ≤ 1)
    (hY : ∀ y : Y, coheight y ≤ 1)
    (hYnontrivial : ∃ y : Y, y ≠ genericPoint Y) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  have hη := dominant_genericPoint_eq f
  have hYnClosed : ¬ IsClosed ({genericPoint Y} : Set Y) := by
    intro hC
    obtain ⟨z,hz⟩ := hYnontrivial
    have hclose : closure ({genericPoint Y} : Set Y) = Set.univ := genericPoint_spec Y
    rw [hC.closure_eq] at hclose
    have hm : z ∈ ({genericPoint Y} : Set Y) := hclose.symm ▸ Set.mem_univ z
    exact hz (Set.mem_singleton_iff.mp hm)
  by_cases hy : y = genericPoint Y
  · subst y
    apply (Set.finite_singleton (genericPoint X)).subset
    intro x hx
    apply Set.mem_singleton_iff.mpr
    by_contra hne
    have hC := f.isClosedMap ({x} : Set X) (integralCurve_nonGeneric_isClosed X hX x hne)
    have he : f x = genericPoint Y := Set.mem_singleton_iff.mp hx
    rw [Set.image_singleton, he] at hC
    exact hYnClosed hC
  · let P := f ⁻¹' ({y} : Set Y)
    have hC : IsClosed P := (integralCurve_nonGeneric_isClosed Y hY y hy).preimage f.continuous
    have hclosure : closure P ≠ Set.univ := by
      rw [hC.closure_eq]
      intro hP
      have hm : genericPoint X ∈ P := hP.symm ▸ Set.mem_univ _
      exact hy ((Set.mem_singleton_iff.mp hm).symm.trans hη)
    letI : QuasiSober P := hC.isClosedEmbedding_subtypeVal.quasiSober
    apply (NoetherianSpace.finite_coheight_one_of_closure_ne_univ hclosure).subset
    intro x hx
    refine ⟨hx, integralCurve_nonGeneric_coheight_one X hX x ?_⟩
    intro hxη
    subst x
    exact hy ((Set.mem_singleton_iff.mp hx).symm.trans hη)

end

end Uniruledness.AbelianCover
