import Uniruledness.AbelianCover.ExplicitComplexKummerGeometry
import Uniruledness.AppendixA.WallCurveProper

/-!
# Closed integral lifts of the toric wall curves
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Scheme.Pullback
open Uniruledness.AppendixA

noncomputable section

universe u

set_option maxHeartbeats 7300000 in
set_option backward.isDefEq.respectTransparency false in
/-- In a finite map, the reduced closure of a point over the generic
point of an integral target is a closed integral subscheme finite
and surjective over that target. -/
theorem exists_integralClosedSubscheme_finiteSurjective {Y W : Scheme.{u}}
    [IsIntegral W] (q : Y ⟶ W) [IsFinite q]
    (hq : ∃ y : Y, q y = genericPoint W) :
    ∃ (D : Scheme.{u}) (i : D ⟶ Y), IsIntegral D ∧ IsClosedImmersion i ∧
      IsFinite (i ≫ q) ∧ Function.Surjective (i ≫ q) := by
  obtain ⟨y, hy⟩ := hq
  let S : Closeds Y := ⟨closure ({y} : Set Y), isClosed_closure⟩
  let I := Scheme.IdealSheafData.vanishingIdeal S
  let D := I.subscheme
  let i := I.subschemeι
  have hRange : Set.range i = closure ({y} : Set Y) := Scheme.IdealSheafData.range_subschemeι I
  have hIrred : IsIrreducible (Set.range i) := by
    rw [hRange]
    exact isIrreducible_singleton.closure
  letI : IrreducibleSpace (Set.range i) := Subtype.irreducibleSpace hIrred
  let e := i.isClosedEmbedding.isEmbedding.toHomeomorph
  have hIntegral : IsIntegral D := (isIntegral_iff_irreducibleSpace_and_isReduced D).mpr
    ⟨e.irreducibleSpace_iff.mpr inferInstance, vanishingSubscheme_isReduced S⟩
  let d := i ≫ q
  have hGeneric : genericPoint W ∈ Set.range d := by
    have hY : y ∈ Set.range i := by
      rw [hRange]
      exact subset_closure (Set.mem_singleton y)
    obtain ⟨x, hx⟩ := hY
    exact ⟨x, (congrArg q hx).trans hy⟩
  have hClosed : IsClosed (Set.range d) := d.isClosedMap.isClosed_range
  have hAll : Set.range d = Set.univ := by
    apply Set.eq_univ_of_univ_subset
    rw [← (genericPoint_spec W).def]
    exact closure_minimal (Set.singleton_subset_iff.mpr hGeneric) hClosed
  exact ⟨D, i, hIntegral, inferInstance, inferInstance, Set.range_eq_univ.mp hAll⟩

set_option maxHeartbeats 7700000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every closed integral subscheme of the target of a finite
surjective morphism has a closed integral lift mapping onto it. -/
theorem exists_integralClosedLift {Y W X : Scheme.{u}} [IsIntegral W]
    (p : Y ⟶ X) [IsFinite p] (hp : Function.Surjective p)
    (j : W ⟶ X) [IsClosedImmersion j] :
    ∃ (D : Scheme.{u}) (i : D ⟶ Y) (d : D ⟶ W), IsIntegral D ∧ IsClosedImmersion i ∧
      IsFinite d ∧ Function.Surjective d ∧ i ≫ p = d ≫ j := by
  let w := genericPoint W
  obtain ⟨y, hy⟩ := hp (j w)
  obtain ⟨t, ht₁, ht₂⟩ := exists_preimage_pullback y w hy
  obtain ⟨D, k, hD, hk, hFinite, hSurj⟩ :=
    exists_integralClosedSubscheme_finiteSurjective (pullback.snd p j) ⟨t, ht₂⟩
  letI : IsClosedImmersion k := hk
  refine ⟨D, k ≫ pullback.fst p j, k ≫ pullback.snd p j, hD, inferInstance, hFinite, hSurj, ?_⟩
  rw [Category.assoc, Category.assoc, pullback.condition]

variable (K : Type u) [Field K] [CharZero K]

local instance wallLiftBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

/-- Each actual toric wall of the base has an integral proper curve
in the explicit normalization with a finite surjective map to the wall. -/
theorem hBranchNormalization_has_finiteWallLift (w : WallIndex) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (D : Scheme.{u}) (i : D ⟶ Z) (d : D ⟶ wallCurve K w),
      IsIntegral D ∧ IsClosedImmersion i ∧ IsFinite d ∧ Function.Surjective d ∧
      i ≫ p = d ≫ wallCurveInclusion K w ∧ IsProper (d ≫ wallStructureMap K w) := by
  letI : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
  letI : IsClosedImmersion (wallCurveInclusion K w) := wallCurveInclusion_isClosedImmersion K w
  obtain ⟨D, i, d, hD, hi, hFinite, hSurj, hComp⟩ := exists_integralClosedLift
    (toricKummerCoverMap K (hBranchRatio K)) (toricKummerCoverMap_surjective K (hBranchRatio K))
    (wallCurveInclusion K w)
  letI : IsFinite d := hFinite
  letI : IsProper (wallStructureMap K w) := wallStructureMap_proper K w
  exact ⟨D, i, d, hD, hi, hFinite, hSurj, hComp, inferInstance⟩

end

end Uniruledness.AbelianCover
