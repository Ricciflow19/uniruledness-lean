import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Uniruledness.AbelianCover.FiniteResidueDegree

/-!
# Pushforward of the fundamental cycle of a finite wall lift
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Uniruledness.AppendixA

noncomputable section

universe u

open Classical in
/-- The fundamental cycle of an integral scheme has coefficient one
at its generic point. -/
def integralFundamentalCycle (X : Scheme.{u}) [IsIntegral X] : AlgebraicCycle X ℤ :=
  Function.locallyFinsuppWithin.single (genericPoint X) 1

set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A map between integral schemes with surjective underlying map
sends the generic point to the generic point. -/
theorem genericPoint_eq_of_surjective {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : X ⟶ Y) (hf : Function.Surjective f) : f (genericPoint X) = genericPoint Y := by
  apply ((genericPoint_spec Y).eq _).symm
  have h := (genericPoint_spec X).image f.continuous
  simpa only [Set.image_univ, hf.range_eq, closure_univ] using h

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- A finite surjection pushes the fundamental cycle to the
fundamental cycle of the target with coefficient the generic residue
degree. The constant cycle weights suffice because both cycles in
this formula are supported at the respective generic points. -/
theorem finiteSurjective_integralFundamentalCycle_pushforward {X Y : Scheme.{u}}
    [IsIntegral X] [IsIntegral Y] (f : X ⟶ Y) [IsFinite f] (hf : Function.Surjective f) :
    AlgebraicCycle.map f (fun _ => ()) (fun _ => ()) (integralFundamentalCycle X) =
      Function.locallyFinsuppWithin.single (genericPoint Y)
        (f.residueDegree (genericPoint X) : ℤ) := by
  apply Function.locallyFinsuppWithin.ext
  intro y
  rw [AlgebraicCycle.map, Function.locallyFinsupp.map_apply, finsum_mem_def]
  let x := genericPoint X
  let a : X → ℤ := (f ⁻¹' {y}).indicator fun z => integralFundamentalCycle X z *
    (AlgebraicCycle.mapCoeff f (fun _ => ()) (fun _ => ()) z : ℤ)
  have ha : Function.support a ⊆ (↑({x} : Finset X) : Set X) := by
    intro z hz
    by_contra hzx
    have hne : z ≠ x := by simpa using hzx
    exact hz (by simp [a, integralFundamentalCycle, x, hne])
  change (∑ᶠ z, a z) = _
  rw [finsum_eq_finsetSum_of_support_subset a ha, Finset.sum_singleton]
  have hGeneric : f x = genericPoint Y := genericPoint_eq_of_surjective f hf
  by_cases hy : f x = y
  · exact by
      simp [a, integralFundamentalCycle, ← hGeneric, AlgebraicCycle.mapCoeff,
        Function.locallyFinsuppWithin.single_apply, hy, x]
  · have hy' : y ≠ genericPoint Y := by
      rw [← hGeneric]
      exact Ne.symm hy
    simp [a, integralFundamentalCycle, AlgebraicCycle.mapCoeff,
      Function.locallyFinsuppWithin.single_apply, hy, hy', x]

variable (K : Type u) [Field K] [CharZero K]

local instance wallCycleBaseIntegral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

variable [CharZero (toricScheme K).functionField]

local instance wallCycleIntegral (w : WallIndex) : IsIntegral (wallCurve K w) :=
  wallCurve_isIntegral K w

set_option maxHeartbeats 6500000 in
set_option backward.isDefEq.respectTransparency false in
open Classical in
/-- Every toric wall admits a proper integral lift in the
normalization whose fundamental cycle pushes onto that wall with
strictly positive integer multiplicity. -/
theorem hBranchNormalization_has_positiveWallCyclePushforward (w : WallIndex) :
    let Z := toricKummerCover K (hBranchRatio K)
    let p := toricKummerCoverMap K (hBranchRatio K)
    ∃ (D : Scheme.{u}) (i : D ⟶ Z) (d : D ⟶ wallCurve K w)
      (hD : IsIntegral D) (hd : IsFinite d) (m : ℕ),
      letI := hD
      letI := hd
      IsClosedImmersion i ∧ Function.Surjective d ∧
      i ≫ p = d ≫ wallCurveInclusion K w ∧ IsProper (d ≫ wallStructureMap K w) ∧
      0 < m ∧ m = d.residueDegree (genericPoint D) ∧
      AlgebraicCycle.map d (fun _ => ()) (fun _ => ()) (integralFundamentalCycle D) =
        Function.locallyFinsuppWithin.single (genericPoint (wallCurve K w)) (m : ℤ) := by
  obtain ⟨D, i, d, hD, hi, hd, hS, hComp, hProp, hPos⟩ :=
    hBranchNormalization_has_positiveDegreeWallLift K w
  letI := hD
  letI := hd
  refine ⟨D, i, d, hD, hd, d.residueDegree (genericPoint D), hi, hS, hComp, hProp,
    hPos (genericPoint D), rfl, ?_⟩
  exact finiteSurjective_integralFundamentalCycle_pushforward d hS

end

end Uniruledness.AbelianCover
