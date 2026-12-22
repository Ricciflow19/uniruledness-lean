import Uniruledness.AppendixA.ChowIntersections
import Uniruledness.AppendixA.ToricWeilClassGeneration

/-!
# The codimension-one comparison with the fan presentation
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry

universe u

private def fanDivisorCoordinates : Character →+ (Fin 8 → ℤ) where
  toFun p := ![0, p 0, p 1, p 2, 0, 0, 0, 0]
  map_zero' := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl

private theorem fanDivisorCoordinates_injective : Function.Injective fanDivisorCoordinates := by
  intro p q h
  funext i
  fin_cases i
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

/-- The degree-one homogeneous subgroup of the fan quotient. -/
noncomputable def fanChowDivisors : AddSubgroup FanChowRing :=
  (chowCombination.comp fanDivisorCoordinates).range

theorem mem_fanChowDivisors_iff (x : FanChowRing) :
    x ∈ fanChowDivisors ↔ ∀ i : Fin 8, i ∉ ({1, 2, 3} : Finset (Fin 8)) →
      chowCoordinates x i = 0 := by
  constructor
  · rintro ⟨p, rfl⟩ i hi
    change chowCoordinates (chowCombination (fanDivisorCoordinates p)) i = 0
    rw [chowCoordinates_combination]
    fin_cases i <;> simp_all [fanDivisorCoordinates]
  · intro h
    let p : Character := ![chowCoordinates x 1, chowCoordinates x 2, chowCoordinates x 3]
    refine ⟨p, chowCoordinates.injective ?_⟩
    change chowCoordinates (chowCombination (fanDivisorCoordinates p)) = chowCoordinates x
    rw [chowCoordinates_combination]
    funext i
    fin_cases i
    all_goals first | rfl | exact (h _ (by decide)).symm

private noncomputable def fanChowDivisorEquiv : Character ≃+ fanChowDivisors :=
  AddEquiv.ofBijective (chowCombination.comp fanDivisorCoordinates).rangeRestrict ⟨by
    intro p q h
    exact fanDivisorCoordinates_injective (chowCombination_injective (congrArg Subtype.val h)), by
    rintro ⟨x, hx⟩
    obtain ⟨p, hp⟩ := hx
    exact ⟨p, Subtype.ext hp⟩⟩

private theorem fanChowDivisorEquiv_apply (p : Character) :
    (fanChowDivisorEquiv p : FanChowRing) = chowClass ⟨p 0, p 1, p 2⟩ := by
  have h : fanDivisorCoordinates p =
      coordinateVector 1 (p 0) + coordinateVector 2 (p 1) + coordinateVector 3 (p 2) := by
    funext i
    fin_cases i <;> simp [fanDivisorCoordinates, coordinateVector, Pi.add_apply]
  change chowCombination (fanDivisorCoordinates p) = _
  rw [h, map_add, map_add, chowCombination_coordinateVector, chowCombination_coordinateVector,
    chowCombination_coordinateVector]
  simp [chowBasisElement, chowMonomial, chowClass, zsmul_eq_mul]

variable (K : Type u) [Field K]

local instance chowDivisor_integral : IsIntegral (toricScheme K) := toricScheme_isIntegral K

local instance chowDivisor_noetherian : IsNoetherian (toricScheme K) := by
  let _ := toricStructureMap_smooth K
  let _ := LocallyOfFiniteType.isLocallyNoetherian (toricStructureMap K)
  let _ := toricScheme_compactSpace K
  exact AlgebraicGeometry.IsNoetherian.mk

/-- Geometric Weil divisor classes agree with the degree-one part of the fan presentation. -/
noncomputable def toricWeilFanChowEquiv :
    WeilDivisorClassGroup (X := toricScheme K) ≃+ fanChowDivisors :=
  (geometricWeilClassEquiv K).symm.trans fanChowDivisorEquiv

theorem toricWeilFanChowEquiv_invariant (d : InvariantDivisor) :
    (toricWeilFanChowEquiv K (invariantWeilClass K d) : FanChowRing) =
      chowClass (classCoordinates d) := by
  let p := classCoordinates d
  let v : Character := ![p.x, p.y, p.z]
  have hv : geometricWeilClassEquiv K v = invariantWeilClass K d :=
    (invariantWeilClass_eq_coordinates K d).symm
  change (fanChowDivisorEquiv ((geometricWeilClassEquiv K).symm (invariantWeilClass K d)) :
    FanChowRing) = _
  rw [← hv, AddEquiv.symm_apply_apply]
  exact fanChowDivisorEquiv_apply v

/-- Each geometric ray prime maps to the corresponding fan boundary class. -/
theorem toricWeilFanChowEquiv_ray (a : Fin 6) :
    (toricWeilFanChowEquiv K (toricRayWeilClass K a) : FanChowRing) =
      chowClass (boundaryClass a) := by
  rw [← invariantWeilClass_boundary, toricWeilFanChowEquiv_invariant]
  rfl

end Uniruledness.AppendixA
