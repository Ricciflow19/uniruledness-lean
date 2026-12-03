import Mathlib.Algebra.Polynomial.Laurent
import Uniruledness.AppendixA.WallCurves

namespace Uniruledness.AppendixA

open LaurentPolynomial

universe u

variable (R : Type u) [CommRing R]

private noncomputable def characterUnit {s : Finset (Fin 6)} (m : Character)
    (hm : ∀ b ∈ s, rayPairing b m = 0) : (ChartRing R s)ˣ := by
  let p : characterMonoid s := ⟨m, fun b hb => le_of_eq (hm b hb).symm⟩
  let q : characterMonoid s := ⟨-m, fun b hb => by rw [map_neg, hm b hb, neg_zero]⟩
  have hpq : p + q = 0 := Subtype.ext (add_neg_cancel m)
  let x : ChartRing R s := AddMonoidAlgebra.single p 1
  let y : ChartRing R s := AddMonoidAlgebra.single q 1
  have hxy : x * y = 1 := by simp [x, y, hpq, AddMonoidAlgebra.one_def]
  exact ⟨x, y, hxy, by simpa [mul_comm] using hxy⟩

private theorem characterUnit_val {s : Finset (Fin 6)} (m : Character)
    (hm : ∀ b ∈ s, rayPairing b m = 0) :
    (characterUnit R m hm : ChartRing R s) =
      AddMonoidAlgebra.single (⟨m, fun b hb => le_of_eq (hm b hb).symm⟩ : characterMonoid s) 1 := rfl

private def wallAxisCharacter (w : WallIndex) : Character := faceDenominator (wallChart w 0) (wallRays w)

private theorem wallAxisCharacter_zero (w : WallIndex) (b : Fin 6) (hb : b ∈ wallRays w) :
    rayPairing b (wallAxisCharacter w) = 0 := by
  change rayPairing b (faceDenominator (wallChart w 0) (wallRays w)) = 0
  simp [faceDenominator_pairing (wallRays_subset_chart w 0 hb), hb]

private noncomputable def wallAxisUnits (w : WallIndex) : Multiplicative ℤ →* (ChartRing R (wallRays w))ˣ where
  toFun n := characterUnit R (n.toAdd • wallAxisCharacter w) (fun b hb => by
    rw [map_zsmul, wallAxisCharacter_zero w b hb, smul_zero])
  map_one' := by
    apply Units.ext
    rw [characterUnit_val, Units.val_one, AddMonoidAlgebra.one_def]
    congr 1
    apply Subtype.ext
    exact zero_zsmul _
  map_mul' x y := by
    apply Units.ext
    rw [characterUnit_val, Units.val_mul, characterUnit_val, characterUnit_val,
      AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    apply Subtype.ext
    exact add_zsmul _ _ _

private theorem wallAxisUnits_one_val (w : WallIndex) :
    (wallAxisUnits R w (Multiplicative.ofAdd 1) : ChartRing R (wallRays w)) =
      restrictChartRing R (wallRays_subset_chart w 0) (wallAxisEquation R w 0) := by
  let p : characterMonoid (chartFacets (wallChart w 0)) :=
    ⟨wallAxisCharacter w, faceDenominator_mem Finset.Subset.rfl _⟩
  change (characterUnit R ((1 : ℤ) • wallAxisCharacter w) _ : ChartRing R (wallRays w)) =
    restrictChartRing R (wallRays_subset_chart w 0) (AddMonoidAlgebra.single p 1)
  rw [characterUnit_val, restrictChartRing_single]
  congr 1
  apply Subtype.ext
  exact one_zsmul _

private def rayRatioCharacter (w : WallIndex) (a : Fin 6) : Character :=
  (rayExponent (wallRays_subset_chart w 0) a : Character) -
    (rayExponent (wallRays_subset_chart w 1) a : Character)

private theorem rayRatioCharacter_zero (w : WallIndex) (a b : Fin 6) (hb : b ∈ wallRays w) :
    rayPairing b (rayRatioCharacter w a) = 0 := by
  simp [rayRatioCharacter, map_sub, rayExponent_pairing (wallRays_subset_chart w 0) a hb,
    rayExponent_pairing (wallRays_subset_chart w 1) a hb]

/-- The frame change for the dual of the boundary ideal, given by the ratio of its two equations. -/
noncomputable def wallRayTransitionUnit (w : WallIndex) (a : Fin 6) : (ChartRing R (wallRays w))ˣ :=
  characterUnit R (rayRatioCharacter w a) (rayRatioCharacter_zero w a)

theorem wallRayTransitionUnit_mul_equation (w : WallIndex) (a : Fin 6) :
    rayEquation R (wallRays_subset_chart w 1) a * (wallRayTransitionUnit R w a : ChartRing R (wallRays w)) =
      rayEquation R (wallRays_subset_chart w 0) a := by
  rw [rayEquation, wallRayTransitionUnit, characterUnit_val, AddMonoidAlgebra.single_mul_single, one_mul]
  unfold rayEquation
  congr 1
  apply Subtype.ext
  change (rayExponent (wallRays_subset_chart w 1) a : Character) +
    ((rayExponent (wallRays_subset_chart w 0) a : Character) -
      (rayExponent (wallRays_subset_chart w 1) a : Character)) = _
  abel

private theorem wallRayTransitionUnit_eq_axisUnits (w : WallIndex) (a : Fin 6) :
    wallRayTransitionUnit R w a = wallAxisUnits R w (Multiplicative.ofAdd ((indexedWallRelation w).coefficient a)) := by
  apply Units.ext
  change (characterUnit R (rayRatioCharacter w a) _ : ChartRing R (wallRays w)) =
    (characterUnit R ((indexedWallRelation w).coefficient a • wallAxisCharacter w) _ : ChartRing R (wallRays w))
  rw [characterUnit_val, characterUnit_val]
  congr 1
  apply Subtype.ext
  change faceDenominator (wallChart w 0) ((chartFacets (wallChart w 0)).erase a) -
    faceDenominator (wallChart w 1) ((chartFacets (wallChart w 1)).erase a) = _
  rw [wallRayEquation_transition_character_all w a]
  abel

end Uniruledness.AppendixA
