import Uniruledness.AbelianCover.CanonicalIntersection

/-!
# Expansion of the canonical pairing in the exceptional coordinates
-/

namespace Uniruledness.AbelianCover

open scoped BigOperators

open Uniruledness.AppendixA

/-- The mixed term on the toric base is minus the first coordinate,
with the denominator of the canonical class cleared. -/
theorem chowDegree_threeL_boundaryZero_mul_class (u : Ray) :
    chowDegree (chowClass threeL * chowClass (boundaryClass 0) * chowClass u) = -3 * u.x := by
  rw [chowDegree_class_triple]
  have h : threeL = ⟨-3, 0, 2⟩ := by decide
  have hA : boundaryClass 0 = ⟨-2, 1, 0⟩ := by decide
  rw [h, hA]
  norm_num [appendixACubicIntersections, CubicIntersections.degree, CubicIntersections.pair, Ray.dot]

section

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Once the projection formula and the diagonal exceptional intersection
values are supplied, bilinearity gives the canonical quadratic of Section 5. -/
theorem canonicalPairing_eq_coordinateQuadratic
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V) (A : CoverCharacter → V)
    (x y z : ℝ) (u : CoverCharacter → ℝ)
    (hBase : B b b = 27 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z)))
    (hMix : ∀ i, B b (A i) = -x) (hSymm : ∀ v w, B v w = B w v)
    (hEx : ∀ i j, B (A i) (A j) = if i = j then 2 else 0) :
    B (b + ∑ i, u i • A i) (b + ∑ i, u i • A i) = canonicalCoverQuadratic x y z u := by
  let a : V := ∑ i, u i • A i
  have hba : B b a = -x * ∑ i, u i := by
    change B b (∑ i, u i • A i) = _
    simp only [map_sum, map_smul, smul_eq_mul, hMix, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm (u i) (-x)
  have haa : B a a = 2 * ∑ i, u i ^ 2 := by
    have hRow (i : CoverCharacter) : B (A i) a = u i * 2 := by
      change B (A i) (∑ j, u j • A j) = _
      simp only [map_sum, map_smul, smul_eq_mul, hEx]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp
    change B (∑ i, u i • A i) a = _
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
      hRow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  change B (b + a) (b + a) = canonicalCoverQuadratic x y z u
  calc
    B (b + a) (b + a) = (B b + B a) (b + a) :=
      congrArg (fun l : V →ₗ[ℝ] ℝ => l (b + a)) (B.map_add b a)
    _ = B b b + B b a + (B a b + B a a) := by
      rw [LinearMap.add_apply, (B b).map_add, (B a).map_add]
    _ = _ := by
      rw [hSymm a b, hBase, hba, haa]
      unfold canonicalCoverQuadratic
      ring

/-- Positivity of the canonical pairing for classes with positive base
coordinates and exceptional coefficients summing to zero. -/
theorem canonicalPairing_pos_of_coordinate_values
    (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V) (A : CoverCharacter → V)
    (x y z : ℝ) (u : CoverCharacter → ℝ)
    (hBase : B b b = 27 * ((2 / 3 : ℝ) * (x ^ 2 + x * y + x * z + y ^ 2 + 2 * y * z)))
    (hMix : ∀ i, B b (A i) = -x) (hSymm : ∀ v w, B v w = B w v)
    (hEx : ∀ i j, B (A i) (A j) = if i = j then 2 else 0)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (hu : (∑ i, u i) = 0) :
    0 < B (b + ∑ i, u i • A i) (b + ∑ i, u i • A i) := by
  rw [canonicalPairing_eq_coordinateQuadratic B b A x y z u hBase hMix hSymm hEx]
  exact canonicalCoverQuadratic_pos x y z u hx hy hz hu

end

end Uniruledness.AbelianCover
