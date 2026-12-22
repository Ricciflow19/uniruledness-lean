import Uniruledness.AbelianCover.NegativeHAnalyticFrameLaurent
import Uniruledness.AbelianCover.ToricBoundaryResidueWeights

/-!
# Laurent weight primitives away from the constant cotangent weight
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

private abbrev order (k : ℤ) (m : Ray) (a : Fin 6) :=
  rayPairing a (toricLaurentExponent m) + liftCoordinates ⟨0, 0, -k⟩ a

private theorem order_eq (k : ℤ) (m : Ray) (a : Fin 6) :
    order k m a = (ray a).dot m - (if a = 5 then k else 0) := by
  change (ray a).dot m + liftCoordinates ⟨0, 0, -k⟩ a = _
  fin_cases a <;> simp [liftCoordinates, sub_eq_add_neg]

private theorem exists_bad_vertex_of_ne_zero_boundary_weight
    (k : ℤ) (hk : 0 ≤ k) (m : Ray) (hm : m ≠ ⟨0, 0, 0⟩)
    (a : Fin 6) (ha : order k m a = 0) :
    ∃ j : MaximalChart, a ∈ chartFacets j ∧
      {j} ∈ excludedCechFaces (negativeHBadRays k m) := by
  classical
  by_contra h
  have hW : boundaryResidueWeight k a m := by
    refine ⟨(order_eq k m a).symm.trans ha, ?_⟩
    intro b hb
    obtain ⟨j, hj, hB⟩ := Finset.mem_biUnion.mp hb
    have hA := (Finset.mem_filter.mp hj).2
    rw [← order_eq]
    apply (negativeH_weight_nonneg_iff k m b).mpr
    intro hBad
    apply h
    exact ⟨j, hA, mem_excludedCechFaces.mpr ⟨⟨j, by simp⟩, b, hBad, by simpa using hB⟩⟩
  exact hm ((boundaryResidueWeight_iff k hk a m).mp hW).1

/-- Away from the constant weight, the logarithmic primitive of a
regular toric cotangent cocycle already has zero boundary residues. -/
theorem toricRegularLaurentCechPrimitive_zero_residue
    {E : Type*} [AddCommGroup E] (residue : Fin 6 → E →+ ℂ)
    (k : ℤ) (hk : 0 ≤ k) (m : Ray) (hm : m ≠ ⟨0, 0, 0⟩)
    (b : MaximalChart → MaximalChart → E) (p : MaximalChart → E)
    (hD : ∀ i j, b i j = p j - p i)
    (hP : ∀ i, {i} ∈ excludedCechFaces (negativeHBadRays k m) → p i = 0)
    (hR : ∀ i j a, a ∈ cechCommonRays {i, j} → order k m a = 0 → residue a (b i j) = 0)
    (i : MaximalChart) (a : Fin 6) (ha : a ∈ chartFacets i) (hOrder : order k m a = 0) :
    residue a (p i) = 0 := by
  obtain ⟨j, hj, hBad⟩ := exists_bad_vertex_of_ne_zero_boundary_weight k hk m hm a hOrder
  have h := hR j i a (by simp [hj, ha]) hOrder
  rw [hD, hP j hBad, sub_zero] at h
  exact h

end Uniruledness.AbelianCover
