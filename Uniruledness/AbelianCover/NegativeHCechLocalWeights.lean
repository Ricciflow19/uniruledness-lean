import Uniruledness.AbelianCover.ToricCechFaceIntersections
import Uniruledness.AbelianCover.NegativeHWeightOnFace
import Uniruledness.AbelianCover.NegativeHBadCechComplex

/-!
# The weights on the actual affine intersections of the toric cover
-/

namespace Uniruledness.AbelianCover

open Uniruledness.AppendixA

/-- A Laurent monomial is present on a toric Čech intersection exactly
when its simplex is outside the omitted subcomplex. -/
theorem negativeHWeight_regular_on_cechOverlap (K : Type*) [Field K]
    (k : ℤ) (m : Ray) (J : Finset MaximalChart) {i : MaximalChart} (hi : i ∈ J) :
    AddMonoidAlgebra.single (![m.x, m.y, m.z] : Character) (1 : K) ∈
      Set.range (sectionOnTorus K (liftCoordinates ⟨0, 0, -k⟩) i (cechCommonRays J)) ↔
      J ∉ excludedCechFaces (negativeHBadRays k m) := by
  have hFace : cechCommonRays J ⊆ chartFacets i :=
    fun a ha => mem_cechCommonRays.mp ha i hi
  rw [negativeHWeight_regular_on_face K k m hFace]
  constructor
  · intro h hd
    obtain ⟨_, a, ha, hCharts⟩ := mem_excludedCechFaces.mp hd
    exact Finset.disjoint_left.mp h (mem_cechCommonRays.mpr hCharts) ha
  · intro h
    refine Finset.disjoint_left.mpr fun a ha hb => h ?_
    exact mem_excludedCechFaces.mpr ⟨⟨i, hi⟩, a, hb, mem_cechCommonRays.mp ha⟩

end Uniruledness.AbelianCover
