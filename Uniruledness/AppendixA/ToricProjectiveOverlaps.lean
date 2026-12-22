import Uniruledness.AppendixA.ToricProjectiveVertexCover

/-!
# Comparing the coordinates on common faces

The ratio of two vertex monomials is the character of the vertex
difference. On a common face this character is invertible.
-/

namespace Uniruledness.AppendixA

open AlgebraicGeometry CategoryTheory HomogeneousLocalization
open scoped BigOperators

universe u

variable (R : Type u) [CommRing R]

theorem toricDehomogenize_single (i : MaximalChart) (m : toricHomogeneousMonoid) (r : R) :
    toricDehomogenize R i (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single (toricDehomogenizeExponent i m) r := by
  change AddMonoidAlgebra.mapDomain (toricDehomogenizeExponent i) (AddMonoidAlgebra.single m r) = _
  rw [AddMonoidAlgebra.mapDomain_single]

/-- The vertex ratio in the homogeneous localization at the first vertex. -/
noncomputable def toricProjectiveVertexRatio (i j : MaximalChart) : ToricVertexAway R i :=
  Away.isLocalizationElem
    (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i))
    (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl j))

theorem toricDehomogenizeAway_vertexRatio (i j : MaximalChart) :
    toricDehomogenizeAway R i (toricProjectiveVertexRatio R i j) = vertexChangeMonomial R i j := by
  unfold toricProjectiveVertexRatio Away.isLocalizationElem
  rw [toricDehomogenizeAway_mk, pow_one, toricHomogeneousMonomial, toricDehomogenize_single,
    vertexChangeMonomial]
  apply congrArg (fun m : characterMonoid (chartFacets i) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change vertexCharacter (chartVertex j) - (1 : ℕ) • vertexCharacter (chartVertex i) =
    separatingCharacter i j
  simp [separatingCharacter]

/-- The common face admits the vertex ratio and its inverse as regular monomials. -/
theorem vertexChangeMonomial_mul_reverse (i j : MaximalChart) :
    restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
        (vertexChangeMonomial R i j) *
      restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
        (vertexChangeMonomial R j i) = 1 := by
  simp only [vertexChangeMonomial, restrictChartRing_single, AddMonoidAlgebra.single_mul_single,
    one_mul, AddMonoidAlgebra.one_def]
  apply congrArg (fun m : characterMonoid (chartOverlap i j) => AddMonoidAlgebra.single m (1 : R))
  apply Subtype.ext
  change separatingCharacter i j + separatingCharacter j i = 0
  unfold separatingCharacter
  abel

/-- In the maximal chart, the vertex ratio cuts out the common face open. -/
theorem vertexChangeMonomial_basicOpen (i j : MaximalChart) :
    PrimeSpectrum.basicOpen (vertexChangeMonomial R i j) =
      PrimeSpectrum.basicOpen (faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _)
        (chartOverlap i j)) := by
  let t := chartOverlap i j
  let f := restrictChartRing R (Finset.inter_subset_left : t ⊆ chartFacets i)
  let _ := f.toRingHom.toAlgebra
  let _ : IsLocalization.Away (faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _) t)
      (ChartRing R t) :=
    faceIsLocalization R Finset.Subset.rfl (Finset.inter_subset_left : t ⊆ chartFacets i)
  apply le_antisymm
  · obtain ⟨b, hb⟩ := faceMonomial_dvd_vertexChangeMonomial R i j
    rw [hb]
    exact PrimeSpectrum.basicOpen_mul_le_left _ _
  · apply (PrimeSpectrum.basicOpen_le_basicOpen_iff_algebraMap_isUnit
      (S := ChartRing R t)).mpr
    change IsUnit (f (vertexChangeMonomial R i j))
    exact isUnit_iff_exists_inv.mpr ⟨_, vertexChangeMonomial_mul_reverse R i j⟩

/-- Changing the normalization of a homogeneous numerator multiplies by a power of the vertex ratio. -/
theorem toricDehomogenize_compare_on_face (i j : MaximalChart) (n : ℕ)
    (a : ToricHomogeneousRing R) (ha : a ∈ toricHomogeneousGrading R n) :
    restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
        (toricDehomogenize R i a) =
      restrictChartRing R (Finset.inter_subset_right : chartOverlap i j ⊆ chartFacets j)
        (toricDehomogenize R j a) *
      (restrictChartRing R (Finset.inter_subset_left : chartOverlap i j ⊆ chartFacets i)
        (vertexChangeMonomial R i j)) ^ n := by
  classical
  have hSum : a = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := by
    apply AddMonoidAlgebra.ext
    rw [AddMonoidAlgebra.coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single]
    exact (Finsupp.sum_single a.coeff).symm
  rw [hSum]
  simp only [map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro m hm
  have hdeg : m.val.1 = n := ha m hm
  simp only [toricDehomogenize_single, restrictChartRing_single, vertexChangeMonomial,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.single_mul_single, mul_one]
  apply congrArg (fun m' : characterMonoid (chartOverlap i j) =>
    AddMonoidAlgebra.single m' (a.coeff m))
  apply Subtype.ext
  change m.val.2 - m.val.1 • vertexCharacter (chartVertex i) =
    m.val.2 - m.val.1 • vertexCharacter (chartVertex j) + n • separatingCharacter i j
  rw [hdeg, separatingCharacter, nsmul_sub]
  abel

set_option backward.isDefEq.respectTransparency false in
/-- Pulling a second vertex open back to the first chart gives the common face open. -/
theorem toricProjectiveVertexChart_preimage_vertex (i j : MaximalChart) :
    toricProjectiveVertexChart R i ⁻¹ᵁ Proj.basicOpen (toricHomogeneousGrading R)
        (toricHomogeneousMonomial R (Sum.inl j)) =
      PrimeSpectrum.basicOpen (faceMonomial R (Finset.Subset.rfl : chartFacets i ⊆ _)
        (chartOverlap i j)) := by
  unfold toricProjectiveVertexChart
  rw [Scheme.Hom.comp_preimage,
    Proj.awayι_preimage_basicOpen (𝒜 := toricHomogeneousGrading R)
      (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl i)) (by decide)
      (toricHomogeneousMonomial_mem_gradeOne R (Sum.inl j)) (by decide)]
  change PrimeSpectrum.basicOpen (toricDehomogenizeAway R i (toricProjectiveVertexRatio R i j)) = _
  rw [toricDehomogenizeAway_vertexRatio, vertexChangeMonomial_basicOpen]

end Uniruledness.AppendixA
