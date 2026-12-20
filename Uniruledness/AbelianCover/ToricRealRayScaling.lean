import Uniruledness.AbelianCover.ToricRealOverlapMonomials
import Uniruledness.AbelianCover.ToricRealSignFixedCharts

/-!
# The real toric divisors and fiberwise scaling in a shared-ray neighborhood
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped BigOperators Topology ContDiff

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev V := Fin 3 → ℂ
private abbrev R := ↥toricRealPoints

private theorem realVertex_exists (q : R) : ∃ i z, toricRealVertexMap i z = q := by
  obtain ⟨i, w, hw⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.1 q.val
  change toricComplexVertexMap i w = q.val at hw
  have hW : toricComplexVertexMap i w ∈ toricRealPoints := hw.symm ▸ q.property
  let z := realToricCoordinateProjection w
  have hZ : realToricCoordinateInclusion z = w := funext ((toricComplexVertexMap_mem_realPoints_iff i w).mp hW)
  exact ⟨i, z, Subtype.ext ((congrArg (toricComplexVertexMap i) hZ).trans hw)⟩

/-- A real affine point lies in the second real vertex chart exactly when the removed ray coordinates are nonzero. -/
theorem toricRealVertexMap_mem_other_range_iff (i j : MaximalChart) (z : U) :
    toricRealVertexMap i z ∈ range (toricRealVertexMap j) ↔ ∀ k, chartFacet i k ∉ chartFacets j → z k ≠ 0 := by
  constructor
  · rintro ⟨w, hw⟩ k hk hZ
    have h : toricComplexVertexMap i (realToricCoordinateInclusion z) ∈ range (toricComplexVertexMap j) :=
      ⟨realToricCoordinateInclusion w, congrArg Subtype.val hw⟩
    have hN := (toricComplexVertexMap_mem_other_range_iff i j _).mp h k hk
    exact hN (by simp [hZ])
  · intro h
    have hO : toricComplexVertexMap i (realToricCoordinateInclusion z) ∈ range (toricComplexVertexMap j) :=
      (toricComplexVertexMap_mem_other_range_iff i j _).mpr (fun k hk => by
        change (realToricCoordinateInclusion z k) ≠ 0
        simpa using h k hk)
    obtain ⟨w, hw⟩ := hO
    have hW : toricComplexVertexMap j w ∈ toricRealPoints := hw.symm ▸ (toricRealVertexMap i z).property
    let y := realToricCoordinateProjection w
    have hy : realToricCoordinateInclusion y = w := funext ((toricComplexVertexMap_mem_realPoints_iff j w).mp hW)
    exact ⟨y, Subtype.ext ((congrArg (toricComplexVertexMap j) hy).trans hw)⟩

/-- The real coordinate divisor of the given toric ray, defined on the actual real toric point space. -/
def toricRealRayDivisor (r : Fin 6) : Set R :=
  {q | ∃ (i : MaximalChart) (k : Fin 3) (z : U), chartFacet i k = r ∧ z k = 0 ∧ toricRealVertexMap i z = q}

/-- Membership in the actual real ray divisor is precisely vanishing of the corresponding affine coordinate. -/
theorem toricRealRayDivisor_vertex_iff (r : Fin 6) (i : MaximalChart) (z : U) :
    toricRealVertexMap i z ∈ toricRealRayDivisor r ↔ ∃ k : Fin 3, chartFacet i k = r ∧ z k = 0 := by
  constructor
  · rintro ⟨j, l, w, hRay, hZero, hEq⟩
    have hO := (toricRealVertexMap_mem_other_range_iff j i w).mp ⟨z, hEq.symm⟩
    have hIn : chartFacet j l ∈ chartFacets i := by
      by_contra hN
      exact hO l hN hZero
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hIn
    refine ⟨k, hk.trans hRay, ?_⟩
    have h := toricRealVertexMap_overlap_sharedRay j i w z hEq hk.symm k
    simpa [hZero] using h
  · rintro ⟨k, hk, hz⟩
    exact ⟨i, k, z, hk, hz, rfl⟩

/-- Each real ray divisor is a closed subset of the real toric base. -/
theorem toricRealRayDivisor_isClosed (r : Fin 6) : IsClosed (toricRealRayDivisor r) := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro q hq
  obtain ⟨i, z, rfl⟩ := realVertex_exists q
  let E := toricRealVertexChart i
  have hz : toricRealVertexMap i z ∈ E.source := E.map_target (by simp [E])
  have hNZ (k : Fin 3) (hk : chartFacet i k = r) : z k ≠ 0 := fun h => hq ((toricRealRayDivisor_vertex_iff r i z).mpr ⟨k, hk, h⟩)
  have hNear : ∀ᶠ y in 𝓝 (toricRealVertexMap i z), ∀ k : Fin 3, chartFacet i k = r → E y k ≠ 0 := by
    rw [Filter.eventually_all]
    intro k
    by_cases hk : chartFacet i k = r
    · have hC : ContinuousAt (fun y => E y k) (toricRealVertexMap i z) :=
        (continuous_apply k).continuousAt.comp (E.continuousAt hz)
      have hAt : E (toricRealVertexMap i z) = z := E.right_inv (by simp [E])
      have hNonzero : E (toricRealVertexMap i z) k ≠ 0 := by rw [hAt]; exact hNZ k hk
      exact (hC.eventually (isOpen_compl_singleton.eventually_mem hNonzero)).mono fun _ h _ => h
    · exact Eventually.of_forall fun _ h => (hk h).elim
  filter_upwards [E.open_source.eventually_mem hz, hNear] with y hy hY
  change y ∉ toricRealRayDivisor r
  have hLeft : toricRealVertexMap i (E y) = y := E.left_inv hy
  rw [← hLeft, toricRealRayDivisor_vertex_iff]
  rintro ⟨k, hk, hZ⟩
  exact hY k hk hZ

/-- The union of the real affine charts having the given ray is the natural total-space neighborhood of its divisor. -/
def toricRealRayNeighborhood (r : Fin 6) : Set R :=
  {q | ∃ (i : MaximalChart) (k : Fin 3) (z : U), chartFacet i k = r ∧ toricRealVertexMap i z = q}

theorem toricRealRayNeighborhood_isOpen (r : Fin 6) : IsOpen (toricRealRayNeighborhood r) := by
  have hSet : toricRealRayNeighborhood r = ⋃ (i : MaximalChart) (_ : r ∈ chartFacets i), (toricRealVertexChart i).source := by
    ext q
    constructor
    · rintro ⟨i, k, z, hk, rfl⟩
      exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩,
        (toricRealVertexChart i).map_target (by simp)⟩⟩
    · intro h
      obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨hr, hq⟩ := mem_iUnion.mp hi
      obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr
      exact ⟨i, k, toricRealVertexChart i q, hk, (toricRealVertexChart i).left_inv hq⟩
  rw [hSet]
  exact isOpen_iUnion fun i => isOpen_iUnion fun _ => (toricRealVertexChart i).open_source

/-- The real divisor lies in its shared-ray neighborhood. -/
theorem toricRealRayDivisor_subset_neighborhood (r : Fin 6) : toricRealRayDivisor r ⊆ toricRealRayNeighborhood r := by
  rintro q ⟨i, k, z, hk, _, hEq⟩
  exact ⟨i, k, z, hk, hEq⟩

/-- Multiplying precisely the normal coordinate of a real affine chart. -/
def realRayScaleCoordinates (k : Fin 3) (a : ℝ) (z : U) : U := fun j => if j = k then a * z k else z j

/-- Scaling a shared-ray normal coordinate agrees on chart overlaps, including scaling to zero. -/
theorem toricRealRayScaleCoordinates_compatible (i j : MaximalChart) (z w : U) (a : ℝ)
    (h : toricRealVertexMap i z = toricRealVertexMap j w) {k l : Fin 3}
    (hRay : chartFacet i k = chartFacet j l) :
    toricRealVertexMap i (realRayScaleCoordinates k a z) = toricRealVertexMap j (realRayScaleCoordinates l a w) := by
  have hO := (toricRealVertexMap_mem_other_range_iff i j z).mp ⟨w, h.symm⟩
  let y := realRayScaleCoordinates k a z
  have hyO : toricRealVertexMap i y ∈ range (toricRealVertexMap j) := by
    apply (toricRealVertexMap_mem_other_range_iff i j y).mpr
    intro m hm
    have hmK : m ≠ k := by
      intro hEq
      apply hm
      rw [hEq, hRay]
      exact Finset.mem_image.mpr ⟨l, Finset.mem_univ l, rfl⟩
    exact by simpa [y, realRayScaleCoordinates, hmK] using hO m hm
  obtain ⟨v, hv⟩ := hyO
  have hV : v = realRayScaleCoordinates l a w := by
    funext b
    have h₁ := toricRealVertexMap_overlap_sharedRay i j y v hv.symm hRay b
    have h₂ := toricRealVertexMap_overlap_sharedRay i j z w h hRay b
    have hProd : (∏ m ∈ Finset.univ.erase k, y m ^ chartCoordinates i (dualCharacter j b) m) =
        ∏ m ∈ Finset.univ.erase k, z m ^ chartCoordinates i (dualCharacter j b) m := by
      apply Finset.prod_congr rfl
      intro m hm
      simp [y, realRayScaleCoordinates, (Finset.mem_erase.mp hm).1]
    rw [h₁, hProd, realRayScaleCoordinates]
    by_cases hb : b = l
    · subst b
      simp [y, realRayScaleCoordinates] at h₂ ⊢
      rw [h₂]
      ring
    · simp [hb, h₂]
  exact hv.symm.trans (congrArg (toricRealVertexMap j) hV)

private theorem rayVertex_exists (r : Fin 6) (q : toricRealRayNeighborhood r) :
    ∃ (i : MaximalChart) (k : Fin 3) (z : U), chartFacet i k = r ∧ toricRealVertexMap i z = q.val := q.property

/-- The actual fiber scaling of a real shared-ray neighborhood, valid at zero as well as nonzero scales. -/
def toricRealRayScale (r : Fin 6) (a : ℝ) (q : toricRealRayNeighborhood r) : toricRealRayNeighborhood r := by
  let i := (rayVertex_exists r q).choose
  let k := (rayVertex_exists r q).choose_spec.choose
  let z := (rayVertex_exists r q).choose_spec.choose_spec.choose
  have h := (rayVertex_exists r q).choose_spec.choose_spec.choose_spec
  exact ⟨toricRealVertexMap i (realRayScaleCoordinates k a z), ⟨i, k, realRayScaleCoordinates k a z, h.1, rfl⟩⟩

/-- The globally defined fiber scaling agrees with every affine normal-coordinate description. -/
theorem toricRealRayScale_vertex (r : Fin 6) (a : ℝ) (i : MaximalChart) (k : Fin 3) (z : U) (hk : chartFacet i k = r) :
    (toricRealRayScale r a ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩).val =
      toricRealVertexMap i (realRayScaleCoordinates k a z) := by
  let q : toricRealRayNeighborhood r := ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩
  let j := (rayVertex_exists r q).choose
  let l := (rayVertex_exists r q).choose_spec.choose
  let w := (rayVertex_exists r q).choose_spec.choose_spec.choose
  have h := (rayVertex_exists r q).choose_spec.choose_spec.choose_spec
  change toricRealVertexMap j (realRayScaleCoordinates l a w) = _
  exact toricRealRayScaleCoordinates_compatible j i w z a h.2 (h.1.trans hk.symm)

/-- Scaling to zero retracts the natural neighborhood onto the actual real ray divisor. -/
theorem toricRealRayScale_zero_mem_divisor (r : Fin 6) (q : toricRealRayNeighborhood r) :
    (toricRealRayScale r 0 q).val ∈ toricRealRayDivisor r := by
  obtain ⟨i, k, z, hk, hq⟩ := rayVertex_exists r q
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext hq.symm
  rw [h, toricRealRayScale_vertex r 0 i k z hk]
  exact (toricRealRayDivisor_vertex_iff r i _).mpr ⟨k, hk, by simp [realRayScaleCoordinates]⟩

end

end Uniruledness.AbelianCover
