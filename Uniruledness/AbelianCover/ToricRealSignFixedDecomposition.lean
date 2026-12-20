import Uniruledness.AbelianCover.ToricRealRayRetraction

/-!
# The actual fixed set consists of two disjoint divisors and one isolated point
-/

namespace Uniruledness.AbelianCover

open Set Topology Uniruledness.AppendixA

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev R := ↥toricRealPoints

/-- In the seven reflection charts the reflected coordinate is precisely
the coordinate belonging to ray zero or five. -/
theorem toricRealSign_reflectedRay_iff (i : MaximalChart) (k : Fin 3) :
    (chartFacet i k = 0 ∨ chartFacet i k = 5) ↔
      (i.val < 4 ∧ k = 2) ∨ (4 ≤ i.val ∧ i ≠ 7 ∧ k = 0) := by
  fin_cases i <;> fin_cases k <;> decide

private theorem twoFixedRays_not_commonChart (i : MaximalChart) :
    ¬ ((0 : Fin 6) ∈ chartFacets i ∧ (5 : Fin 6) ∈ chartFacets i) := by
  fin_cases i <;> decide

/-- The two fixed real toric coordinate divisors are disjoint. -/
theorem toricRealSign_fixedDivisors_disjoint :
    Disjoint (toricRealRayDivisor 0) (toricRealRayDivisor 5) := by
  apply Set.disjoint_left.mpr
  intro q h0 h5
  obtain ⟨i, k, z, hk, _, he⟩ := h0
  obtain ⟨l, hl, _⟩ := (toricRealRayDivisor_vertex_iff 5 i z).mp (he.symm ▸ h5)
  exact twoFixedRays_not_commonChart i
    ⟨Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩, Finset.mem_image.mpr ⟨l, Finset.mem_univ l, hl⟩⟩

/-- The isolated last vertex is outside both fixed-divisor neighborhoods. -/
theorem toricRealSignIsolatedPoint_not_mem_fixedRayNeighborhood (r : Fin 6) (hr : r = 0 ∨ r = 5) :
    toricRealSignIsolatedPoint ∉ toricRealRayNeighborhood r := by
  rintro ⟨i, k, z, hk, he⟩
  have hRay : chartFacet i k = 0 ∨ chartFacet i k = 5 := hk ▸ hr
  have hi : i ≠ 7 := by
    rcases (toricRealSign_reflectedRay_iff i k).mp hRay with h | h
    · intro h7
      simp [h7] at h
    · exact h.2.1
  exact toricRealSignIsolatedPoint_not_mem_other_chart i hi
    (he ▸ (toricRealVertexChart i).map_target (by simp))

/-- On a fixed-divisor neighborhood the global sign involution is exactly
scalar multiplication by minus one in the actual normal line. -/
theorem toricRealSignInvolution_fixedRay_scale (r : Fin 6) (hr : r = 0 ∨ r = 5)
    (q : toricRealRayNeighborhood r) :
    toricRealSignInvolution q.val = (toricRealRayScale r (-1) q).val := by
  obtain ⟨i, k, z, hk, he⟩ := q.property
  have hRay : chartFacet i k = 0 ∨ chartFacet i k = 5 := hk ▸ hr
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext he.symm
  rw [h, toricRealRayScale_vertex r (-1) i k z hk, toricRealSignInvolution_vertexMap]
  apply congrArg (toricRealVertexMap i)
  rw [toricRealVertexSignMap_table]
  rcases (toricRealSign_reflectedRay_iff i k).mp hRay with h₁ | h₂
  · have ht := h₁.1
    have hk2 := h₁.2
    subst k
    simp only [ht, ite_true]
    funext b
    fin_cases b <;> simp [realRayScaleCoordinates]
  · have ht : ¬i.val < 4 := not_lt.mpr h₂.1
    have hi := h₂.2.1
    have hk0 := h₂.2.2
    subst k
    simp only [ht, hi, ite_false]
    funext b
    fin_cases b <;> simp [realRayScaleCoordinates]

/-- Every point of either real ray divisor is fixed by the sign involution. -/
theorem toricRealSignInvolution_fixedRay (r : Fin 6) (hr : r = 0 ∨ r = 5)
    (p : toricRealRayDivisor r) : toricRealSignInvolution p.val = p.val := by
  obtain ⟨i, k, z, hk, hz, he⟩ := p.property
  rw [← he, toricRealSignInvolution_fixed_vertex_iff]
  have hRay : chartFacet i k = 0 ∨ chartFacet i k = 5 := hk ▸ hr
  rcases (toricRealSign_reflectedRay_iff i k).mp hRay with h | h
  · simp [h.1, h.2 ▸ hz]
  · simp [not_lt.mpr h.1, h.2.1, h.2.2 ▸ hz]

/-- The fixed set of the actual toric sign involution is exactly the two
disjoint real coordinate divisors and the isolated last vertex. -/
theorem toricRealSignInvolution_fixedSet :
    {q : R | toricRealSignInvolution q = q} =
      toricRealRayDivisor 0 ∪ toricRealRayDivisor 5 ∪ {toricRealSignIsolatedPoint} := by
  ext q
  constructor
  · intro hq
    let := toricFixedRealChartedSpace
    obtain ⟨i, hi⟩ := chart_mem_atlas U q
    have hS : q ∈ (toricRealVertexChart i).source := hi.symm ▸ mem_chart_source U q
    let z := toricRealVertexChart i q
    have he : toricRealVertexMap i z = q := (toricRealVertexChart i).left_inv hS
    have h := (toricRealSignInvolution_fixed_vertex_iff i z).mp (he.symm ▸ hq)
    by_cases hFirst : i.val < 4
    · have hz : z 2 = 0 := by simpa [hFirst] using h
      have hRay := (toricRealSign_reflectedRay_iff i 2).mpr (Or.inl ⟨hFirst, rfl⟩)
      rcases hRay with h0 | h5
      · exact Or.inl (Or.inl ⟨i, 2, z, h0, hz, he⟩)
      · exact Or.inl (Or.inr ⟨i, 2, z, h5, hz, he⟩)
    · by_cases hLast : i = 7
      · have hz : z = 0 := by simpa [hFirst, hLast] using h
        exact Or.inr ((by rw [← he, hz, hLast]; rfl) : q = toricRealSignIsolatedPoint)
      · have hz : z 0 = 0 := by simpa [hFirst, hLast] using h
        have hRay := (toricRealSign_reflectedRay_iff i 0).mpr (Or.inr ⟨le_of_not_gt hFirst, hLast, rfl⟩)
        rcases hRay with h0 | h5
        · exact Or.inl (Or.inl ⟨i, 0, z, h0, hz, he⟩)
        · exact Or.inl (Or.inr ⟨i, 0, z, h5, hz, he⟩)
  · rintro ((h0 | h5) | h)
    · exact toricRealSignInvolution_fixedRay 0 (Or.inl rfl) ⟨q, h0⟩
    · exact toricRealSignInvolution_fixedRay 5 (Or.inr rfl) ⟨q, h5⟩
    · have h' : q = toricRealSignIsolatedPoint := h
      rw [h']
      exact toricRealSignIsolatedPoint_fixed

end

end Uniruledness.AbelianCover
