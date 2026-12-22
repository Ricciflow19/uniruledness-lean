import Uniruledness.AbelianCover.ToricCurveChowBoundaryGeneration
import Uniruledness.AppendixA.ToricOpens

/-!
# Ray and wall strata of actual integral curve points
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Order Uniruledness.AppendixA

noncomputable section

universe u

variable (K : Type u) [Field K] [CharZero K] [IsAlgClosed K]

private theorem chartPoint_mem_rayComplementOpen (j : MaximalChart) (a : Fin 6)
    (p : faceScheme K (chartFacets j))
    (h : maximalChartInclusion K j p ∉ rayBoundarySet K a) :
    p ∈ PrimeSpectrum.basicOpen (faceMonomial K (Finset.Subset.rfl : chartFacets j ⊆ _)
      ((chartFacets j).erase a)) := by
  have h' : p ∉ chartRayZero K (Finset.Subset.rfl : chartFacets j ⊆ _) a :=
    fun ha => h ((maximalChartInclusion_mem_rayBoundarySet_iff K a j p).mpr ha)
  change ¬ (({rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) a} :
    Set (ChartRing K (chartFacets j))) ⊆ (p.asIdeal : Set _)) at h'
  change rayEquation K (Finset.Subset.rfl : chartFacets j ⊆ _) a ∉ p.asIdeal
  simpa using h'

/-- The singleton fan face of a ray. -/
def rayFanFace (a : Fin 6) : FanFace :=
  ⟨{a},(exists_maximalChart_ray a).choose,
    Finset.singleton_subset_iff.mpr (exists_maximalChart_ray a).choose_spec⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 15000000 in
/-- A point on exactly one ray boundary lies in the open chart of
that singleton face. -/
theorem toricPoint_mem_rayFace_of_unique_boundary (x : toricScheme K) (a : Fin 6)
    (ha : x ∈ rayBoundarySet K a) (hOther : ∀ b : Fin 6, b ≠ a → x ∉ rayBoundarySet K b) :
    x ∈ Set.range (toricFaceInclusion K (rayFanFace a)) := by
  obtain ⟨j,p,rfl⟩ := maximalCharts_jointlySurjective K x
  have hj : a ∈ chartFacets j := by
    by_contra h
    have hz := (maximalChartInclusion_mem_rayBoundarySet_iff K a j p).mp ha
    rw [chartRayZero_eq_empty_of_notMem K Finset.Subset.rfl h] at hz
    exact hz
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hj
  let a := chartFacet j k
  let b := chartFacet j (k+1)
  let c := chartFacet j (k+2)
  let t := (chartFacets j).erase b
  let u := (chartFacets j).erase c
  have hb : b ≠ a := by
    intro h
    have he := chartFacet_injective j h
    exact (show k+1 ≠ k by fin_cases k <;> decide) he
  have hc : c ≠ a := by
    intro h
    have he := chartFacet_injective j h
    exact (show k+2 ≠ k by fin_cases k <;> decide) he
  have ht : ({a} : Finset (Fin 6)) = t ∩ u := by
    fin_cases j <;> fin_cases k <;> decide
  have hOpen : p ∈ Set.range (faceMap K (Finset.singleton_subset_iff.mpr hj) :
      faceScheme K {a} ⟶ faceScheme K (chartFacets j)) := by
    rw [faceMap_range K (Finset.Subset.rfl : chartFacets j ⊆ _),ht,faceBasicOpen_inter]
    exact ⟨chartPoint_mem_rayComplementOpen K j b p (hOther b hb),
      chartPoint_mem_rayComplementOpen K j c p (hOther c hc)⟩
  obtain ⟨z,hz⟩ := hOpen
  refine ⟨z,?_⟩
  have he := faceMap_comp_maximalChartInclusion K (rayFanFace a) j
    (Finset.singleton_subset_iff.mpr hj)
  exact (congrArg (fun f : faceScheme K {a} ⟶ toricScheme K => f z) he).symm.trans
    (congrArg (maximalChartInclusion K j) hz)

/-- A point on exactly one ray boundary lies in every maximal chart
containing that ray. -/
theorem toricPoint_mem_maximalChart_of_unique_boundary (x : toricScheme K) (a : Fin 6)
    (i : MaximalChart) (hi : a ∈ chartFacets i)
    (ha : x ∈ rayBoundarySet K a) (hOther : ∀ b : Fin 6, b ≠ a → x ∉ rayBoundarySet K b) :
    x ∈ Set.range (maximalChartInclusion K i) := by
  obtain ⟨z,hz⟩ := toricPoint_mem_rayFace_of_unique_boundary K x a ha hOther
  refine ⟨faceMap K (Finset.singleton_subset_iff.mpr hi) z,?_⟩
  exact (congrArg (fun f : faceScheme K {a} ⟶ toricScheme K => f z)
    (faceMap_comp_maximalChartInclusion K (rayFanFace a) i
      (Finset.singleton_subset_iff.mpr hi))).trans hz

/-- A pair of different rays belonging to a common maximal cone is
one of the twelve actual fan walls. -/
theorem exists_wallRays_eq_of_distinct_commonChart (i : MaximalChart) (a b : Fin 6)
    (ha : a ∈ chartFacets i) (hb : b ∈ chartFacets i) (hne : a ≠ b) :
    ∃ w : WallIndex, wallRays w = {a,b} := by
  revert i a b
  decide

/-- A genuine integral closed curve whose generic point is on the
intersection of two distinct ray boundaries has the same generic image
as an actual invariant wall curve. -/
theorem toricIntegralCurve_genericImage_eq_wall_of_two_boundaries
    (C : ToricIntegralClosedCurve K) (a b : Fin 6) (hne : a ≠ b)
    (ha : C.genericImage K ∈ rayBoundarySet K a)
    (hb : C.genericImage K ∈ rayBoundarySet K b) :
    ∃ w : WallIndex, C.genericImage K = (toricIntegralWallCurve K w).genericImage K := by
  let x := C.genericImage K
  have hx : ∀ r ∈ ({a,b} : Finset (Fin 6)), x ∈ rayBoundarySet K r := by
    intro r hr
    rcases Finset.mem_insert.mp hr with he | he
    · exact he.symm ▸ ha
    · exact (Finset.mem_singleton.mp he).symm ▸ hb
  obtain ⟨i,hi⟩ := commonChart_of_boundaryPoint K x hx
  obtain ⟨w,hw⟩ := exists_wallRays_eq_of_distinct_commonChart i a b
    (hi (by simp)) (hi (by simp)) hne
  have hWall : x ∈ Set.range (wallCurveInclusion K w) := by
    rw [wallCurveInclusion_range]
    intro r hr
    exact hx r (hw ▸ hr)
  obtain ⟨p,hp⟩ := hWall
  letI : IsIntegral (wallCurve K w) := wallCurve_isIntegral K w
  letI : IsClosedImmersion (wallCurveInclusion K w) := wallCurveInclusion_isClosedImmersion K w
  letI := C.integral
  letI := C.closedImmersion
  have hpη : p = genericPoint (wallCurve K w) := by
    by_contra hne'
    have hClosed := integralCurve_nonGeneric_isClosed (wallCurve K w)
      (wallCurve_coheight_le_one K w) p hne'
    have hClosed' := (wallCurveInclusion K w).isClosedMap {p} hClosed
    rw [Set.image_singleton,hp] at hClosed'
    have hPre := hClosed'.preimage C.inclusion.continuous
    have hEq : C.inclusion ⁻¹' {x} = {genericPoint C.toScheme} := by
      ext y
      exact C.inclusion.isClosedEmbedding.injective.eq_iff
    rw [hEq] at hPre
    obtain ⟨y,hy⟩ := C.hasNonGenericPoint
    have hclosure : y ∈ closure ({genericPoint C.toScheme} : Set C.toScheme) := by
      rw [(genericPoint_spec C.toScheme).def]
      trivial
    rw [hPre.closure_eq] at hclosure
    exact hy (Set.mem_singleton_iff.mp hclosure)
  refine ⟨w,?_⟩
  exact hp.symm.trans (congrArg (wallCurveInclusion K w) hpη)

end

end Uniruledness.AbelianCover
