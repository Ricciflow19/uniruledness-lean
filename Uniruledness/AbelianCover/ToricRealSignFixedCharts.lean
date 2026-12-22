import Uniruledness.AbelianCover.ToricRealSignInvolution
import Uniruledness.AbelianCover.ToricBranchComplementAffineFundamentalGroup
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The fixed coordinates of the real torus sign involution
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev R := toricRealPoints
private abbrev V := Fin 3 → ℂ
private abbrev σ := toricRealSignInvolution

/-- The integral sign exponents in the eight actual smooth maximal cones. -/
theorem toricVertexSignExponent_table : toricVertexSignExponent =
    ![![0, 0, -1], ![0, 0, -1], ![0, 0, -1], ![0, 0, -1],
      ![1, 0, 0], ![1, 0, 0], ![1, 0, 0], ![-1, 1, 1]] := by
  funext i k
  fin_cases i <;> fin_cases k <;> decide

/-- Seven vertex charts have reflection on one real coordinate; the last
vertex chart has simultaneous reversal of all three. -/
theorem toricRealVertexSignMap_table (i : MaximalChart) (x : U) :
    toricRealVertexSignMap i x =
      if i.val < 4 then ![x 0, x 1, -x 2]
      else if i = 7 then -x else ![-x 0, x 1, x 2] := by
  funext k
  fin_cases i <;> fin_cases k <;> norm_num [toricRealVertexSignMap, toricVertexSignExponent_table]

private theorem toricRealVertexMap_injective (i : MaximalChart) : Function.Injective (toricRealVertexMap i) := by
  intro z w h
  exact (toricRealVertexChart i).symm.injOn (by simp) (by simp) h

/-- A vertex chart represents a fixed point exactly when its reflected coordinates vanish. -/
theorem toricRealSignInvolution_fixed_vertex_iff (i : MaximalChart) (x : U) :
    toricRealSignInvolution (toricRealVertexMap i x) = toricRealVertexMap i x ↔
    (if i.val < 4 then x 2 = 0 else if i = 7 then x = 0 else x 0 = 0) := by
  rw [toricRealSignInvolution_vertexMap, (toricRealVertexMap_injective i).eq_iff, toricRealVertexSignMap_table]
  split
  · constructor
    · intro h
      have h₂ := congrFun h 2
      change -x 2 = x 2 at h₂
      linarith
    · intro h
      funext k
      fin_cases k <;> simp [h]
  · split
    · constructor
      · intro h
        funext k
        have hK := congrFun h k
        change -x k = x k at hK
        change x k = 0
        linarith
      · intro h
        rw [h, neg_zero]
    · constructor
      · intro h
        have h₀ := congrFun h 0
        change -x 0 = x 0 at h₀
        linarith
      · intro h
        funext k
        fin_cases k <;> simp [h]

/-- The last actual maximal cone has the isolated fixed vertex. -/
def toricRealSignIsolatedPoint : R := toricRealVertexMap 7 0

@[simp] theorem toricRealSignIsolatedPoint_fixed : σ toricRealSignIsolatedPoint = toricRealSignIsolatedPoint := by
  change toricRealSignInvolution (toricRealVertexMap 7 0) = toricRealVertexMap 7 0
  rw [toricRealSignInvolution_fixed_vertex_iff]
  simp

/-- The isolated vertex is the only fixed point in its real affine chart. -/
theorem toricRealSignInvolution_fixed_last_chart (x : U) :
    σ (toricRealVertexMap 7 x) = toricRealVertexMap 7 x ↔ x = 0 := by
  change toricRealSignInvolution (toricRealVertexMap 7 x) = toricRealVertexMap 7 x ↔ x = 0
  rw [toricRealSignInvolution_fixed_vertex_iff]
  simp

/-- No other real affine chart contains the isolated fixed vertex. -/
theorem toricRealSignIsolatedPoint_not_mem_other_chart (i : MaximalChart) (hi : i ≠ 7) :
    toricRealSignIsolatedPoint ∉ (toricRealVertexChart i).source := by
  intro h
  have hC : toricComplexVertexMap 7 (0 : V) ∈ range (toricComplexVertexMap i) := by
    rw [toricRealVertexChart_source] at h
    change toricComplexVertexMap 7 (realToricCoordinateInclusion 0) ∈ (toricComplexVertexChart i).source at h
    rw [map_zero, toricComplexVertexChart_source] at h
    exact h
  have hO := (toricComplexVertexMap_mem_other_range_iff 7 i 0).mp hC
  have hMissing : ∃ k : Fin 3, chartFacet 7 k ∉ chartFacets i := by
    fin_cases i <;> first | decide | exact (hi rfl).elim
  obtain ⟨k, hk⟩ := hMissing
  exact (hO k hk) rfl

private theorem signMap_contDiff (i : MaximalChart) : ContDiff ℝ ∞ (toricRealVertexSignMap i) := by
  apply contDiff_pi.mpr
  intro k
  change ContDiff ℝ ∞ (fun z : U => (-1 : ℝ) ^ toricVertexSignExponent i k * z k)
  exact contDiff_const.mul ((ContinuousLinearMap.proj k : U →L[ℝ] ℝ).contDiff)

/-- The real torus action is continuous in the inherited real manifold topology. -/
theorem toricRealSignInvolution_continuous : Continuous σ := by
  rw [continuous_iff_continuousAt]
  intro q
  let := toricFixedRealChartedSpace
  obtain ⟨i, he⟩ := chart_mem_atlas U q
  have hq := mem_chart_source U q
  rw [← he] at hq
  let E := toricRealVertexChart i
  have hS : q ∈ E.source := hq
  have hMap : Continuous (toricRealVertexMap i) :=
    ((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
  have hCont : Continuous (toricRealVertexMap i ∘ toricRealVertexSignMap i) :=
    hMap.comp (signMap_contDiff i).continuous
  have hC : ContinuousAt (fun r => toricRealVertexMap i (toricRealVertexSignMap i (E r))) q :=
    hCont.continuousAt.comp (E.continuousAt hS)
  apply hC.congr
  filter_upwards [E.open_source.eventually_mem hS] with r hr
  have h := E.left_inv hr
  change toricRealVertexMap i (E r) = r at h
  change toricRealVertexMap i (toricRealVertexSignMap i (E r)) = toricRealSignInvolution r
  rw [← toricRealSignInvolution_vertexMap, h]

/-- The real torus action is smooth on the smooth real toric base. -/
theorem toricRealSignInvolution_contMDiff :
    letI := toricFixedRealChartedSpace
    ContMDiff (𝓘(ℝ, U)) (𝓘(ℝ, U)) ∞ toricRealSignInvolution := by
  let := toricFixedRealChartedSpace
  letI : IsManifold (𝓘(ℝ, U)) ∞ R := toricFixedRealPoints_isManifold
  intro q
  obtain ⟨i, he⟩ := chart_mem_atlas U q
  have hq := mem_chart_source U q
  rw [← he] at hq
  let E := toricRealVertexChart i
  have hS : q ∈ E.source := hq
  have hSign : σ q ∈ E.source := by
    have h := E.left_inv hS
    change toricRealVertexMap i (E q) = q at h
    change toricRealSignInvolution q ∈ E.source
    rw [← h, toricRealSignInvolution_vertexMap]
    apply E.map_target
    change toricRealVertexSignMap i (E q) ∈ (toricRealVertexChart i).target
    rw [toricRealVertexChart_target]
    exact mem_univ _
  have hE : E ∈ IsManifold.maximalAtlas (𝓘(ℝ, U)) ∞ R :=
    (contDiffGroupoid ∞ (𝓘(ℝ, U))).subset_maximalAtlas (mem_range_self i)
  apply (contMDiffAt_iff_of_mem_maximalAtlas hE hE hS hSign).mpr
  refine ⟨toricRealSignInvolution_continuous.continuousAt, ?_⟩
  have hEq (x : U) : E (σ (E.symm x)) = toricRealVertexSignMap i x := by
    change E (toricRealSignInvolution (toricRealVertexMap i x)) = _
    rw [toricRealSignInvolution_vertexMap]
    apply E.right_inv
    change toricRealVertexSignMap i x ∈ (toricRealVertexChart i).target
    rw [toricRealVertexChart_target]
    exact mem_univ _
  exact ((signMap_contDiff i).contDiffAt.congr_of_eventuallyEq (Eventually.of_forall hEq)).contDiffWithinAt

end

end Uniruledness.AbelianCover
