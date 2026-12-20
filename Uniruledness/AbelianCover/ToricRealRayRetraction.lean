import Uniruledness.AbelianCover.ToricRealRayScaling

/-!
# Continuous fiber retraction and scaling of real toric ray neighborhoods
-/

namespace Uniruledness.AbelianCover

open Set Filter Topology Uniruledness.AppendixA
open scoped ContDiff Topology

noncomputable section

set_option maxHeartbeats 3000000
set_option maxRecDepth 2048

private abbrev U := Fin 3 → ℝ
private abbrev R := ↥toricRealPoints

private theorem realVertexMap_continuous (i : MaximalChart) : Continuous (toricRealVertexMap i) :=
  ((toricComplexVertexMap_openEmbedding i).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _

/-- The real-ray scaling is a jointly continuous map, including the zero scale. -/
theorem toricRealRayScale_continuous (r : Fin 6) :
    Continuous (fun p : ℝ × toricRealRayNeighborhood r => toricRealRayScale r p.1 p.2) := by
  apply Topology.IsEmbedding.subtypeVal.isInducing.continuous_iff.mpr
  apply continuous_iff_continuousAt.mpr
  intro p
  obtain ⟨i, k, z, hk, hq⟩ := p.2.property
  let c := toricRealVertexChart i
  have hSrc : p.2.val ∈ c.source := hq ▸ c.map_target (by simp [c])
  have hV : Continuous (fun w : ℝ × toricRealRayNeighborhood r => w.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hCont0 := ContinuousAt.comp (f := fun w : ℝ × toricRealRayNeighborhood r => w.2.val) (x := p)
    (c.continuousAt hSrc) hV.continuousAt
  have hCont : ContinuousAt (fun w : ℝ × toricRealRayNeighborhood r => c w.2.val) p := hCont0
  have hScale : Continuous (fun w : ℝ × U => realRayScaleCoordinates k w.1 w.2) := by
    apply continuous_pi
    intro j
    by_cases hj : j = k
    · simp only [realRayScaleCoordinates, hj, ite_eq_left]
      exact continuous_fst.mul ((continuous_apply k).comp continuous_snd)
    · simp only [realRayScaleCoordinates, hj, ite_false]
      exact (continuous_apply j).comp continuous_snd
  have hPair : ContinuousAt (fun w : ℝ × toricRealRayNeighborhood r => (w.1, c w.2.val)) p :=
    continuous_fst.continuousAt.prodMk hCont
  have hScaled := hScale.continuousAt.comp hPair
  have hExpr0 := (realVertexMap_continuous i).continuousAt.comp hScaled
  have hExpr : ContinuousAt (fun w : ℝ × toricRealRayNeighborhood r =>
      toricRealVertexMap i (realRayScaleCoordinates k w.1 (c w.2.val))) p := hExpr0
  have hNear : (fun w : ℝ × toricRealRayNeighborhood r =>
      (toricRealRayScale r w.1 w.2).val) =ᶠ[𝓝 p]
      (fun w => toricRealVertexMap i (realRayScaleCoordinates k w.1 (c w.2.val))) := by
    filter_upwards [hV.continuousAt.eventually
      (c.open_source.eventually_mem hSrc)] with w hw
    have he : w.2 = ⟨toricRealVertexMap i (c w.2.val), ⟨i, k, c w.2.val, hk, rfl⟩⟩ :=
      Subtype.ext (c.left_inv hw).symm
    exact (congrArg (fun q => (toricRealRayScale r w.1 q).val) he).trans
      (toricRealRayScale_vertex r w.1 i k _ hk)
  exact hExpr.congr_of_eventuallyEq hNear

/-- Scaling by the product of two scalars equals successive normal-fiber scaling. -/
theorem toricRealRayScale_mul (r : Fin 6) (a b : ℝ) (q : toricRealRayNeighborhood r) :
    toricRealRayScale r a (toricRealRayScale r b q) = toricRealRayScale r (a * b) q := by
  obtain ⟨i, k, z, hk, hq⟩ := q.property
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext hq.symm
  have hB : toricRealRayScale r b q =
      ⟨toricRealVertexMap i (realRayScaleCoordinates k b z), ⟨i, k, _, hk, rfl⟩⟩ :=
    Subtype.ext ((congrArg (fun q => (toricRealRayScale r b q).val) h).trans
      (toricRealRayScale_vertex r b i k z hk))
  apply Subtype.ext
  rw [hB, toricRealRayScale_vertex r a i k _ hk, show (toricRealRayScale r (a * b) q).val =
      toricRealVertexMap i (realRayScaleCoordinates k (a * b) z) from
    (congrArg (fun q => (toricRealRayScale r (a * b) q).val) h).trans
      (toricRealRayScale_vertex r (a * b) i k z hk)]
  apply congrArg (toricRealVertexMap i)
  funext j
  by_cases hj : j = k
  · subst j
    simp [realRayScaleCoordinates, mul_assoc]
  · simp [realRayScaleCoordinates, hj]

/-- The unit scale acts identically on the whole ray neighborhood. -/
theorem toricRealRayScale_one (r : Fin 6) (q : toricRealRayNeighborhood r) :
    toricRealRayScale r 1 q = q := by
  obtain ⟨i, k, z, hk, hq⟩ := q.property
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext hq.symm
  apply Subtype.ext
  rw [congrArg (fun q => (toricRealRayScale r 1 q).val) h, toricRealRayScale_vertex r 1 i k z hk]
  have hZ : realRayScaleCoordinates k 1 z = z := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [realRayScaleCoordinates]
    · simp [realRayScaleCoordinates, hj]
  rw [hZ, hq]

/-- Fiber projection onto the actual compact real ray divisor. -/
def toricRealRayProjection (r : Fin 6) (q : toricRealRayNeighborhood r) : toricRealRayDivisor r :=
  ⟨(toricRealRayScale r 0 q).val, toricRealRayScale_zero_mem_divisor r q⟩

theorem toricRealRayProjection_continuous (r : Fin 6) : Continuous (toricRealRayProjection r) :=
  (continuous_subtype_val.comp ((toricRealRayScale_continuous r).comp
    (continuous_const.prodMk continuous_id))).subtype_mk _

/-- The projection is constant along each scalar fiber, even at zero. -/
theorem toricRealRayProjection_scale (r : Fin 6) (a : ℝ) (q : toricRealRayNeighborhood r) :
    toricRealRayProjection r (toricRealRayScale r a q) = toricRealRayProjection r q := by
  apply Subtype.ext
  change (toricRealRayScale r 0 (toricRealRayScale r a q)).val = (toricRealRayScale r 0 q).val
  rw [toricRealRayScale_mul, zero_mul]

/-- On the zero section the fiber projection is the identity. -/
theorem toricRealRayProjection_zeroSection (r : Fin 6) (p : toricRealRayDivisor r) :
    toricRealRayProjection r ⟨p.val, toricRealRayDivisor_subset_neighborhood r p.property⟩ = p := by
  obtain ⟨i, k, z, hk, hz, hq⟩ := p.property
  let q : toricRealRayNeighborhood r := ⟨p.val, toricRealRayDivisor_subset_neighborhood r p.property⟩
  have h : q = ⟨toricRealVertexMap i z, ⟨i, k, z, hk, rfl⟩⟩ := Subtype.ext hq.symm
  apply Subtype.ext
  change (toricRealRayScale r 0 q).val = p.val
  rw [h, toricRealRayScale_vertex r 0 i k z hk]
  have hZ : realRayScaleCoordinates k 0 z = z := by
    funext j
    by_cases hj : j = k
    · subst j
      simp [realRayScaleCoordinates, hz]
    · simp [realRayScaleCoordinates, hj]
  rw [hZ, hq]

/-- A chart having the given ray contains a ray-neighborhood point if and only
if it contains its zero-section projection. -/
theorem toricRealRayProjection_mem_chart_iff (r : Fin 6) (i : MaximalChart) (k : Fin 3)
    (hk : chartFacet i k = r) (q : toricRealRayNeighborhood r) :
    (toricRealRayProjection r q).val ∈ (toricRealVertexChart i).source ↔
    q.val ∈ (toricRealVertexChart i).source := by
  obtain ⟨j, l, z, hl, hq⟩ := q.property
  have h : q = ⟨toricRealVertexMap j z, ⟨j, l, z, hl, rfl⟩⟩ := Subtype.ext hq.symm
  have hRange (x : R) : x ∈ (toricRealVertexChart i).source ↔ x ∈ range (toricRealVertexMap i) := by
    constructor
    · intro hx
      exact ⟨(toricRealVertexChart i) x, (toricRealVertexChart i).left_inv hx⟩
    · rintro ⟨w, rfl⟩
      exact (toricRealVertexChart i).map_target (by simp)
  rw [hRange, hRange]
  change (toricRealRayScale r 0 q).val ∈ range (toricRealVertexMap i) ↔ q.val ∈ range (toricRealVertexMap i)
  rw [h, toricRealRayScale_vertex r 0 j l z hl, toricRealVertexMap_mem_other_range_iff,
    toricRealVertexMap_mem_other_range_iff]
  have hN (m : Fin 3) (hm : chartFacet j m ∉ chartFacets i) : m ≠ l := by
    intro hEq
    subst m
    apply hm
    rw [hl, ← hk]
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩
  constructor
  · intro h' m hm
    simpa [realRayScaleCoordinates, hN m hm] using h' m hm
  · intro h' m hm
    simpa [realRayScaleCoordinates, hN m hm] using h' m hm

end

end Uniruledness.AbelianCover
