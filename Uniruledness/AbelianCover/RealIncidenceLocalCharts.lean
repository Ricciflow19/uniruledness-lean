import Uniruledness.AbelianCover.NormalizationRealIncidenceDeformation
import Uniruledness.AbelianCover.RealIncidenceParameterizedChart
import Uniruledness.AbelianCover.IncidenceIntervalHalfSpace
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas

/-!
# Actual open charts on the compact real incidence deformation
-/

namespace Uniruledness.AbelianCover

open Set Topology Filter Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev U := Fin 3 → ℝ
private abbrev J (d : Fin 4) := {j : Fin 4 // j ≠ d}
private abbrev R (d : Fin 4) := J d → ℝ
private abbrev E (d : Fin 4) := ℝ × (U × R d)
private abbrev V (d : Fin 4) := (ℝ × R d) × U
private abbrev T := ↥(Set.Icc (0 : ℝ) 1)
private abbrev B := ↥toricRealPoints
private abbrev P := ↥(realProjectivePoints (Fin 4))
private abbrev M := ↥normalizationRealIncidence
private abbrev H := T × U

private theorem realProjectiveCoordinateMap_injective (d : Fin 4) : Function.Injective (realProjectiveCoordinateMap d) := by
  intro x y h
  exact (realProjectiveCoordinateChart d).symm.injOn (by simp) (by simp) h

/-- The branch pivot is nonzero at a solution whenever the radical pivot is nonzero. -/
theorem realIncidenceLocalEquation_pivot_nonzero (i : MaximalChart) (d : Fin 4) (t : T) (z : U) (u : R d)
    (h : realProjectiveCubicMap t (realProjectiveCoordinateMap d u) =
      toricRealBranchProjectiveMap (toricRealVertexMap i z)) : realToricBranchVector i z d ≠ 0 := by
  let x := realProjectiveChartVector d u
  let b := realHomogeneousCubicDeformation t.val x
  have hB := realProjectiveAffineCubic_pivot_ne_zero d t.val t.property u
  change realProjectiveCubicMap t (realProjectivePoint x (realProjectiveChartVector_ne_zero d u)) = _ at h
  rw [realProjectiveCubicMap_rep, toricRealBranchProjectiveMap_vertexMap] at h
  obtain ⟨a, ha⟩ := (realProjectivePoint_eq_iff _ _ _ _).mp h
  have hA : a * realToricBranchVector i z d = b d := congrFun ha d
  intro hZero
  exact hB (hA.symm.trans (by rw [hZero, mul_zero]))

/-- In the real toric vertex and radical pivot charts, the global incidence
condition is exactly the vanishing of the three affine incidence equations. -/
theorem realIncidenceLocalEquation_zero_iff (i : MaximalChart) (d : Fin 4) (t : T) (z : U) (u : R d)
    (hd : realToricBranchVector i z d ≠ 0) :
    realProjectiveCubicMap t (realProjectiveCoordinateMap d u) = toricRealBranchProjectiveMap (toricRealVertexMap i z) ↔
      realIncidenceLocalEquation i d t.val (z, u) = 0 := by
  rw [realProjectiveCubicMap_coordinateMap, toricRealBranchProjectiveMap_vertexMap,
    realProjectivePoint_normalize _ _ d hd, (realProjectiveCoordinateMap_injective d).eq_iff]
  exact sub_eq_zero.symm

private def incidenceCoords (i : MaximalChart) (d : Fin 4) (p : M) : E d :=
  (p.val.1.val, toricRealVertexChart i p.val.2.1, realProjectiveCoordinateChart d p.val.2.2)

private def incidenceSheet (i : MaximalChart) (d : Fin 4) : Set M :=
  {p | p.val.2.1 ∈ (toricRealVertexChart i).source ∧ p.val.2.2 ∈ (realProjectiveCoordinateChart d).source}

private theorem incidenceSheet_isOpen (i : MaximalChart) (d : Fin 4) : IsOpen (incidenceSheet i d) := by
  let f (p : M) : B := p.val.2.1
  let g (p : M) : P := p.val.2.2
  have hf : Continuous f := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hg : Continuous g := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  exact ((toricRealVertexChart i).open_source.preimage hf).inter ((realProjectiveCoordinateChart d).open_source.preimage hg)

private theorem incidenceCoords_continuousOn (i : MaximalChart) (d : Fin 4) :
    ContinuousOn (incidenceCoords i d) (incidenceSheet i d) := by
  let f (p : M) : B := p.val.2.1
  let g (p : M) : P := p.val.2.2
  let t (p : M) : ℝ := p.val.1.val
  have hf : Continuous f := continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  have hg : Continuous g := continuous_snd.comp (continuous_snd.comp continuous_subtype_val)
  have ht : Continuous t := continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have h₁ := (toricRealVertexChart i).continuousOn.comp hf.continuousOn
    (fun p (hp : p ∈ incidenceSheet i d) => hp.1)
  have h₂ := (realProjectiveCoordinateChart d).continuousOn.comp hg.continuousOn
    (fun p (hp : p ∈ incidenceSheet i d) => hp.2)
  exact ht.continuousOn.prodMk (h₁.prodMk h₂)

private def localTargetEmbedding (d : Fin 4) (p : H) : V d := ((p.1.val, 0), p.2)

private theorem localTargetEmbedding_continuous (d : Fin 4) : Continuous (localTargetEmbedding d) :=
  ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const).prodMk continuous_snd

/-- Data of a smooth incidence chart at an actual interpolation point. -/
structure RealIncidenceChartData (p : M) where
  vertex : MaximalChart
  pivot : Fin 4
  ambient : OpenPartialHomeomorph (E pivot) (V pivot)
  center_sheet : p ∈ incidenceSheet vertex pivot
  center_mem : incidenceCoords vertex pivot p ∈ ambient.source
  smooth : ContDiffOn ℝ ∞ ambient ambient.source
  smooth_inverse : ContDiffOn ℝ ∞ ambient.symm ambient.target
  level : ∀ v ∈ ambient.source, (ambient v).1 = realIncidenceLevelMap vertex pivot v
  pivot_ne_zero : ∀ v ∈ ambient.source, realToricBranchVector vertex v.2.1 pivot ≠ 0

set_option maxRecDepth 3072 in
set_option maxHeartbeats 9500000 in
/-- The local regular-fiber coordinates cover the actual compact incidence space. -/
theorem realIncidenceChartData_exists (p : M) : Nonempty (RealIncidenceChartData p) := by
  have hExists : ∃ i : MaximalChart, p.val.2.1 ∈ (toricRealVertexChart i).source := by
    letI := toricFixedRealChartedSpace
    obtain ⟨i, hi⟩ := chart_mem_atlas U p.val.2.1
    exact ⟨i, show p.val.2.1 ∈ (toricRealVertexChart i).source from hi.symm ▸ mem_chart_source U p.val.2.1⟩
  obtain ⟨i, hI⟩ := hExists
  obtain ⟨d, hD⟩ := realProjectiveCoordinateChart_cover p.val.2.2
  let t := p.val.1
  let z := toricRealVertexChart i p.val.2.1
  let u := realProjectiveCoordinateChart d p.val.2.2
  have hY : toricRealVertexMap i z = p.val.2.1 := (toricRealVertexChart i).left_inv hI
  have hR : realProjectiveCoordinateMap d u = p.val.2.2 := (realProjectiveCoordinateChart d).left_inv hD
  have hEq : realProjectiveCubicMap t (realProjectiveCoordinateMap d u) =
      toricRealBranchProjectiveMap (toricRealVertexMap i z) := by rw [hR, hY]; exact p.property
  have hd := realIncidenceLocalEquation_pivot_nonzero i d t z u hEq
  have hSol : realProjectiveAffineCubic d t.val u = realToricBranchRatios i d z :=
    sub_eq_zero.mp ((realIncidenceLocalEquation_zero_iff i d t z u hd).mp hEq)
  obtain ⟨e, he, _, hs, hi, hLvl, hPivot⟩ := realIncidenceLevelMap_exists_parameterizedChart i d t.val t.property z u hd hSol
  exact ⟨⟨i, d, e, ⟨hI, hD⟩, he, hs, hi, hLvl, hPivot⟩⟩

/-- The domain on the compact incidence space represented by one ambient regular-fiber chart. -/
def RealIncidenceChartData.source {p : M} (A : RealIncidenceChartData p) : Set M :=
  incidenceSheet A.vertex A.pivot ∩ (incidenceCoords A.vertex A.pivot) ⁻¹' A.ambient.source

private theorem RealIncidenceChartData.source_isOpen {p : M} (A : RealIncidenceChartData p) : IsOpen A.source :=
  (incidenceCoords_continuousOn A.vertex A.pivot).isOpen_inter_preimage
    (incidenceSheet_isOpen A.vertex A.pivot) A.ambient.open_source

private def RealIncidenceChartData.target {p : M} (A : RealIncidenceChartData p) : Set H :=
  localTargetEmbedding A.pivot ⁻¹' A.ambient.target

private theorem RealIncidenceChartData.localEquation {p : M} (A : RealIncidenceChartData p) (q : M) (hq : q ∈ A.source) :
    realIncidenceLocalEquation A.vertex A.pivot q.val.1.val (incidenceCoords A.vertex A.pivot q).2 = 0 := by
  let z := toricRealVertexChart A.vertex q.val.2.1
  let u := realProjectiveCoordinateChart A.pivot q.val.2.2
  have hY : toricRealVertexMap A.vertex z = q.val.2.1 := (toricRealVertexChart A.vertex).left_inv hq.1.1
  have hR : realProjectiveCoordinateMap A.pivot u = q.val.2.2 := (realProjectiveCoordinateChart A.pivot).left_inv hq.1.2
  have hd := A.pivot_ne_zero (incidenceCoords A.vertex A.pivot q) hq.2
  apply (realIncidenceLocalEquation_zero_iff A.vertex A.pivot q.val.1 z u hd).mp
  rw [hY, hR]
  exact q.property

private def RealIncidenceChartData.forward {p : M} (A : RealIncidenceChartData p) (q : M) : H :=
  (q.val.1, (A.ambient (incidenceCoords A.vertex A.pivot q)).2)

private theorem RealIncidenceChartData.forward_embed {p : M} (A : RealIncidenceChartData p) (q : M) (hq : q ∈ A.source) :
    localTargetEmbedding A.pivot (A.forward q) = A.ambient (incidenceCoords A.vertex A.pivot q) := by
  apply Prod.ext
  · change (q.val.1.val, (0 : R A.pivot)) = (A.ambient (incidenceCoords A.vertex A.pivot q)).1
    rw [A.level _ hq.2]
    change (q.val.1.val, (0 : R A.pivot)) = (q.val.1.val, realIncidenceLocalEquation A.vertex A.pivot q.val.1.val
      (incidenceCoords A.vertex A.pivot q).2)
    rw [A.localEquation q hq]
  · rfl

private def RealIncidenceChartData.backRaw {p : M} (A : RealIncidenceChartData p) (w : H) : T × (B × P) :=
  let v := A.ambient.symm (localTargetEmbedding A.pivot w)
  (w.1, (toricRealVertexMap A.vertex v.2.1, realProjectiveCoordinateMap A.pivot v.2.2))

private theorem RealIncidenceChartData.backTime {p : M} (A : RealIncidenceChartData p) (w : H) (hw : w ∈ A.target) :
    (A.ambient.symm (localTargetEmbedding A.pivot w)).1 = w.1.val := by
  have h := A.level _ (A.ambient.map_target hw)
  rw [A.ambient.right_inv hw] at h
  exact (congrArg (fun x : ℝ × R A.pivot => x.1) h).symm

private theorem RealIncidenceChartData.backRaw_mem {p : M} (A : RealIncidenceChartData p) (w : H) (hw : w ∈ A.target) :
    A.backRaw w ∈ normalizationRealIncidence := by
  let v := A.ambient.symm (localTargetEmbedding A.pivot w)
  have hv : v ∈ A.ambient.source := A.ambient.map_target hw
  have h := A.level v hv
  change (A.ambient (A.ambient.symm (localTargetEmbedding A.pivot w))).1 = _ at h
  rw [A.ambient.right_inv hw] at h
  have hEq : realIncidenceLocalEquation A.vertex A.pivot v.1 v.2 = 0 :=
    (congrArg (fun x : ℝ × R A.pivot => x.2) h).symm
  have ht : v.1 = w.1.val := A.backTime w hw
  rw [ht] at hEq
  exact (realIncidenceLocalEquation_zero_iff A.vertex A.pivot w.1 v.2.1 v.2.2 (A.pivot_ne_zero v hv)).mpr hEq

private def RealIncidenceChartData.back {p : M} (A : RealIncidenceChartData p) (w : H) : M := by
  classical
  exact if hw : w ∈ A.target then ⟨A.backRaw w, A.backRaw_mem w hw⟩ else p

private theorem RealIncidenceChartData.back_coe {p : M} (A : RealIncidenceChartData p) (w : H) (hw : w ∈ A.target) :
    (A.back w).val = A.backRaw w := by
  classical
  simp [RealIncidenceChartData.back, hw]

private theorem RealIncidenceChartData.back_coords {p : M} (A : RealIncidenceChartData p) (w : H) (hw : w ∈ A.target) :
    incidenceCoords A.vertex A.pivot (A.back w) = A.ambient.symm (localTargetEmbedding A.pivot w) := by
  let v := A.ambient.symm (localTargetEmbedding A.pivot w)
  change ((A.back w).val.1.val, toricRealVertexChart A.vertex (A.back w).val.2.1,
    realProjectiveCoordinateChart A.pivot (A.back w).val.2.2) = v
  rw [A.back_coe w hw]
  change (w.1.val, toricRealVertexChart A.vertex (toricRealVertexMap A.vertex v.2.1),
    realProjectiveCoordinateChart A.pivot (realProjectiveCoordinateMap A.pivot v.2.2)) = v
  exact Prod.ext (A.backTime w hw).symm (Prod.ext ((toricRealVertexChart A.vertex).right_inv (by simp))
    ((realProjectiveCoordinateChart A.pivot).right_inv (by simp)))

private theorem RealIncidenceChartData.back_mem {p : M} (A : RealIncidenceChartData p) (w : H) (hw : w ∈ A.target) :
    A.back w ∈ A.source := by
  refine ⟨?_, ?_⟩
  · change (A.back w).val.2.1 ∈ (toricRealVertexChart A.vertex).source ∧
      (A.back w).val.2.2 ∈ (realProjectiveCoordinateChart A.pivot).source
    rw [A.back_coe w hw]
    exact ⟨(toricRealVertexChart A.vertex).map_target (by simp), (realProjectiveCoordinateChart A.pivot).map_target (by simp)⟩
  · change incidenceCoords A.vertex A.pivot (A.back w) ∈ A.ambient.source
    rw [A.back_coords w hw]
    exact A.ambient.map_target hw

/-- The actual incidence chart restricts the regular-fiber chart to the
zero equations and the closed parameter interval. -/
def RealIncidenceChartData.chart {p : M} (A : RealIncidenceChartData p) : OpenPartialHomeomorph M H := by
  classical
  refine
    { toFun := A.forward
      invFun := A.back
      source := A.source
      target := A.target
      map_source' := ?_
      map_target' := A.back_mem
      left_inv' := ?_
      right_inv' := ?_
      open_source := A.source_isOpen
      open_target := A.ambient.open_target.preimage (localTargetEmbedding_continuous A.pivot)
      continuousOn_toFun := ?_
      continuousOn_invFun := ?_ }
  · intro q hq
    change localTargetEmbedding A.pivot (A.forward q) ∈ A.ambient.target
    rw [A.forward_embed q hq]
    exact A.ambient.map_source hq.2
  · intro q hq
    have hW : A.forward q ∈ A.target := by
      change localTargetEmbedding A.pivot (A.forward q) ∈ A.ambient.target
      rw [A.forward_embed q hq]
      exact A.ambient.map_source hq.2
    apply Subtype.ext
    rw [A.back_coe _ hW]
    have hInv : A.ambient.symm (localTargetEmbedding A.pivot (A.forward q)) = incidenceCoords A.vertex A.pivot q := by
      rw [A.forward_embed q hq, A.ambient.left_inv hq.2]
    change ((A.forward q).1, (toricRealVertexMap A.vertex (A.ambient.symm (localTargetEmbedding A.pivot (A.forward q))).2.1,
      realProjectiveCoordinateMap A.pivot (A.ambient.symm (localTargetEmbedding A.pivot (A.forward q))).2.2)) = q.val
    rw [hInv]
    exact Prod.ext rfl (Prod.ext ((toricRealVertexChart A.vertex).left_inv hq.1.1)
      ((realProjectiveCoordinateChart A.pivot).left_inv hq.1.2))
  · intro w hw
    apply Prod.ext
    · change (A.back w).val.1 = w.1
      rw [A.back_coe w hw]
      rfl
    · change (A.ambient (incidenceCoords A.vertex A.pivot (A.back w))).2 = w.2
      rw [A.back_coords w hw, A.ambient.right_inv hw]
      rfl
  · have hC := (incidenceCoords_continuousOn A.vertex A.pivot).mono (show A.source ⊆ incidenceSheet A.vertex A.pivot from inter_subset_left)
    exact (continuous_fst.comp continuous_subtype_val).continuousOn.prodMk
      (continuous_snd.comp_continuousOn (A.ambient.continuousOn.comp hC (fun _ hq => hq.2)))
  · have hC : ContinuousOn (fun w : H => A.ambient.symm (localTargetEmbedding A.pivot w)) A.target :=
      A.ambient.symm.continuousOn.comp (localTargetEmbedding_continuous A.pivot).continuousOn (fun _ hw => hw)
    have hY : Continuous (toricRealVertexMap A.vertex) :=
      ((toricComplexVertexMap_openEmbedding A.vertex).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
    have hR : Continuous (realProjectiveCoordinateMap A.pivot) := continuousOn_univ.mp (by
      have h := (realProjectiveCoordinateChart A.pivot).symm.continuousOn
      change ContinuousOn (realProjectiveCoordinateMap A.pivot) (realProjectiveCoordinateChart A.pivot).target at h
      rw [realProjectiveCoordinateChart_target] at h
      exact h)
    have hRaw : ContinuousOn A.backRaw A.target :=
      continuous_fst.continuousOn.prodMk ((hY.comp_continuousOn (continuous_fst.comp_continuousOn
        (continuous_snd.comp_continuousOn hC))).prodMk
        (hR.comp_continuousOn (continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hC))))
    apply Topology.IsEmbedding.subtypeVal.isInducing.continuousOn_iff.mpr
    exact hRaw.congr fun w hw => A.back_coe w hw

/-- Each actual interpolation point belongs to its chosen open incidence chart. -/
theorem RealIncidenceChartData.center_mem_chart_source {p : M} (A : RealIncidenceChartData p) : p ∈ A.chart.source :=
  ⟨A.center_sheet, A.center_mem⟩

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev H4 := EuclideanHalfSpace 4

/-- Convert an incidence chart to an ordinary half-space chart by using the
parameter from the lower or upper end of the interval. -/
def RealIncidenceChartData.halfChart {p : M} (A : RealIncidenceChartData p) (upper : Bool) :
    OpenPartialHomeomorph M H4 := A.chart.trans (incidenceIntervalHalfSpaceChart upper)

private def ambientInputEmbedding (d : Fin 4) (upper : Bool) (w : E4) : V d :=
  (( (incidenceHalfSpaceAmbientInv upper w).1, 0), (incidenceHalfSpaceAmbientInv upper w).2)

private theorem ambientInputEmbedding_contDiff (d : Fin 4) (upper : Bool) : ContDiff ℝ ∞ (ambientInputEmbedding d upper) :=
  (((contDiff_fst.comp (incidenceHalfSpaceAmbientInv_contDiff upper)).prodMk contDiff_const).prodMk
    (contDiff_snd.comp (incidenceHalfSpaceAmbientInv_contDiff upper)))

private def ambientIncidenceTransition {p q : M} (A : RealIncidenceChartData p) (B : RealIncidenceChartData q)
    (v : E A.pivot) : E B.pivot :=
  (v.1, (toricRealVertexChart B.vertex (toricRealVertexMap A.vertex v.2.1),
    realProjectiveCoordinateChart B.pivot (realProjectiveCoordinateMap A.pivot v.2.2)))

private def ambientOutput {p : M} (B : RealIncidenceChartData p) (upper : Bool) (v : E B.pivot) : E4 :=
  incidenceHalfSpaceAmbient upper (v.1, (B.ambient v).2)

private theorem RealIncidenceChartData.coords_transition {p q r : M} (A : RealIncidenceChartData p) (B : RealIncidenceChartData q)
    (hA : r ∈ A.source) (hB : r ∈ B.source) :
    incidenceCoords B.vertex B.pivot r = ambientIncidenceTransition A B (incidenceCoords A.vertex A.pivot r) := by
  have hY : toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1) = r.val.2.1 :=
    (toricRealVertexChart A.vertex).left_inv hA.1.1
  have hR : realProjectiveCoordinateMap A.pivot (realProjectiveCoordinateChart A.pivot r.val.2.2) = r.val.2.2 :=
    (realProjectiveCoordinateChart A.pivot).left_inv hA.1.2
  change (r.val.1.val, toricRealVertexChart B.vertex r.val.2.1, realProjectiveCoordinateChart B.pivot r.val.2.2) =
    (r.val.1.val, toricRealVertexChart B.vertex (toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1)),
      realProjectiveCoordinateChart B.pivot (realProjectiveCoordinateMap A.pivot (realProjectiveCoordinateChart A.pivot r.val.2.2)))
  rw [hY, hR]

private theorem RealIncidenceChartData.halfChart_inverse_coords {p : M} (A : RealIncidenceChartData p) (upper : Bool)
    (w : E4) (hw : w ∈ range (𝓡∂ 4)) (hT : (𝓡∂ 4).symm w ∈ (A.halfChart upper).target) :
    incidenceCoords A.vertex A.pivot ((A.halfChart upper).symm ((𝓡∂ 4).symm w)) =
      A.ambient.symm (ambientInputEmbedding A.pivot upper w) := by
  let y := (𝓡∂ 4).symm w
  let j := incidenceIntervalHalfSpaceChart upper
  let v := j.symm y
  have hy : y ∈ j.target := hT.1
  have hv : v ∈ A.chart.target := hT.2
  have hEq := incidenceIntervalHalfSpaceChart_inverse_ambient upper y hy
  have hyW : y.val = w := (𝓡∂ 4).right_inv hw
  rw [hyW] at hEq
  have hEmbed : localTargetEmbedding A.pivot v = ambientInputEmbedding A.pivot upper w := by
    change ((v.1.val, (0 : R A.pivot)), v.2) = _
    exact congrArg (fun u : ℝ × U => ((u.1, (0 : R A.pivot)), u.2)) hEq
  change incidenceCoords A.vertex A.pivot (A.back v) = _
  rw [A.back_coords v hv, hEmbed]

private theorem RealIncidenceChartData.halfChart_model_apply {p q : M} (A : RealIncidenceChartData p) (upper : Bool) :
    (𝓡∂ 4) (A.halfChart upper q) = ambientOutput A upper (incidenceCoords A.vertex A.pivot q) := rfl

set_option maxRecDepth 3072 in
set_option maxHeartbeats 10000000 in
/-- The changes of actual incidence half-space charts are smooth in the
ordinary Euclidean extensions of those charts. -/
theorem RealIncidenceChartData.halfChart_transition_contDiffOn {p q : M} (A : RealIncidenceChartData p) (B : RealIncidenceChartData q)
    (a b : Bool) : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (A.halfChart a).symm.trans (B.halfChart b) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((A.halfChart a).symm.trans (B.halfChart b)).source ∩ range (𝓡∂ 4)) := by
  let I := 𝓡∂ 4
  let c := A.halfChart a
  let d := B.halfChart b
  let S := I.symm ⁻¹' (c.symm.trans d).source ∩ range I
  let F (w : E4) := ambientOutput B b (ambientIncidenceTransition A B (A.ambient.symm (ambientInputEmbedding A.pivot a w)))
  have hEquation (w : E4) (hw : w ∈ S) :
      ((I : H4 → E4) ∘ (c.symm.trans d) ∘ I.symm) w = F w := by
    let y := I.symm w
    let r := c.symm y
    have hT : y ∈ c.target := hw.1.1
    have hrA : r ∈ A.source := (c.map_target hT).1
    have hrB : r ∈ B.source := hw.1.2.1
    have hC := A.halfChart_inverse_coords a w hw.2 hT
    have hChange := A.coords_transition B hrA hrB
    change I (d r) = _
    rw [B.halfChart_model_apply, hChange, hC]
  intro w hw
  have hwS : w ∈ S := hw
  let y := I.symm w
  let r := c.symm y
  let v := incidenceCoords A.vertex A.pivot r
  let u := incidenceCoords B.vertex B.pivot r
  have hT : y ∈ c.target := hwS.1.1
  have hrA : r ∈ A.source := (c.map_target hT).1
  have hrB : r ∈ B.source := hwS.1.2.1
  have hC : v = A.ambient.symm (ambientInputEmbedding A.pivot a w) := A.halfChart_inverse_coords a w hwS.2 hT
  have hU : u = ambientIncidenceTransition A B v := A.coords_transition B hrA hrB
  have hA : v ∈ A.ambient.source := hrA.2
  have hB : u ∈ B.ambient.source := hrB.2
  have hTarget : ambientInputEmbedding A.pivot a w ∈ A.ambient.target := by
    let l := (incidenceIntervalHalfSpaceChart a).symm y
    have hl : l ∈ A.target := hT.2
    have hEq := incidenceIntervalHalfSpaceChart_inverse_ambient a y hT.1
    have hy : y.val = w := I.right_inv hwS.2
    rw [hy] at hEq
    have he : localTargetEmbedding A.pivot l = ambientInputEmbedding A.pivot a w :=
      congrArg (fun k : ℝ × U => ((k.1, (0 : R A.pivot)), k.2)) hEq
    rw [← he]
    exact hl
  have hInv : ContDiffAt ℝ ∞ (fun w => A.ambient.symm (ambientInputEmbedding A.pivot a w)) w :=
    (A.smooth_inverse.contDiffAt (A.ambient.open_target.mem_nhds hTarget)).comp w
      (ambientInputEmbedding_contDiff A.pivot a).contDiffAt
  have hBase : toricRealVertexMap A.vertex v.2.1 ∈ (toricRealVertexChart B.vertex).source := by
    change toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1) ∈ _
    rw [show toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1) = r.val.2.1 from
      (toricRealVertexChart A.vertex).left_inv hrA.1.1]
    exact hrB.1.1
  have hRad : realProjectiveCoordinateMap A.pivot v.2.2 ∈ (realProjectiveCoordinateChart B.pivot).source := by
    change realProjectiveCoordinateMap A.pivot (realProjectiveCoordinateChart A.pivot r.val.2.2) ∈ _
    rw [show realProjectiveCoordinateMap A.pivot (realProjectiveCoordinateChart A.pivot r.val.2.2) = r.val.2.2 from
      (realProjectiveCoordinateChart A.pivot).left_inv hrA.1.2]
    exact hrB.1.2
  have hChange : ContDiffAt ℝ ∞ (ambientIncidenceTransition A B) v := by
    have h1 : ContDiffAt ℝ ∞ (fun v : E A.pivot => v.2.1) v := (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun v : E A.pivot => v.2.2) v := (contDiff_snd.comp contDiff_snd).contDiffAt
    have hy := (toricRealVertexChart_transition_contDiffAt A.vertex B.vertex v.2.1 hBase).comp v h1
    have hr := (realProjectiveCoordinateChart_transition_contDiffAt A.pivot B.pivot v.2.2 hRad).comp v h2
    exact contDiff_fst.contDiffAt.prodMk (hy.prodMk hr)
  have hOut : ContDiffAt ℝ ∞ (ambientOutput B b) u := by
    have hSmooth := B.smooth.contDiffAt (B.ambient.open_source.mem_nhds hB)
    exact (incidenceHalfSpaceAmbient_contDiff b).contDiffAt.comp u
      (contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.comp u hSmooth))
  have hLocal : ContDiffAt ℝ ∞ F w := by
    rw [hU] at hOut
    rw [hC] at hChange hOut
    have hMiddle := hChange.comp w hInv
    have hCombined := hOut.comp w hMiddle
    exact hCombined
  exact hLocal.contDiffWithinAt.congr (fun w' hw' => hEquation w' hw') (hEquation w hwS)

private def chosenIncidenceData (p : M) := Classical.choice (realIncidenceChartData_exists p)
private def chosenIncidenceUpper (p : M) : Bool := if p.val.1.val < 1 then false else true

private theorem chosenIncidenceHalfChart_center (p : M) :
    p ∈ ((chosenIncidenceData p).halfChart (chosenIncidenceUpper p)).source := by
  refine ⟨(chosenIncidenceData p).center_mem_chart_source, ?_⟩
  change incidenceParameterFlip (chosenIncidenceUpper p) p.val.1.val < 1
  by_cases hp : p.val.1.val < 1
  · simp [chosenIncidenceUpper, hp, incidenceParameterFlip]
  · have hP : p.val.1.val = 1 := le_antisymm p.val.1.property.2 (le_of_not_gt hp)
    simp [chosenIncidenceUpper, hP, incidenceParameterFlip]

/-- The compact incidence deformation has an ordinary four-dimensional half-space atlas. -/
@[instance_reducible]
def normalizationRealIncidenceChartedSpace : ChartedSpace H4 M where
  atlas := range fun p => (chosenIncidenceData p).halfChart (chosenIncidenceUpper p)
  chartAt p := (chosenIncidenceData p).halfChart (chosenIncidenceUpper p)
  mem_chart_source := chosenIncidenceHalfChart_center
  chart_mem_atlas p := mem_range_self p

/-- The compact real incidence deformation is a genuine smooth four-manifold with boundary. -/
theorem normalizationRealIncidence_isManifold :
    letI := normalizationRealIncidenceChartedSpace
    IsManifold (𝓡∂ 4) ∞ M := by
  let := normalizationRealIncidenceChartedSpace
  apply isManifold_of_contDiffOn
  intro e f he hf
  obtain ⟨p, rfl⟩ := he
  obtain ⟨q, rfl⟩ := hf
  exact (chosenIncidenceData p).halfChart_transition_contDiffOn (chosenIncidenceData q)
    (chosenIncidenceUpper p) (chosenIncidenceUpper q)

/-- The boundary of the actual compact interpolation consists precisely of
the two endpoint fibers. There is no additional boundary from the incidence equations. -/
theorem normalizationRealIncidence_isBoundaryPoint_iff (p : M) :
    letI := normalizationRealIncidenceChartedSpace
    (𝓡∂ 4).IsBoundaryPoint p ↔ p.val.1.val = 0 ∨ p.val.1.val = 1 := by
  letI := normalizationRealIncidenceChartedSpace
  letI := normalizationRealIncidence_isManifold
  let I := 𝓡∂ 4
  let c := chartAt H4 p
  have hp : p ∈ c.source := mem_chart_source H4 p
  have hRange : (c.extend I) p ∈ range I := ⟨c p, rfl⟩
  have hInt : (c.extend I) p ∈ interior (range I) ↔ (c.extend I) p ∈ interior (c.extend I).target :=
    ⟨c.mem_interior_extend_target (c.map_source hp), fun hz =>
      c.interior_extend_target_subset_interior_range (I := I) hz⟩
  have hBoundary : I.IsBoundaryPoint p ↔ (c.extend I) p ∈ frontier (range I) := by
    rw [I.isBoundaryPoint_iff_not_isInteriorPoint, I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
      (chart_mem_atlas H4 p) hp, ← hInt]
    simpa only [not_not] using (mem_interior_iff_notMem_frontier hRange).not
  rw [hBoundary]
  change (c.extend (𝓡∂ 4)) p ∈ frontier (range (𝓡∂ 4)) ↔ _
  rw [frontier_range_modelWithCornersEuclideanHalfSpace]
  change 0 = (incidenceHalfSpaceAmbient (chosenIncidenceUpper p)
    (p.val.1.val, ((chosenIncidenceData p).ambient
      (incidenceCoords (chosenIncidenceData p).vertex (chosenIncidenceData p).pivot p)).2)) 0 ↔ _
  rw [incidenceHalfSpaceAmbient, incidenceParameterLinearEquiv_first, eq_comm]
  by_cases ht : p.val.1.val < 1
  · simp [chosenIncidenceUpper, ht, incidenceParameterFlip, ne_of_lt ht]
  · have he : p.val.1.val = 1 := le_antisymm p.val.1.property.2 (le_of_not_gt ht)
    simp [chosenIncidenceUpper, he, incidenceParameterFlip]

end

end Uniruledness.AbelianCover
