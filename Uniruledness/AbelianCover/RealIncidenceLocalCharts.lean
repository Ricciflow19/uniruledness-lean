import Uniruledness.AbelianCover.NormalizationRealIncidenceDeformation
import Uniruledness.AbelianCover.RealIncidenceParameterizedChart
import Uniruledness.AbelianCover.IncidenceIntervalHalfSpace
import Uniruledness.AbelianCover.RealIncidenceBaseChartTransitions
import Uniruledness.AbelianCover.HalfSpaceBoundaryAtlas
import Uniruledness.AbelianCover.RealNormalizationAffineDecoding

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

def incidenceCoords (i : MaximalChart) (d : Fin 4) (p : M) : E d :=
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
/-- Every incidence chart overlap has a single ordinary extension that
is smooth on a full neighborhood of each point of the actual overlap. -/
theorem RealIncidenceChartData.halfChart_transition_extension {p q : M} (A : RealIncidenceChartData p) (B : RealIncidenceChartData q)
    (a b : Bool) :
    let I := 𝓡∂ 4
    let S := I.symm ⁻¹' ((A.halfChart a).symm.trans (B.halfChart b)).source ∩ range I
    ∃ F : E4 → E4,
      EqOn (I ∘ (A.halfChart a).symm.trans (B.halfChart b) ∘ I.symm) F S ∧
      ∀ w ∈ S, ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ F w' := by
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
  refine ⟨F,hEquation,?_⟩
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
  let g (x : E4) := A.ambient.symm (ambientInputEmbedding A.pivot a x)
  let h := ambientIncidenceTransition A B
  have hgNear : ∀ᶠ x in 𝓝 w, ContDiffAt ℝ ∞ g x := by
    have hN := (ambientInputEmbedding_contDiff A.pivot a).continuous.continuousAt.eventually
      (A.ambient.open_target.eventually_mem hTarget)
    filter_upwards [hN] with x hx
    exact (A.smooth_inverse.contDiffAt (A.ambient.open_target.mem_nhds hx)).comp x
      (ambientInputEmbedding_contDiff A.pivot a).contDiffAt
  have hY : Continuous (toricRealVertexMap A.vertex) :=
    ((toricComplexVertexMap_openEmbedding A.vertex).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
  have hR : Continuous (realProjectiveCoordinateMap A.pivot) := continuousOn_univ.mp (by
    have h := (realProjectiveCoordinateChart A.pivot).symm.continuousOn
    change ContinuousOn (realProjectiveCoordinateMap A.pivot) (realProjectiveCoordinateChart A.pivot).target at h
    rw [realProjectiveCoordinateChart_target] at h
    exact h)
  have hBaseNear : ∀ᶠ x : E A.pivot in 𝓝 v, toricRealVertexMap A.vertex x.2.1 ∈ (toricRealVertexChart B.vertex).source :=
    (hY.comp (continuous_fst.comp continuous_snd)).continuousAt.eventually
      ((toricRealVertexChart B.vertex).open_source.eventually_mem hBase)
  have hRadNear : ∀ᶠ x : E A.pivot in 𝓝 v, realProjectiveCoordinateMap A.pivot x.2.2 ∈ (realProjectiveCoordinateChart B.pivot).source :=
    (hR.comp (continuous_snd.comp continuous_snd)).continuousAt.eventually
      ((realProjectiveCoordinateChart B.pivot).open_source.eventually_mem hRad)
  have hhNear : ∀ᶠ x in 𝓝 v, ContDiffAt ℝ ∞ h x := by
    filter_upwards [hBaseNear,hRadNear] with x hxY hxR
    have h1 : ContDiffAt ℝ ∞ (fun v : E A.pivot => v.2.1) x := (contDiff_fst.comp contDiff_snd).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun v : E A.pivot => v.2.2) x := (contDiff_snd.comp contDiff_snd).contDiffAt
    have hy := (toricRealVertexChart_transition_contDiffAt A.vertex B.vertex x.2.1 hxY).comp x h1
    have hr := (realProjectiveCoordinateChart_transition_contDiffAt A.pivot B.pivot x.2.2 hxR).comp x h2
    exact contDiff_fst.contDiffAt.prodMk (hy.prodMk hr)
  have hgT : Tendsto g (𝓝 w) (𝓝 v) := by
    have hG : ContinuousAt g w := hInv.continuousAt
    change Tendsto g (𝓝 w) (𝓝 (g w)) at hG
    have he : g w = v := hC.symm
    rw [he] at hG
    exact hG
  have hhT : Tendsto h (𝓝 v) (𝓝 u) := by
    have hH : ContinuousAt h v := hChange.continuousAt
    change Tendsto h (𝓝 v) (𝓝 (h v)) at hH
    have he : h v = u := hU.symm
    rw [he] at hH
    exact hH
  have hOutNear : ∀ᶠ x in 𝓝 u, ContDiffAt ℝ ∞ (ambientOutput B b) x := by
    filter_upwards [B.ambient.open_source.eventually_mem hB] with x hx
    have hSmooth := B.smooth.contDiffAt (B.ambient.open_source.mem_nhds hx)
    exact (incidenceHalfSpaceAmbient_contDiff b).contDiffAt.comp x
      (contDiff_fst.contDiffAt.prodMk (contDiff_snd.contDiffAt.comp x hSmooth))
  filter_upwards [hgNear,hgT.eventually hhNear,(hhT.comp hgT).eventually hOutNear] with x hg hh hout
  exact hout.comp x (hh.comp x hg)

/-- The changes of actual incidence half-space charts are smooth in the
ordinary Euclidean extensions of those charts. -/
theorem RealIncidenceChartData.halfChart_transition_contDiffOn {p q : M} (A : RealIncidenceChartData p) (B : RealIncidenceChartData q)
    (a b : Bool) : ContDiffOn ℝ ∞ ((𝓡∂ 4) ∘ (A.halfChart a).symm.trans (B.halfChart b) ∘ (𝓡∂ 4).symm)
      ((𝓡∂ 4).symm ⁻¹' ((A.halfChart a).symm.trans (B.halfChart b)).source ∩ range (𝓡∂ 4)) := by
  obtain ⟨F,hEq,hF⟩ := A.halfChart_transition_extension B a b
  intro w hw
  exact ((hF w hw).self_of_nhds).contDiffWithinAt.congr (fun _ hx => hEq hx) (hEq hw)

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

/-- In the chosen actual incidence atlas, extensions can be chosen smooth
on ordinary open neighborhoods of every overlap point. -/
theorem normalizationRealIncidence_chartTransition_extensions :
    letI := normalizationRealIncidenceChartedSpace
    ∀ (c e : OpenPartialHomeomorph M H4), c ∈ atlas H4 M → e ∈ atlas H4 M →
      let I := 𝓡∂ 4
      let S := I.symm ⁻¹' (c.symm.trans e).source ∩ range I
      ∃ F : E4 → E4, EqOn (I ∘ c.symm.trans e ∘ I.symm) F S ∧
        ∀ w ∈ S, ∀ᶠ w' in 𝓝 w, ContDiffAt ℝ ∞ F w' := by
  letI := normalizationRealIncidenceChartedSpace
  intro c e hc he
  obtain ⟨p,rfl⟩ := hc
  obtain ⟨q,rfl⟩ := he
  exact (chosenIncidenceData p).halfChart_transition_extension (chosenIncidenceData q)
    (chosenIncidenceUpper p) (chosenIncidenceUpper q)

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

/-- Projection of the actual incidence space to its toric real base. -/
def normalizationRealIncidenceToricProjection (p : M) : B := p.val.2.1

set_option maxHeartbeats 8000000 in
/-- The toric projection is smooth also at the two boundary parameters. -/
theorem normalizationRealIncidenceToricProjection_contMDiff :
    letI := normalizationRealIncidenceChartedSpace
    letI := toricFixedRealChartedSpace
    ContMDiff (𝓡∂ 4) (𝓘(ℝ, U)) ∞ normalizationRealIncidenceToricProjection := by
  letI := normalizationRealIncidenceChartedSpace
  letI := toricFixedRealChartedSpace
  letI := normalizationRealIncidence_isManifold
  letI := toricFixedRealPoints_isManifold
  intro p
  let I := 𝓡∂ 4
  let A := chosenIncidenceData p
  let a := chosenIncidenceUpper p
  let c := A.halfChart a
  let q := normalizationRealIncidenceToricProjection p
  let d := chartAt U q
  obtain ⟨j, hj⟩ := chart_mem_atlas U q
  have hd : q ∈ (toricRealVertexChart j).source := hj ▸ mem_chart_source U q
  let z := I (c p)
  have hz : z ∈ range I := ⟨c p, rfl⟩
  have hp : p ∈ c.source := chosenIncidenceHalfChart_center p
  have hT : I.symm z ∈ c.target := by
    rw [I.left_inv]
    exact c.map_source hp
  have hBack : c.symm (I.symm z) = p := by
    rw [I.left_inv, c.left_inv hp]
  let V (w : E4) := A.ambient.symm (ambientInputEmbedding A.pivot a w)
  let F (w : E4) := toricRealVertexChart j (toricRealVertexMap A.vertex (V w).2.1)
  have hC : incidenceCoords A.vertex A.pivot p = V z := by
    have h := A.halfChart_inverse_coords a z hz hT
    rw [hBack] at h
    exact h
  have hTarget : ambientInputEmbedding A.pivot a z ∈ A.ambient.target := by
    let l := (incidenceIntervalHalfSpaceChart a).symm (I.symm z)
    have hl : l ∈ A.target := hT.2
    have hEq := incidenceIntervalHalfSpaceChart_inverse_ambient a (I.symm z) hT.1
    rw [show (I.symm z).val = z from I.right_inv hz] at hEq
    have he : localTargetEmbedding A.pivot l = ambientInputEmbedding A.pivot a z :=
      congrArg (fun k : ℝ × U => ((k.1, (0 : R A.pivot)), k.2)) hEq
    rw [← he]
    exact hl
  have hV : ContDiffAt ℝ ∞ V z :=
    (A.smooth_inverse.contDiffAt (A.ambient.open_target.mem_nhds hTarget)).comp z
      (ambientInputEmbedding_contDiff A.pivot a).contDiffAt
  have hProj : toricRealVertexMap A.vertex (V z).2.1 = q := by
    rw [← hC]
    exact (toricRealVertexChart A.vertex).left_inv hp.1.1.1
  have hF : ContDiffAt ℝ ∞ F z := by
    have hSmooth := toricRealVertexChart_transition_contDiffAt A.vertex j (V z).2.1 (hProj ▸ hd)
    have hCoord : ContDiffAt ℝ ∞ (fun w => (V w).2.1) z :=
      (contDiff_fst.comp contDiff_snd).contDiffAt.comp z hV
    have h := hSmooth.comp z hCoord
    exact h
  have hNear : I.symm ⁻¹' c.target ∈ 𝓝[range I] z :=
    I.continuousOn_symm z hz (c.open_target.mem_nhds hT)
  have hEq (w : E4) (hw : w ∈ range I) (ht : I.symm w ∈ c.target) :
      F w = writtenInExtChartAt I (𝓘(ℝ, U)) p normalizationRealIncidenceToricProjection w := by
    let r := c.symm (I.symm w)
    have hr : r ∈ A.source := (c.map_target ht).1
    have hCoords := A.halfChart_inverse_coords a w hw ht
    change incidenceCoords A.vertex A.pivot r = V w at hCoords
    change F w = d (normalizationRealIncidenceToricProjection r)
    change toricRealVertexChart j (toricRealVertexMap A.vertex (V w).2.1) = d r.val.2.1
    rw [← hCoords]
    change toricRealVertexChart j (toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1)) = d r.val.2.1
    rw [show toricRealVertexMap A.vertex (toricRealVertexChart A.vertex r.val.2.1) = r.val.2.1 from
      (toricRealVertexChart A.vertex).left_inv hr.1.1]
    exact congrArg (fun e : OpenPartialHomeomorph B U => e r.val.2.1) hj
  have hCont : Continuous normalizationRealIncidenceToricProjection :=
    continuous_fst.comp (continuous_snd.comp continuous_subtype_val)
  rw [contMDiffAt_iff]
  refine ⟨hCont.continuousAt, ?_⟩
  have hGerm : F =ᶠ[𝓝[range I] z] writtenInExtChartAt I (𝓘(ℝ, U)) p normalizationRealIncidenceToricProjection := by
    filter_upwards [hNear, self_mem_nhdsWithin] with w ht hw
    exact hEq w hw ht
  exact hF.contDiffWithinAt.congr_of_eventuallyEq hGerm.symm (hEq z hz hT).symm

/-- Inclusion of the graph of the real branch map at parameter one. -/
def normalizationRealIncidenceOneInclusion (q : B) : M :=
  ⟨(⟨1, by simp⟩, (q, toricRealBranchProjectiveMap q)), realProjectiveCubicMap_one _⟩

theorem normalizationRealIncidenceOneInclusion_continuous :
    Continuous normalizationRealIncidenceOneInclusion :=
  (continuous_const.prodMk (continuous_id.prodMk toricRealBranchProjectiveMap_continuous)).subtype_mk _

set_option maxHeartbeats 9000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The graph identifying the one endpoint with the actual real toric
threefold is smooth, with its inherited manifolds. -/
theorem normalizationRealIncidenceOneInclusion_contMDiff :
    letI := normalizationRealIncidenceChartedSpace
    letI := toricFixedRealChartedSpace
    ContMDiff (𝓘(ℝ, U)) (𝓡∂ 4) ∞ normalizationRealIncidenceOneInclusion := by
  letI := normalizationRealIncidenceChartedSpace
  letI := toricFixedRealChartedSpace
  letI := normalizationRealIncidence_isManifold
  letI := toricFixedRealPoints_isManifold
  intro q
  let f := normalizationRealIncidenceOneInclusion
  let p := f q
  let A := chosenIncidenceData p
  let a := chosenIncidenceUpper p
  let c := A.halfChart a
  let d := chartAt U q
  obtain ⟨j, hj⟩ := chart_mem_atlas U q
  let z := d q
  have hd : q ∈ d.source := mem_chart_source U q
  have hg : toricRealVertexMap j z = q := by
    change (toricRealVertexChart j).symm (d q) = q
    rw [hj]
    exact d.left_inv hd
  have hp : p ∈ c.source := chosenIncidenceHalfChart_center p
  let Y (w : U) := toricRealVertexChart A.vertex (toricRealVertexMap j w)
  let V (w : U) : E A.pivot := (1, (Y w, realToricBranchRatios A.vertex A.pivot (Y w)))
  let F (w : U) := ambientOutput A a (V w)
  have hCoords (r : B) (hr : f r ∈ A.source) :
      incidenceCoords A.vertex A.pivot (f r) =
      (1, (toricRealVertexChart A.vertex r,
        realToricBranchRatios A.vertex A.pivot (toricRealVertexChart A.vertex r))) := by
    let y := toricRealVertexChart A.vertex r
    have hY : toricRealVertexMap A.vertex y = r := (toricRealVertexChart A.vertex).left_inv hr.1.1
    have hNZ : realToricBranchVector A.vertex y A.pivot ≠ 0 :=
      A.pivot_ne_zero (incidenceCoords A.vertex A.pivot (f r)) hr.2
    have hR : toricRealBranchProjectiveMap r = realProjectiveCoordinateMap A.pivot
        (realToricBranchRatios A.vertex A.pivot y) := by
      rw [← hY, toricRealBranchProjectiveMap_vertexMap]
      exact realProjectivePoint_normalize _ _ A.pivot hNZ
    have hRad : realProjectiveCoordinateChart A.pivot (toricRealBranchProjectiveMap r) =
        realToricBranchRatios A.vertex A.pivot y := by
      rw [hR]
      exact (realProjectiveCoordinateChart A.pivot).right_inv (by simp)
    exact Prod.ext rfl (Prod.ext rfl hRad)
  have hZ : V z = incidenceCoords A.vertex A.pivot p := by
    rw [hCoords q hp.1]
    change (1, (toricRealVertexChart A.vertex (toricRealVertexMap j z),
      realToricBranchRatios A.vertex A.pivot (toricRealVertexChart A.vertex (toricRealVertexMap j z)))) = _
    rw [hg]
  have hY : ContDiffAt ℝ ∞ Y z :=
    toricRealVertexChart_transition_contDiffAt j A.vertex z (hg.symm ▸ hp.1.1.1)
  have hNZ : realToricBranchVector A.vertex (Y z) A.pivot ≠ 0 := by
    have h := A.pivot_ne_zero (incidenceCoords A.vertex A.pivot p) hp.1.2
    rw [← hZ] at h
    exact h
  have hRad : ContDiffAt ℝ ∞ (fun w => realToricBranchRatios A.vertex A.pivot (Y w)) z :=
    (realToricBranchRatios_contDiffAt A.vertex A.pivot (Y z) hNZ).comp z hY
  have hV : ContDiffAt ℝ ∞ V z :=
    contDiff_const.contDiffAt.prodMk (hY.prodMk hRad)
  have hVS : V z ∈ A.ambient.source := hZ.symm ▸ hp.1.2
  have hF : ContDiffAt ℝ ∞ F z := by
    have hAmbient := (A.smooth.contDiffAt (A.ambient.open_source.mem_nhds hVS)).comp z hV
    have hPair : ContDiffAt ℝ ∞ (fun w => ((V w).1, (A.ambient (V w)).2)) z :=
      (contDiff_fst.contDiffAt.comp z hV).prodMk (contDiff_snd.contDiffAt.comp z hAmbient)
    have h := (incidenceHalfSpaceAmbient_contDiff a).contDiffAt.comp z hPair
    exact h
  have hNear : ∀ᶠ w in 𝓝 z, f (toricRealVertexMap j w) ∈ A.source := by
    have hG : Continuous (toricRealVertexMap j) :=
      ((toricComplexVertexMap_openEmbedding j).continuous.comp realToricCoordinateInclusion.continuous).subtype_mk _
    have hC := normalizationRealIncidenceOneInclusion_continuous.comp hG
    exact hC.continuousAt.eventually (A.source_isOpen.eventually_mem (show f (toricRealVertexMap j z) ∈ A.source from hg.symm ▸ hp.1))
  have hEq : F =ᶠ[𝓝 z] writtenInExtChartAt (𝓘(ℝ, U)) (𝓡∂ 4) q f := by
    filter_upwards [hNear] with w hw
    change F w = (𝓡∂ 4) (c (f (d.symm w)))
    have hD : d.symm w = toricRealVertexMap j w := congrArg (fun e : OpenPartialHomeomorph B U => e.symm w) hj.symm
    rw [hD, A.halfChart_model_apply, hCoords _ hw]
  rw [contMDiffAt_iff]
  exact ⟨normalizationRealIncidenceOneInclusion_continuous.continuousAt,
    (hF.congr_of_eventuallyEq hEq.symm).contDiffWithinAt⟩

private abbrev RF := ↥normalizationRealPoints

/-- Inclusion of the actual real normalization at parameter zero. -/
def normalizationRealIncidenceZeroInclusion (q : RF) : M :=
  ⟨(⟨0, by simp⟩, (normalizationRealBase q, normalizationRealRadical q)),
    (normalizationRealIncidence_zero_iff (normalizationRealBase q) (normalizationRealRadical q)).mp q.val.property⟩

theorem normalizationRealIncidenceZeroInclusion_continuous :
    Continuous normalizationRealIncidenceZeroInclusion :=
  (continuous_const.prodMk (normalizationRealBase_continuous.prodMk normalizationRealRadical_continuous)).subtype_mk _

set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The zero endpoint inclusion is smooth for the original real fixed
submanifold structure, including at the ramification locus. -/
theorem normalizationRealIncidenceZeroInclusion_contMDiff :
    letI := normalizationRealIncidenceChartedSpace
    letI := normalizationRealFixedChartedSpace
    ContMDiff (𝓘(ℝ, U)) (𝓡∂ 4) ∞ normalizationRealIncidenceZeroInclusion := by
  letI := normalizationRealIncidenceChartedSpace
  letI := normalizationRealFixedChartedSpace
  letI := normalizationRealIncidence_isManifold
  letI := normalizationRealFixedPoints_isManifold
  intro q
  let f := normalizationRealIncidenceZeroInclusion
  let p := f q
  let A := chosenIncidenceData p
  let a := chosenIncidenceUpper p
  let c := A.halfChart a
  let C := normalizationRealReflectionChart q
  let d := C.fixedChart
  have hD : chartAt U q = d := rfl
  let z := d q
  have hq : q ∈ d.source := C.fixedChart_center_mem
  have hz : z ∈ d.target := d.map_source hq
  have hp : p ∈ c.source := chosenIncidenceHalfChart_center p
  let v (w : U) := C.coordinates.symm (w, (0 : U))
  let V (w : U) : E A.pivot := (0, C.base.realAffineDecode A.vertex A.pivot (v w))
  let F (w : U) := ambientOutput A a (V w)
  have hvT : (z, (0 : U)) ∈ C.ambientChart.target := hz
  have hvT' : (z, (0 : U)) ∈ C.coordinates.target := hvT.1
  have hvz : v z = C.base.chart q.val := by
    have hInv := C.fixedChart_symm_coe z hz
    rw [d.left_inv hq] at hInv
    have hA : C.base.chart q.val = C.base.chart (C.base.chart.symm (v z)) := congrArg C.base.chart hInv
    have hTarget : v z ∈ C.base.chart.target := hvT.2
    exact ((C.base.chart.right_inv hTarget).symm).trans hA.symm
  have hSm : ContDiffAt ℝ ∞ v z :=
    (C.inverseSmooth.contDiffAt (C.coordinates.open_target.mem_nhds hvT')).comp z
      (contDiff_id.prodMk contDiff_const).contDiffAt
  have hDec := C.base.realAffineDecode_contDiffAt A.vertex A.pivot q C.base_mem hp.1.1.1 hp.1.1.2
  rw [← hvz] at hDec
  have hPair := hDec.comp z hSm
  have hV : ContDiffAt ℝ ∞ V z := contDiff_const.contDiffAt.prodMk hPair
  have hZ : V z = incidenceCoords A.vertex A.pivot p := by
    change (0, C.base.realAffineDecode A.vertex A.pivot (v z)) = _
    rw [hvz, C.base.realAffineDecode_eq A.vertex A.pivot q C.base_mem hp.1.1.1 hp.1.1.2]
    rfl
  have hVS : V z ∈ A.ambient.source := hZ.symm ▸ hp.1.2
  have hF : ContDiffAt ℝ ∞ F z := by
    have hAmbient := (A.smooth.contDiffAt (A.ambient.open_source.mem_nhds hVS)).comp z hV
    have hPair' : ContDiffAt ℝ ∞ (fun w => ((V w).1, (A.ambient (V w)).2)) z :=
      (contDiff_fst.contDiffAt.comp z hV).prodMk (contDiff_snd.contDiffAt.comp z hAmbient)
    have h := (incidenceHalfSpaceAmbient_contDiff a).contDiffAt.comp z hPair'
    exact h
  have hNear : ∀ᶠ w in 𝓝 z, f (d.symm w) ∈ A.source := by
    have hC := normalizationRealIncidenceZeroInclusion_continuous.continuousAt.comp (d.symm.continuousAt hz)
    exact hC.eventually (A.source_isOpen.eventually_mem
      (show f (d.symm z) ∈ A.source from by rw [d.left_inv hq]; exact hp.1))
  have hEq : F =ᶠ[𝓝 z] writtenInExtChartAt (𝓘(ℝ, U)) (𝓡∂ 4) q f := by
    filter_upwards [hNear, d.open_target.eventually_mem hz] with w hw hWT
    let r := d.symm w
    have hr : r.val ∈ C.ambientChart.source := d.map_target hWT
    have hInv := C.fixedChart_symm_coe w hWT
    have hT : (w, (0 : U)) ∈ C.ambientChart.target := hWT
    have hB : v w ∈ C.base.chart.target := hT.2
    have hW : C.base.chart r.val = v w := (congrArg C.base.chart hInv).trans (C.base.chart.right_inv hB)
    have hCoords := C.base.realAffineDecode_eq A.vertex A.pivot r hr.1 hw.1.1 hw.1.2
    rw [hW] at hCoords
    change F w = (𝓡∂ 4) (c (f ((chartAt U q).symm w)))
    rw [hD, A.halfChart_model_apply]
    change ambientOutput A a (0, C.base.realAffineDecode A.vertex A.pivot (v w)) = _
    rw [hCoords]
    rfl
  rw [contMDiffAt_iff]
  exact ⟨normalizationRealIncidenceZeroInclusion_continuous.continuousAt,
    (hF.congr_of_eventuallyEq hEq.symm).contDiffWithinAt⟩

set_option maxHeartbeats 7000000 in
/-- Around each actual incidence point, its ambient time, toric affine
coordinates, and radical affine coordinates are jointly smooth. -/
theorem normalizationRealIncidence_exists_smooth_affineCoordinates (p : M) :
    letI := normalizationRealIncidenceChartedSpace
    ∃ (i : MaximalChart) (d : Fin 4),
      p.val.2.1 ∈ (toricRealVertexChart i).source ∧
      p.val.2.2 ∈ (realProjectiveCoordinateChart d).source ∧
      ContMDiffAt (𝓡∂ 4) (𝓘(ℝ, E d)) ∞ (incidenceCoords i d) p := by
  letI := normalizationRealIncidenceChartedSpace
  letI := normalizationRealIncidence_isManifold
  let I := 𝓡∂ 4
  let A := chosenIncidenceData p
  let a := chosenIncidenceUpper p
  let c := A.halfChart a
  let z := I (c p)
  have hz : z ∈ range I := ⟨c p, rfl⟩
  have hp : p ∈ c.source := chosenIncidenceHalfChart_center p
  have hT : I.symm z ∈ c.target := by
    rw [I.left_inv]
    exact c.map_source hp
  have hBack : c.symm (I.symm z) = p := by rw [I.left_inv, c.left_inv hp]
  let V (w : E4) := A.ambient.symm (ambientInputEmbedding A.pivot a w)
  have hTarget : ambientInputEmbedding A.pivot a z ∈ A.ambient.target := by
    let l := (incidenceIntervalHalfSpaceChart a).symm (I.symm z)
    have hl : l ∈ A.target := hT.2
    have hEq := incidenceIntervalHalfSpaceChart_inverse_ambient a (I.symm z) hT.1
    rw [show (I.symm z).val = z from I.right_inv hz] at hEq
    have he : localTargetEmbedding A.pivot l = ambientInputEmbedding A.pivot a z :=
      congrArg (fun k : ℝ × U => ((k.1, (0 : R A.pivot)), k.2)) hEq
    rw [← he]
    exact hl
  have hV : ContDiffAt ℝ ∞ V z :=
    (A.smooth_inverse.contDiffAt (A.ambient.open_target.mem_nhds hTarget)).comp z
      (ambientInputEmbedding_contDiff A.pivot a).contDiffAt
  let K := incidenceCoords A.vertex A.pivot
  refine ⟨A.vertex, A.pivot, hp.1.1.1, hp.1.1.2, ?_⟩
  have hCont : ContinuousAt K p := (incidenceCoords_continuousOn A.vertex A.pivot).continuousAt
    ((incidenceSheet_isOpen A.vertex A.pivot).mem_nhds hp.1.1)
  have hNear : I.symm ⁻¹' c.target ∈ 𝓝[range I] z :=
    I.continuousOn_symm z hz (c.open_target.mem_nhds hT)
  have hEq (w : E4) (hw : w ∈ range I) (ht : I.symm w ∈ c.target) :
      writtenInExtChartAt I (𝓘(ℝ, E A.pivot)) p K w = V w :=
    A.halfChart_inverse_coords a w hw ht
  have hGerm : writtenInExtChartAt I (𝓘(ℝ, E A.pivot)) p K =ᶠ[𝓝[range I] z] V := by
    filter_upwards [hNear, self_mem_nhdsWithin] with w ht hw
    exact hEq w hw ht
  rw [contMDiffAt_iff]
  exact ⟨hCont, hV.contDiffWithinAt.congr_of_eventuallyEq hGerm (hEq z hz hT)⟩


set_option maxHeartbeats 10000000 in
/-- At parameter one, there exists an actual regular-fiber chart whose
free coordinates are precisely the original toric affine coordinates. -/
theorem realIncidenceChartData_exists_one_baseChart (p : M) (ht : p.val.1.val = 1) :
    ∃ A : RealIncidenceChartData p, ∀ v ∈ A.ambient.source, (A.ambient v).2 = v.2.1 := by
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
  obtain ⟨e, he, hS, hInv, hLevel, hBase, hPivot⟩ := realIncidenceLevelMap_exists_one_baseChart i d z u hd
  have hCenter : incidenceCoords i d p ∈ e.source := by
    change (p.val.1.val, z, u) ∈ e.source
    rw [ht]
    exact he
  exact ⟨⟨i, d, e, ⟨hI, hD⟩, hCenter, hS, hInv, hLevel, hPivot⟩, hBase⟩

private theorem RealIncidenceChartData.halfChart_transition_mem_groupoid {p q : M}
    (A : RealIncidenceChartData p) (B : RealIncidenceChartData q) (a b : Bool) :
    (A.halfChart a).symm.trans (B.halfChart b) ∈ contDiffGroupoid ∞ (𝓡∂ 4) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid]
  exact ⟨A.halfChart_transition_contDiffOn B a b, B.halfChart_transition_contDiffOn A b a⟩

/-- Every explicit incidence half-space chart is in the maximal atlas,
including the charts adapted to the toric projection at parameter one. -/
theorem RealIncidenceChartData.halfChart_mem_maximalAtlas {p : M}
    (A : RealIncidenceChartData p) (a : Bool) :
    letI := normalizationRealIncidenceChartedSpace
    A.halfChart a ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ M := by
  letI := normalizationRealIncidenceChartedSpace
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]
  rintro c ⟨q, rfl⟩
  exact ⟨A.halfChart_transition_mem_groupoid (chosenIncidenceData q) a (chosenIncidenceUpper q),
    (chosenIncidenceData q).halfChart_transition_mem_groupoid A (chosenIncidenceUpper q) a⟩

/-- In a chart adapted to the toric projection, its actual half-space
coordinates are the ordinary parameter coordinate and toric vertex coordinates. -/
theorem RealIncidenceChartData.halfChart_base_model_apply {p q : M}
    (A : RealIncidenceChartData p) (a : Bool)
    (hBase : ∀ v ∈ A.ambient.source, (A.ambient v).2 = v.2.1)
    (hq : q ∈ (A.halfChart a).source) :
    (𝓡∂ 4) (A.halfChart a q) = incidenceHalfSpaceAmbient a
      (q.val.1.val, toricRealVertexChart A.vertex q.val.2.1) := by
  rw [A.halfChart_model_apply]
  change incidenceHalfSpaceAmbient a (q.val.1.val, (A.ambient (incidenceCoords A.vertex A.pivot q)).2) = _
  rw [hBase _ hq.1.2]
  rfl

theorem RealIncidenceChartData.halfChart_base_source {p q : M}
    (A : RealIncidenceChartData p) (a : Bool) (hq : q ∈ (A.halfChart a).source) :
    q.val.2.1 ∈ (toricRealVertexChart A.vertex).source ∧
      incidenceParameterFlip a q.val.1.val < 1 := ⟨hq.1.1.1, hq.2⟩

theorem RealIncidenceChartData.one_center_mem_halfChart {p : M} (A : RealIncidenceChartData p)
    (ht : p.val.1.val = 1) : p ∈ (A.halfChart true).source := by
  refine ⟨A.center_mem_chart_source, ?_⟩
  change 1 - p.val.1.val < 1
  rw [ht]
  norm_num

end

end Uniruledness.AbelianCover
