import Uniruledness.AbelianCover.RealNormalizationAffineEncoding

/-!
# Smooth real affine coordinates of the real normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped LinearAlgebra.Projectivization ContDiff Topology Manifold

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev U := Fin 3 → ℝ
private abbrev J (d : Fin 4) := {j : Fin 4 // j ≠ d}
private abbrev Z := ↥normalizationComplexPoints
private abbrev F := ↥normalizationRealPoints
private abbrev B := ↥toricRealPoints
private abbrev P := ↥(realProjectivePoints (Fin 4))

/-- The real toric projection of an actual fixed point. -/
def normalizationRealBase (q : F) : B :=
  ⟨normalizationComplexProjection q.val, by
    change toricComplexConjugation (normalizationComplexProjection q.val) = normalizationComplexProjection q.val
    have h : normalizationComplexConjugation q.val = q.val := q.property
    rw [← normalizationComplexConjugation_projection, h]⟩

/-- The actual real projective radical coordinate of a fixed point. -/
def normalizationRealRadical (q : F) : P :=
  ⟨q.val.val.2, by
    change complexProjectiveConjugation q.val.val.2 = q.val.val.2
    have h : normalizationComplexConjugation q.val = q.val := q.property
    rw [← normalizationComplexConjugation_radicals, h]⟩

theorem normalizationRealBase_continuous : Continuous normalizationRealBase :=
  (normalizationComplexProjection_continuous.comp continuous_subtype_val).subtype_mk _

theorem normalizationRealRadical_continuous : Continuous normalizationRealRadical :=
  ((continuous_snd.comp continuous_subtype_val).comp continuous_subtype_val).subtype_mk _

private def branchCoordinates (π : Equiv.Perm (Fin 4)) (z : V) : J (π 3) → ℂ :=
  fun j => branchComplexRadicalVector π z j.val

private theorem branchCoordinates_value (π : Equiv.Perm (Fin 4)) (j : J (π 3)) :
    ∃ k : Fin 3, ∀ z : V, branchCoordinates π z j = z k := by
  have h : π.symm j.val ≠ Fin.last 3 := by
    intro hEq
    apply j.property
    rw [← π.apply_symm_apply j.val, hEq]
    rfl
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr h
  have hJ : π k.castSucc = j.val := by rw [hk, π.apply_symm_apply]
  exact ⟨k, fun z => by
    change branchComplexRadicalVector π z j.val = z k
    rw [← hJ, branchComplexRadicalVector_numerator]⟩

private theorem branchCoordinates_projective (π : Equiv.Perm (Fin 4)) (z : V) :
    branchComplexProjectiveChart π z = complexProjectiveCoordinateMap (π 3) (branchCoordinates π z) := by
  rw [branchComplexProjectiveChart_eq_mk_radicalVector]
  unfold complexProjectiveCoordinateMap
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rw [one_smul]
  funext j
  by_cases hj : j = π 3
  · subst j
    simp [complexProjectiveChartVector]
  · simp only [complexProjectiveChartVector, dif_neg hj, branchCoordinates]

private def branchChartLinear (π : Equiv.Perm (Fin 4)) : V →L[ℂ] (J (π 3) → ℂ) :=
  (show V →ₗ[ℂ] (J (π 3) → ℂ) from
    { toFun := branchCoordinates π
      map_add' := fun x y => by
        funext j
        obtain ⟨k, hk⟩ := branchCoordinates_value π j
        simp only [hk, Pi.add_apply]
      map_smul' := fun a x => by
        funext j
        obtain ⟨k, hk⟩ := branchCoordinates_value π j
        simp only [hk, Pi.smul_apply, RingHom.id_apply] }).toContinuousLinearMap

private theorem branchChartLinear_apply (π : Equiv.Perm (Fin 4)) (z : V) :
    branchChartLinear π z = branchCoordinates π z := rfl

/-- The affine coordinate in a pivot chart is the real part of the
ordinary complex projective transition for any complex branch representative
of the same real point. -/
theorem realProjectiveCoordinateChart_branchFormula (π : Equiv.Perm (Fin 4)) (d : Fin 4)
    (z : V) (p : P) (h : branchComplexProjectiveChart π z = p.val)
    (hp : p ∈ (realProjectiveCoordinateChart d).source) :
    complexProjectiveChartVector (π 3) (branchCoordinates π z) d ≠ 0 ∧
      realProjectiveCoordinateChart d p =
        fun j => (complexProjectiveCoordinateTransition (π 3) d (branchCoordinates π z) j).re := by
  let E := (complexProjectiveCoordinateMap_isOpenEmbedding d).toOpenPartialHomeomorph (complexProjectiveCoordinateMap d)
  have hp' : p.val ∈ E.target := hp
  have hpR : p.val ∈ range (complexProjectiveCoordinateMap d) := by
    rwa [← (complexProjectiveCoordinateMap_isOpenEmbedding d).toOpenPartialHomeomorph_target]
  have hRep : complexProjectiveCoordinateMap (π 3) (branchCoordinates π z) = p.val :=
    (branchCoordinates_projective π z).symm.trans h
  have hNZ : complexProjectiveChartVector (π 3) (branchCoordinates π z) d ≠ 0 :=
    (complexProjectiveCoordinateMap_mem_range_iff (π 3) d _).mp (hRep.symm ▸ hpR)
  refine ⟨hNZ, ?_⟩
  have hMap := complexProjectiveCoordinateMap_change (π 3) d (branchCoordinates π z) hNZ
  have hZ : E.symm p.val = complexProjectiveCoordinateTransition (π 3) d (branchCoordinates π z) := by
    rw [← hRep, ← hMap]
    exact (complexProjectiveCoordinateMap_isOpenEmbedding d).toOpenPartialHomeomorph_left_inv _
  funext j
  change (E.symm p.val j).re = _
  rw [hZ]

/-- An ordinary real smooth extension of the affine toric and radical
coordinates in one of the analytic charts of the normalization. -/
def NormalizationComplexAnalyticChart.realAffineDecode (A : NormalizationComplexAnalyticChart)
    (i : MaximalChart) (d : Fin 4) (v : V) : U × (J d → ℝ) :=
  (realToricCoordinateProjection (toricComplexVertexChart i (toricComplexVertexMap A.baseIndex (A.decode v).1)),
    fun j => (complexProjectiveCoordinateTransition (A.radicalOrder 3) d
      (branchCoordinates A.radicalOrder (A.decode v).2) j).re)

set_option maxHeartbeats 6000000 in
/-- On a real fixed point the extension gives precisely the actual
real affine toric and radical coordinates. -/
theorem NormalizationComplexAnalyticChart.realAffineDecode_eq (A : NormalizationComplexAnalyticChart)
    (i : MaximalChart) (d : Fin 4) (q : F) (hq : q.val ∈ A.chart.source)
    (hb : normalizationRealBase q ∈ (toricRealVertexChart i).source)
    (hr : normalizationRealRadical q ∈ (realProjectiveCoordinateChart d).source) :
    A.realAffineDecode i d (A.chart q.val) =
      (toricRealVertexChart i (normalizationRealBase q), realProjectiveCoordinateChart d (normalizationRealRadical q)) := by
  let v := A.chart q.val
  have hInv : A.chart.symm v = q.val := A.chart.left_inv hq
  have hBase := A.base_coordinate v (A.chart.map_source hq)
  rw [hInv, A.baseChart_eq_vertexMap] at hBase
  have hRad := A.radical_coordinate v (A.chart.map_source hq)
  rw [hInv] at hRad
  have hR := (realProjectiveCoordinateChart_branchFormula A.radicalOrder d (A.decode v).2
    (normalizationRealRadical q) hRad.symm hr).2
  apply Prod.ext
  · change realToricCoordinateProjection (toricComplexVertexChart i (toricComplexVertexMap A.baseIndex (A.decode v).1)) =
      realToricCoordinateProjection (toricComplexVertexChart i (normalizationComplexProjection q.val))
    rw [← hBase]
  · exact hR.symm

set_option maxHeartbeats 9500000 in
/-- The affine decoder is real smooth across every chart overlap of
the fixed normalization, including ramification points. -/
theorem NormalizationComplexAnalyticChart.realAffineDecode_contDiffAt (A : NormalizationComplexAnalyticChart)
    (i : MaximalChart) (d : Fin 4) (q : F) (hq : q.val ∈ A.chart.source)
    (hb : normalizationRealBase q ∈ (toricRealVertexChart i).source)
    (hr : normalizationRealRadical q ∈ (realProjectiveCoordinateChart d).source) :
    ContDiffAt ℝ ∞ (A.realAffineDecode i d) (A.chart q.val) := by
  let v := A.chart q.val
  have hInv : A.chart.symm v = q.val := A.chart.left_inv hq
  have hBase := A.base_coordinate v (A.chart.map_source hq)
  rw [hInv, A.baseChart_eq_vertexMap] at hBase
  have hRad := A.radical_coordinate v (A.chart.map_source hq)
  rw [hInv] at hRad
  have hNZ := (realProjectiveCoordinateChart_branchFormula A.radicalOrder d (A.decode v).2
    (normalizationRealRadical q) hRad.symm hr).1
  let a := A.baseIndex
  let e := toricComplexVertexChart a
  have hS : (A.decode v).1 ∈ (e.symm.trans (toricComplexVertexChart i)).source := by
    refine ⟨?_, ?_⟩
    · change (A.decode v).1 ∈ ((toricComplexVertexMap_openEmbedding a).toOpenPartialHomeomorph
        (toricComplexVertexMap a)).source
      rw [(toricComplexVertexMap_openEmbedding a).toOpenPartialHomeomorph_source]
      exact mem_univ _
    · change toricComplexVertexMap a (A.decode v).1 ∈ (toricComplexVertexChart i).source
      rw [← hBase]
      exact hb
  have hDec := A.decode_analytic v (A.chart.map_source hq)
  have hT := toricComplexVertexChart_transition_analyticAt a i (A.decode v).1 hS
  have hDecReal := (hDec.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  have hTS := (hT.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  have hFirst : ContDiffAt ℝ ∞ (fun w => (A.decode w).1) v :=
    contDiff_fst.contDiffAt.comp v hDecReal
  have hLeft' := hTS.comp v hFirst
  have hLeft : ContDiffAt ℝ ∞ (fun w => realToricCoordinateProjection
      (toricComplexVertexChart i (toricComplexVertexMap a (A.decode w).1))) v :=
    realToricCoordinateProjection.contDiff.contDiffAt.comp v hLeft'
  have hR := complexProjectiveCoordinateTransition_analyticAt (A.radicalOrder 3) d
    (branchCoordinates A.radicalOrder (A.decode v).2) hNZ
  have hSecond : ContDiffAt ℝ ∞ (fun w => (A.decode w).2) v :=
    contDiff_snd.contDiffAt.comp v hDecReal
  have hPerm := ((branchChartLinear A.radicalOrder).restrictScalars ℝ).contDiff.contDiffAt.comp v hSecond
  have hRadS := (hR.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)
  have hRight' := hRadS.comp v hPerm
  have hRight : ContDiffAt ℝ ∞ (fun w => fun j : J d =>
      (complexProjectiveCoordinateTransition (A.radicalOrder 3) d
        (branchCoordinates A.radicalOrder (A.decode w).2) j).re) v := by
    apply contDiffAt_pi.mpr
    intro j
    let L : (J d → ℂ) →L[ℝ] ℂ := (ContinuousLinearMap.proj j : (J d → ℂ) →L[ℂ] ℂ).restrictScalars ℝ
    have hL := L.contDiff.contDiffAt.comp v hRight'
    have hComp := Complex.reCLM.contDiff.contDiffAt.comp v hL
    exact hComp
  exact hLeft.prodMk hRight

end

end Uniruledness.AbelianCover
