import Uniruledness.AbelianCover.NormalizationComplexConjugation
import Uniruledness.AbelianCover.NormalizationRealManifold
import Mathlib.Geometry.Manifold.ContMDiff.Defs

/-!
# The antiholomorphic real involution on the normalization
-/

namespace Uniruledness.AbelianCover

open Filter Set Topology Uniruledness.AppendixA
open scoped ContDiff Manifold Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev Z := normalizationComplexPoints
private abbrev I := ToricHomogeneousIndex
private abbrev a := toricComplexVertexMap
private abbrev c := complexCoordinateConjugation (I := Fin 3)
private abbrev τ := normalizationComplexConjugation

/-- Real continuous linear conjugation in the ordinary complex coordinates. -/
def complexCoordinateConjugationL (I : Type) [Fintype I] : (I → ℂ) ≃L[ℝ] (I → ℂ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ => Complex.conjCLE)

@[simp] theorem complexCoordinateConjugationL_apply {I : Type} [Fintype I] (x : I → ℂ) :
    complexCoordinateConjugationL I x = complexCoordinateConjugation x := rfl

/-- Real conjugation on a pair of complex affine coordinate vectors. -/
def conjugateAffineCoordinatePair : V × V →L[ℝ] V × V :=
  (complexCoordinateConjugationL (Fin 3)).toContinuousLinearMap.prodMap
    (complexCoordinateConjugationL (Fin 3)).toContinuousLinearMap

@[simp] theorem conjugateAffineCoordinatePair_apply (x : V × V) :
    conjugateAffineCoordinatePair x = (c x.1, c x.2) := rfl

private theorem baseChart_eq_vertexMap (A : NormalizationComplexAnalyticChart) :
    A.baseChart = a A.baseIndex := by
  funext r
  apply Subtype.ext
  apply (complexProjectiveSchemePointsEquiv I).injective
  exact Subtype.ext ((A.baseChart_schemePoint r).symm.trans (toricComplexVertexMap_schemePoint A.baseIndex r))

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17000000 in
set_option backward.isDefEq.respectTransparency false in
/-- In any two of the actual holomorphic charts, conjugation is locally the
composition of holomorphic decoding, affine conjugation, and holomorphic encoding. -/
theorem NormalizationComplexAnalyticChart.conjugation_local_factorization
    (A B : NormalizationComplexAnalyticChart) (z : V) (hz : z ∈ A.chart.target)
    (hB : τ (A.chart.symm z) ∈ B.chart.source) :
    ∃ H : V × V → V, AnalyticAt ℂ H (conjugateAffineCoordinatePair (A.decode z)) ∧
      (fun v => H (conjugateAffineCoordinatePair (A.decode v))) =ᶠ[𝓝 z]
        (fun v => B.chart (τ (A.chart.symm v))) := by
  let a := toricComplexVertexMap
  obtain ⟨T, hT⟩ := toricComplexPoints_has_analytic_vertex_transitions.choose_spec.2.2.2
    A.baseIndex B.baseIndex
  obtain ⟨R, hR⟩ := branchComplexProjectiveChart_has_analytic_transition A.radicalOrder B.radicalOrder
  let W (r : V × V) := (T r.1, R r.2)
  let C := conjugateAffineCoordinatePair
  have hOverlap (v : V) (hv : v ∈ A.chart.target) (hV : τ (A.chart.symm v) ∈ B.chart.source) :
      W (C (A.decode v)) = B.decode (B.chart (τ (A.chart.symm v))) ∧
      AnalyticAt ℂ W (C (A.decode v)) := by
    let w := B.chart (τ (A.chart.symm v))
    have hw : w ∈ B.chart.target := B.chart.map_source hV
    have hInv : B.chart.symm w = τ (A.chart.symm v) := B.chart.left_inv hV
    have hBaseEq : a A.baseIndex (c (A.decode v).1) = a B.baseIndex (B.decode w).1 := by
      have hAeq : a A.baseIndex (A.decode v).1 = normalizationComplexProjection (A.chart.symm v) :=
        ((congrFun (baseChart_eq_vertexMap A) (A.decode v).1).symm).trans (A.base_coordinate v hv).symm
      have hBeq : a B.baseIndex (B.decode w).1 = normalizationComplexProjection (B.chart.symm w) :=
        ((congrFun (baseChart_eq_vertexMap B) (B.decode w).1).symm).trans (B.base_coordinate w hw).symm
      calc
        _ = toricComplexConjugation (a A.baseIndex (A.decode v).1) :=
          (toricComplexConjugation_vertexMap A.baseIndex (A.decode v).1).symm
        _ = toricComplexConjugation (normalizationComplexProjection (A.chart.symm v)) := congrArg _ hAeq
        _ = normalizationComplexProjection (τ (A.chart.symm v)) := (normalizationComplexConjugation_projection _).symm
        _ = a B.baseIndex (B.decode w).1 := (congrArg normalizationComplexProjection hInv.symm).trans hBeq.symm
    obtain ⟨hE, hTA⟩ := hT _ ⟨(B.decode w).1, hBaseEq.symm⟩
    have hCoords : T (c (A.decode v).1) = (B.decode w).1 :=
      (toricComplexVertexMap_openEmbedding B.baseIndex).injective (hE.trans hBaseEq)
    have hRad : branchComplexProjectiveChart A.radicalOrder (c (A.decode v).2) =
        branchComplexProjectiveChart B.radicalOrder (B.decode w).2 := by
      change branchComplexProjectiveChart A.radicalOrder (complexCoordinateConjugation (A.decode v).2) = _
      rw [← complexProjectiveConjugation_branchChart, ← A.radical_coordinate v hv,
        ← B.radical_coordinate w hw, hInv, normalizationComplexConjugation_radicals]
    obtain ⟨hR', hRA⟩ := hR _ _ hRad
    let P : (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V V
    let Q : (V × V) →L[ℂ] V := ContinuousLinearMap.snd ℂ V V
    have hP : AnalyticAt ℂ (Prod.fst : V × V → V) (C (A.decode v)) := P.analyticAt _
    have hQ : AnalyticAt ℂ (Prod.snd : V × V → V) (C (A.decode v)) := Q.analyticAt _
    change AnalyticAt ℂ T (Prod.fst (C (A.decode v))) at hTA
    change AnalyticAt ℂ R (Prod.snd (C (A.decode v))) at hRA
    exact ⟨Prod.ext hCoords hR', (hTA.comp hP).prod (hRA.comp hQ)⟩
  obtain ⟨hEq, hW⟩ := hOverlap z hz hB
  have hEncode : AnalyticAt ℂ B.encode (W (C (A.decode z))) := by
    rw [hEq]
    exact B.encode_analytic _ (B.chart.map_source hB)
  refine ⟨B.encode ∘ W, hEncode.comp hW, ?_⟩
  filter_upwards [A.chart.open_target.eventually_mem hz,
    (normalizationComplexConjugation_continuous.continuousAt.comp (A.chart.symm.continuousAt hz)).eventually
      (B.chart.open_source.eventually_mem hB)] with v hv hV
  change τ (A.chart.symm v) ∈ B.chart.source at hV
  exact (congrArg B.encode (hOverlap v hv hV).1).trans (B.encode_decode _ (B.chart.map_source hV))

/-- In the real manifold charts the conjugation action is real analytic. -/
theorem NormalizationComplexAnalyticChart.conjugation_real_analyticAt
    (A B : NormalizationComplexAnalyticChart) (z : V) (hz : z ∈ A.chart.target)
    (hB : τ (A.chart.symm z) ∈ B.chart.source) :
    AnalyticAt ℝ (fun v => B.chart (τ (A.chart.symm v))) z := by
  obtain ⟨H, hH, hNear⟩ := A.conjugation_local_factorization B z hz hB
  have hD : AnalyticAt ℝ A.decode z := (A.decode_analytic z hz).restrictScalars
  have hC : AnalyticAt ℝ (fun v => conjugateAffineCoordinatePair (A.decode v)) z :=
    AnalyticAt.comp (f := A.decode) (g := conjugateAffineCoordinatePair) (x := z)
      (conjugateAffineCoordinatePair.analyticAt _) hD
  have hA : AnalyticAt ℝ (fun v => H (conjugateAffineCoordinatePair (A.decode v))) z :=
    AnalyticAt.comp (f := fun v => conjugateAffineCoordinatePair (A.decode v)) (g := H) (x := z)
      hH.restrictScalars hC
  exact hA.congr hNear

/-- Conjugation is smooth for the actual analytic real manifold structure. -/
theorem normalizationComplexConjugation_contMDiff :
    letI := normalizationComplexAnalyticChartedSpace
    ContMDiff (𝓘(ℝ, V)) (𝓘(ℝ, V)) ∞ normalizationComplexConjugation := by
  let := normalizationComplexAnalyticChartedSpace
  intro q
  rw [contMDiffAt_iff]
  refine ⟨normalizationComplexConjugation_continuous.continuousAt, ?_⟩
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  let B := (normalizationComplexPoint_has_analyticChart (τ q)).choose
  have hq : q ∈ A.chart.source := (normalizationComplexPoint_has_analyticChart q).choose_spec
  have hτ : τ q ∈ B.chart.source := (normalizationComplexPoint_has_analyticChart (τ q)).choose_spec
  have hz := A.chart.map_source hq
  have hInv := A.chart.left_inv hq
  have hB : τ (A.chart.symm (A.chart q)) ∈ B.chart.source := by rwa [hInv]
  exact (A.conjugation_real_analyticAt B (A.chart q) hz hB).contDiffAt.contDiffWithinAt

/-- The derivative of the involution in holomorphic charts is conjugate linear. -/
theorem NormalizationComplexAnalyticChart.conjugation_fderiv_smul
    (A B : NormalizationComplexAnalyticChart) (z : V) (hz : z ∈ A.chart.target)
    (hB : τ (A.chart.symm z) ∈ B.chart.source) (r : ℂ) (v : V) :
    fderiv ℝ (fun w => B.chart (τ (A.chart.symm w))) z (r • v) =
      starRingEnd ℂ r • fderiv ℝ (fun w => B.chart (τ (A.chart.symm w))) z v := by
  obtain ⟨H, hH, hNear⟩ := A.conjugation_local_factorization B z hz hB
  let C := conjugateAffineCoordinatePair
  let D := fderiv ℂ A.decode z
  let E := fderiv ℂ H (C (A.decode z))
  have hD : HasFDerivAt A.decode (D.restrictScalars ℝ) z :=
    (A.decode_analytic z hz).differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hE : HasFDerivAt H (E.restrictScalars ℝ) (C (A.decode z)) :=
    hH.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have hDerivative := hE.comp z (C.hasFDerivAt.comp z hD)
  rw [← hNear.fderiv_eq]
  change fderiv ℝ (H ∘ C ∘ A.decode) z (r • v) =
    starRingEnd ℂ r • fderiv ℝ (H ∘ C ∘ A.decode) z v
  rw [hDerivative.fderiv]
  change E (C (D (r • v))) = starRingEnd ℂ r • E (C (D v))
  rw [map_smul, conjugateAffineCoordinatePair_apply, conjugateAffineCoordinatePair_apply]
  have hC (x : V) : c (r • x) = starRingEnd ℂ r • c x := by
    funext k
    exact map_mul (starRingEnd ℂ) r (x k)
  simp only [Prod.smul_fst, Prod.smul_snd, hC]
  change E (starRingEnd ℂ r • (c (D v).1, c (D v).2)) = _
  exact E.map_smul (starRingEnd ℂ r) _

end

end Uniruledness.AbelianCover
