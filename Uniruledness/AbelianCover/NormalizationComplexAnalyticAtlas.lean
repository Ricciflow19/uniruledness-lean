import Mathlib.Geometry.Manifold.IsManifold.Basic
import Uniruledness.AbelianCover.ExplicitBranchComplexAnalyticCharts
import Uniruledness.AbelianCover.NormalizationComplexCubicTopology
import Uniruledness.AbelianCover.ToricComplexChartTransitions

/-!
# A holomorphic atlas on the ordinary complex points of the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Filter Set Topology Uniruledness.AppendixA
open scoped Manifold ContDiff Topology

noncomputable section

private abbrev V := Fin 3 → ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev p := toricProjectiveEmbedding ℂ

/-- A chart records the two affine coordinates of the actual product embedding. -/
structure NormalizationComplexAnalyticChart where
  chart : OpenPartialHomeomorph normalizationComplexPoints V
  baseIndex : MaximalChart
  baseChart : V → toricComplexPoints
  baseChart_schemePoint : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ baseIndex) ≫ p =
    complexProjectiveSchemePoint I (baseChart z).val
  radicalOrder : Equiv.Perm (Fin 4)
  decode : V → V × V
  encode : V × V → V
  decode_analytic : ∀ v ∈ chart.target, AnalyticAt ℂ decode v
  encode_analytic : ∀ v ∈ chart.target, AnalyticAt ℂ encode (decode v)
  encode_decode : ∀ v ∈ chart.target, encode (decode v) = v
  base_coordinate : ∀ v ∈ chart.target, normalizationComplexProjection (chart.symm v) = baseChart (decode v).1
  radical_coordinate : ∀ v ∈ chart.target, (chart.symm v).val.2 = branchComplexProjectiveChart radicalOrder (decode v).2

set_option maxRecDepth 3072 in
set_option maxHeartbeats 13000000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every point of the normalization has an analytic chart with the
base projection in mixed cubic form and the decoded radical ratios
satisfying the explicit polynomial equations. -/
theorem normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart),
      q ∈ A.chart.source ∧
      let p := (A.decode (A.chart q)).1
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)) = 0) ∧
      MvPolynomial.aeval p (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc))) ∧
      (∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      MixedCubicEncodeEquivariant B A.encode ∧
      (∀ j, (A.decode (A.chart q)).2 j = 0 ↔ j ∈ B) ∧
      ∀ v ∈ A.chart.target,
        cubicChartSolution
          (fun z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)))
          (fun j z => MvPolynomial.aeval z (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)))
          (A.decode v) := by
  obtain ⟨i, C, a, E, t, _, hE, rfl, hBase, hRad, hA⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  obtain ⟨B, e, g, encode, ht, hEncode, hDecode, hLocal, hVanishing, hPivot, hBranch, hProj, hScale⟩ :=
    C.complexPolynomialSolutions_has_analyticOpenChart_with_baseProjection_and_diagonalEncoding t
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let W := hE.toOpenPartialHomeomorph E
  let chart := W.symm.trans g
  have hT (v : V) (hv : v ∈ chart.target) : v ∈ g.target := by
    change v ∈ (W.symm.trans g).target at hv
    rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.1
  have hS (v : V) (hv : v ∈ chart.target) : g.symm v ∈ g.source := g.map_target (hT v hv)
  let A : NormalizationComplexAnalyticChart :=
    { chart := chart
      baseIndex := i
      baseChart := a
      baseChart_schemePoint := hA
      radicalOrder := C.perm
      decode := fun v => (g.symm v).val
      encode := encode
      decode_analytic := fun v hv => hDecode v (hT v hv)
      encode_analytic := fun v hv => (hEncode (g.symm v) (hS v hv)).2
      encode_decode := fun v hv => ((hEncode (g.symm v) (hS v hv)).1).symm.trans (g.right_inv (hT v hv))
      base_coordinate := fun v _ => hBase (g.symm v)
      radical_coordinate := fun v _ => hRad (g.symm v) }
  have hChart : E t ∈ chart.source := by
    change E t ∈ (W.symm.trans g).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · change E t ∈ W.target
      rw [hE.toOpenPartialHomeomorph_target]
      exact mem_range_self t
    · change W.symm (E t) ∈ g.source
      rwa [hE.toOpenPartialHomeomorph_left_inv E]
  have hCenter : A.chart (E t) = g t := by
    change g (W.symm (E t)) = g t
    rw [hE.toOpenPartialHomeomorph_left_inv E]
  have hPoint : (A.decode (A.chart (E t))).1 = t.val.1 := by
    rw [hCenter]
    change (g.symm (g t)).val.1 = t.val.1
    rw [g.left_inv ht]
  refine ⟨B, e, A, hChart, ?_, ?_, ?_, hBranch, ?_, hScale, ?_, ?_⟩
  · rw [hPoint]
    exact hLocal
  · rw [hPoint]
    exact hVanishing
  · rw [hPoint]
    exact hPivot
  · change ∀ᶠ v in 𝓝 (g (W.symm (E t))), e (g.symm v).val.1 = mixedCubicBaseCoordinates B v
    rwa [hE.toOpenPartialHomeomorph_left_inv E]
  · intro j
    rw [hCenter]
    change (g.symm (g t)).val.2 j = 0 ↔ j ∈ B
    rw [g.left_inv ht, hVanishing]
    have hEquation : t.val.2 j ^ 3 =
        MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm j.castSucc)) /
          MvPolynomial.aeval t.val.1 (hBranchPolynomialSection ℂ i (C.perm 3)) := t.property.2.2 j
    have hP : MvPolynomial.aeval t.val.1
        (hBranchPolynomialSection ℂ i (C.perm 3)) ≠ 0 := t.property.2.1
    constructor
    · intro h
      rw [h, zero_pow (by decide : (3 : ℕ) ≠ 0)] at hEquation
      exact (div_eq_zero_iff.mp hEquation.symm).resolve_right hP
    · intro h
      rw [h, zero_div] at hEquation
      by_contra hRoot
      exact (pow_ne_zero 3 hRoot) hEquation

  · intro v _
    exact (g.symm v).property.2

/-- The decoded chart gives mixed cubic coordinates and a diagonal
encoding for the branch inertia. -/
theorem normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart),
      q ∈ A.chart.source ∧
      let p := (A.decode (A.chart q)).1
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)) = 0) ∧
      MvPolynomial.aeval p (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc))) ∧
      (∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v) ∧
      MixedCubicEncodeEquivariant B A.encode ∧
      (∀ j, (A.decode (A.chart q)).2 j = 0 ↔ j ∈ B) := by
  obtain ⟨B, e, A, hq, he, hVanishing, hPivot, hBranch, hProj, hScale, hRoots, _⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding_and_equations q
  exact ⟨B, e, A, hq, he, hVanishing, hPivot, hBranch, hProj, hScale, hRoots⟩

/-- Every point has a holomorphic chart realizing the mixed cubic projection. -/
theorem normalizationComplexPoint_has_analyticChart_with_baseProjection (q : normalizationComplexPoints) :
    ∃ (B : Finset (Fin 3)) (e : OpenPartialHomeomorph V V) (A : NormalizationComplexAnalyticChart),
      q ∈ A.chart.source ∧
      let p := (A.decode (A.chart q)).1
      (p ∈ e.source ∧ AnalyticAt ℂ e p ∧ AnalyticAt ℂ e.symm (e p)) ∧
      (∀ j, j ∈ B ↔ MvPolynomial.aeval p
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc)) = 0) ∧
      MvPolynomial.aeval p (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder 3)) ≠ 0 ∧
      (∀ j ∈ B, ∀ x, e x j = MvPolynomial.aeval x
        (hBranchPolynomialSection ℂ A.baseIndex (A.radicalOrder j.castSucc))) ∧
      ∀ᶠ v in 𝓝 (A.chart q), e (A.decode v).1 = mixedCubicBaseCoordinates B v := by
  obtain ⟨B, e, A, hChart, hE, hVanishing, hPivot, hBranch, hProj, _, _⟩ :=
    normalizationComplexPoint_has_analyticChart_with_baseProjection_and_diagonalEncoding q
  exact ⟨B, e, A, hChart, hE, hVanishing, hPivot, hBranch, hProj⟩

/-- The holomorphic polynomial solution charts cover the actual normalization. -/
theorem normalizationComplexPoint_has_analyticChart (q : normalizationComplexPoints) :
    ∃ A : NormalizationComplexAnalyticChart, q ∈ A.chart.source := by
  obtain ⟨_, _, A, hA, _, _, _, _, _⟩ := normalizationComplexPoint_has_analyticChart_with_baseProjection q
  exact ⟨A, hA⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 17500000 in
set_option backward.isDefEq.respectTransparency false in
/-- A continuous map which preserves the base point and acts diagonally
on the projective radicals is holomorphic in the analytic charts. -/
theorem NormalizationComplexAnalyticChart.transition_analyticAt_of_diagonal
    (A B : NormalizationComplexAnalyticChart) (φ : normalizationComplexPoints → normalizationComplexPoints)
    (hφ : Continuous φ) (u : Fin 4 → ℂˣ)
    (hφBase : ∀ q, normalizationComplexProjection (φ q) = normalizationComplexProjection q)
    (hφRad : ∀ q, (φ q).val.2 = complexProjectiveDiagonal u q.val.2)
    (z : V) (hz : z ∈ A.chart.target) (hB : φ (A.chart.symm z) ∈ B.chart.source) :
    AnalyticAt ℂ (fun v => B.chart (φ (A.chart.symm v))) z := by
  obtain ⟨a, ha, hA, _, hTransition⟩ := toricComplexPoints_has_analytic_vertex_transitions
  have hBase (D : NormalizationComplexAnalyticChart) : D.baseChart = a D.baseIndex := by
    funext r
    apply Subtype.ext
    apply (complexProjectiveSchemePointsEquiv I).injective
    exact Subtype.ext ((D.baseChart_schemePoint r).symm.trans (hA D.baseIndex r))
  obtain ⟨T, hT⟩ := hTransition A.baseIndex B.baseIndex
  obtain ⟨R, hR⟩ := branchComplexProjectiveChart_has_analytic_transition A.radicalOrder B.radicalOrder
  let S (x : V) (k : Fin 3) :=
    ((u (A.radicalOrder k.castSucc) : ℂ) / (u (A.radicalOrder 3) : ℂ)) * x k
  let W (r : V × V) := (T r.1, R (S r.2))
  have hOverlap (v : V) (hv : v ∈ A.chart.target) (hV : φ (A.chart.symm v) ∈ B.chart.source) :
      W (A.decode v) = B.decode (B.chart (φ (A.chart.symm v))) ∧ AnalyticAt ℂ W (A.decode v) := by
    let w := B.chart (φ (A.chart.symm v))
    have hw : w ∈ B.chart.target := B.chart.map_source hV
    have hInv : B.chart.symm w = φ (A.chart.symm v) := B.chart.left_inv hV
    have hBaseEq : a A.baseIndex (A.decode v).1 = a B.baseIndex (B.decode w).1 := by
      rw [← hBase A, ← hBase B, ← A.base_coordinate v hv, ← B.base_coordinate w hw, hInv, hφBase]
    obtain ⟨hE, hTA⟩ := hT _ ⟨(B.decode w).1, hBaseEq.symm⟩
    have hCoords := (ha B.baseIndex).injective (hE.trans hBaseEq)
    have hRad : branchComplexProjectiveChart A.radicalOrder (S (A.decode v).2) =
        branchComplexProjectiveChart B.radicalOrder (B.decode w).2 := by
      unfold S
      rw [← branchComplexProjectiveChart_diagonal, ← A.radical_coordinate v hv,
        ← B.radical_coordinate w hw, hInv, hφRad]
    obtain ⟨hR', hRA⟩ := hR _ _ hRad
    let P : (V × V) →L[ℂ] V := ContinuousLinearMap.fst ℂ V V
    let Q : (V × V) →L[ℂ] V := ContinuousLinearMap.snd ℂ V V
    have hP : AnalyticAt ℂ (Prod.fst : V × V → V) (A.decode v) := P.analyticAt _
    have hQ : AnalyticAt ℂ (Prod.snd : V × V → V) (A.decode v) := Q.analyticAt _
    have hS : AnalyticAt ℂ S (A.decode v).2 := by
      apply AnalyticAt.pi
      intro k
      let Pk : V →L[ℂ] ℂ := ContinuousLinearMap.proj k
      have hPk : AnalyticAt ℂ (fun x : V => x k) (A.decode v).2 := Pk.analyticAt _
      exact analyticAt_const.mul hPk
    exact ⟨Prod.ext hCoords hR', (hTA.comp hP).prod ((hRA.comp hS).comp hQ)⟩
  have hAna : AnalyticAt ℂ (fun v => B.encode (W (A.decode v))) z := by
    obtain ⟨hEq, hW⟩ := hOverlap z hz hB
    have hEncode : AnalyticAt ℂ B.encode (W (A.decode z)) := by
      rw [hEq]
      exact B.encode_analytic _ (B.chart.map_source hB)
    exact AnalyticAt.comp (f := W ∘ A.decode) (g := B.encode) (x := z)
      hEncode (hW.comp (A.decode_analytic z hz))
  have hNear : (fun v => B.encode (W (A.decode v))) =ᶠ[𝓝 z] (fun v => B.chart (φ (A.chart.symm v))) := by
    filter_upwards [A.chart.open_target.eventually_mem hz,
      (hφ.continuousAt.comp (A.chart.symm.continuousAt hz)).eventually (B.chart.open_source.eventually_mem hB)] with v hv hV
    change φ (A.chart.symm v) ∈ B.chart.source at hV
    exact (congrArg B.encode (hOverlap v hv hV).1).trans
      (B.encode_decode _ (B.chart.map_source hV))
  exact hAna.congr hNear

/-- The transitions between these ordinary complex charts are holomorphic. -/
theorem NormalizationComplexAnalyticChart.transition_analyticAt
    (A B : NormalizationComplexAnalyticChart) (z : V)
    (hz : z ∈ A.chart.target) (hB : A.chart.symm z ∈ B.chart.source) :
    AnalyticAt ℂ (fun v => B.chart (A.chart.symm v)) z :=
  A.transition_analyticAt_of_diagonal B id continuous_id 1 (fun _ => rfl)
    (fun q => by simp [complexProjectiveDiagonal_one]) z hz hB

/-- The chosen holomorphic charts define a charted space on the actual complex points. -/
def normalizationComplexAnalyticChartedSpace : ChartedSpace V normalizationComplexPoints where
  atlas := range fun q => (normalizationComplexPoint_has_analyticChart q).choose.chart
  chartAt q := (normalizationComplexPoint_has_analyticChart q).choose.chart
  mem_chart_source q := (normalizationComplexPoint_has_analyticChart q).choose_spec
  chart_mem_atlas q := mem_range_self q

set_option maxRecDepth 3072 in
set_option maxHeartbeats 11000000 in
/-- The ordinary complex point space of the explicit normalization is a
complex analytic manifold of dimension three. -/
theorem normalizationComplexPoints_isManifold :
    letI := normalizationComplexAnalyticChartedSpace
    IsManifold (𝓘(ℂ, V)) ω normalizationComplexPoints := by
  letI := normalizationComplexAnalyticChartedSpace
  apply isManifold_of_contDiffOn
  intro e e' he he'
  obtain ⟨q, rfl⟩ := he
  obtain ⟨r, rfl⟩ := he'
  let A := (normalizationComplexPoint_has_analyticChart q).choose
  let B := (normalizationComplexPoint_has_analyticChart r).choose
  intro z hz
  have h : z ∈ (A.chart.symm.trans B.chart).source := hz.1
  rw [OpenPartialHomeomorph.trans_source] at h
  have hAna := A.transition_analyticAt B z h.1 h.2
  exact hAna.contDiffAt.contDiffWithinAt

end

end Uniruledness.AbelianCover
