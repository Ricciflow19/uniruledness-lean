import Uniruledness.AbelianCover.ExplicitCubicRegularSchemeEvaluation
import Uniruledness.AbelianCover.NormalizationComplexAnalyticAtlas
import Uniruledness.AbelianCover.NormalizationCubicProjectiveCharts

/-!
# An analytic atlas subordinate to affine opens of the normalization
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Set Topology Uniruledness.AppendixA
open scoped Topology

noncomputable section

local instance affineRegularChartIntegral : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance affineRegularChartCharZero : CharZero (toricScheme ℂ).functionField :=
  hBranchToricFunctionField_charZero ℂ

private abbrev V := Fin 3 → ℂ
private abbrev I := ToricHomogeneousIndex
private abbrev J := Fin 4
private abbrev K := Spec (CommRingCat.of ℂ)
private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev n := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev F := normalizationComplexProjectiveEmbedding
private abbrev p := toricProjectiveEmbedding ℂ
private abbrev f := pullback.fst (polynomialProjectiveStructureMap I ℂ) (polynomialProjectiveStructureMap J ℂ)
private abbrev g := pullback.snd (polynomialProjectiveStructureMap I ℂ) (polynomialProjectiveStructureMap J ℂ)

set_option maxRecDepth 3072 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The complex points of a transverse cubic chart have compatible
evaluation morphisms in its actual affine open of the normalization. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_affineRegularModel_withGenericPoint
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints)
    (E : C.complexPolynomialSolutions → normalizationComplexPoints)
    (hBase : ∀ q, normalizationComplexProjection (E q) = a q.val.1)
    (hRad : ∀ q, (E q).val.2 = branchComplexProjectiveChart C.perm q.val.2)
    (hA : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) :
    let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
    ∃ j : Spec (CommRingCat.of B) ⟶ Z, IsOpenImmersion j ∧
      (∀ q, (normalizationComplexPointEquiv.symm (E q)).val =
        Spec.map (CommRingCat.ofHom (C.complexCubicQuotientEvaluation q)) ≫ j) ∧
      j ≫ n = Spec.map (CommRingCat.ofHom (algebraMap C.ring B)) ≫ C.chart ∧
      Spec.map (CommRingCat.ofHom (C.genericCubicEvaluation ℂ hBranchComplexCubeRoot_primitive)) ≫ j =
        extensionToNormalization (toricScheme ℂ) (KummerField (hBranchRatio ℂ)) := by
  letI := C.chartOpenImmersion
  letI := C.ground
  let U := C.chart ''ᵁ ⊤
  let W := n ⁻¹ᵁ U
  let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
  let b := Spec.map (CommRingCat.ofHom (algebraMap C.ring B))
  obtain ⟨e, he, hBranch, hGeneric⟩ :=
    C.has_compatibleGlobalCubicSpecChart_withGenericPoint ℂ hBranchComplexCubeRoot_primitive
      normalizationComplexBranchMap normalizationComplexBranchMap_over_ground normalizationComplexBranchMap_at_genericPoint
  let j := e.inv ≫ W.ι
  have hJ : j ≫ n = b ≫ C.chart := by
    change (e.inv ≫ W.ι) ≫ n = _
    rw [Category.assoc, ← he, Iso.inv_hom_id_assoc]
  refine ⟨j, inferInstance, ?_, hJ, hGeneric⟩
  intro q
  let x := Spec.map (CommRingCat.ofHom (C.complexCubicQuotientEvaluation q))
  let y := (normalizationComplexPointEquiv.symm (E q)).val
  have hY : y ≫ F = complexProjectiveProductPoint (E q).val :=
    normalizationComplexPointEquiv_symm_comp (E q)
  obtain ⟨hX, hRoot⟩ := C.complexCubicQuotientEvaluation_schemeCoordinates q
  have hJB : j ≫ normalizationComplexBranchMap = branchCubicToProjective ℂ C.ring C.branchSections C.perm := by
    change (e.inv ≫ W.ι) ≫ normalizationComplexBranchMap = _
    rw [Category.assoc, ← hBranch, Iso.inv_hom_id_assoc]
  have hFst : complexProjectiveProductPoint (E q).val ≫ f = ((x ≫ j) ≫ F) ≫ f := by
    rw [complexProjectiveProductPoint, pullback.lift_fst, Category.assoc]
    have hF : F ≫ f = n ≫ p := normalizationComplexProjectiveEmbedding_comp_fst
    have hC : x ≫ b ≫ C.chart = complexAffinePoint q.val.1 ≫ hBranchPolynomialChart ℂ i := hX
    have hRaw := congrArg (fun w : toricComplexPoints => w.val) (hBase q)
    change (E q).val.1 = (a q.val.1).val at hRaw
    calc
      complexProjectiveSchemePoint I (E q).val.1 = complexProjectiveSchemePoint I (a q.val.1).val :=
        congrArg (complexProjectiveSchemePoint I) hRaw
      _ = (complexAffinePoint q.val.1 ≫ hBranchPolynomialChart ℂ i) ≫ p := (hA q.val.1).symm
      _ = (x ≫ b ≫ C.chart) ≫ p := congrArg (fun u : K ⟶ toricScheme ℂ => u ≫ p) hC.symm
      _ = (x ≫ j ≫ n) ≫ p := congrArg (fun u : Spec (CommRingCat.of B) ⟶ toricScheme ℂ =>
        (x ≫ u) ≫ p) hJ.symm
      _ = ((x ≫ j) ≫ n) ≫ p := congrArg (fun u : K ⟶ toricScheme ℂ => u ≫ p) (Category.assoc x j n).symm
      _ = (x ≫ j) ≫ n ≫ p := Category.assoc (x ≫ j) n p
      _ = (x ≫ j) ≫ F ≫ f :=
        congrArg (fun u : Z ⟶ polynomialProjectiveSpace I ℂ => (x ≫ j) ≫ u) hF.symm
  have hSnd : complexProjectiveProductPoint (E q).val ≫ g = ((x ≫ j) ≫ F) ≫ g := by
    rw [complexProjectiveProductPoint, pullback.lift_snd, Category.assoc]
    change complexProjectiveSchemePoint J (E q).val.2 = (x ≫ j) ≫ normalizationComplexBranchMap
    rw [Category.assoc, hJB, hRoot, hRad]
  have hProj : complexProjectiveProductPoint (E q).val = (x ≫ j) ≫ F :=
    pullback.hom_ext hFst hSnd
  exact (cancel_mono F).mp (hY.trans hProj)

/-- The complex points of a transverse cubic chart have compatible
evaluation morphisms in its actual affine open of the normalization. -/
theorem ExplicitBranchTransverseChart.complexPolynomialSolutions_has_affineRegularModel
    {i : MaximalChart} (C : ExplicitBranchTransverseChart ℂ i)
    (a : V → toricComplexPoints)
    (E : C.complexPolynomialSolutions → normalizationComplexPoints)
    (hBase : ∀ q, normalizationComplexProjection (E q) = a q.val.1)
    (hRad : ∀ q, (E q).val.2 = branchComplexProjectiveChart C.perm q.val.2)
    (hA : ∀ z, (complexAffinePoint z ≫ hBranchPolynomialChart ℂ i) ≫ p =
      complexProjectiveSchemePoint I (a z).val) :
    let B := BranchCubicQuotient (C.branchSections ∘ C.perm)
    ∃ j : Spec (CommRingCat.of B) ⟶ Z, IsOpenImmersion j ∧
      ∀ q, (normalizationComplexPointEquiv.symm (E q)).val =
        Spec.map (CommRingCat.ofHom (C.complexCubicQuotientEvaluation q)) ≫ j := by
  obtain ⟨j, hj, hEval, _, _⟩ :=
    C.complexPolynomialSolutions_has_affineRegularModel_withGenericPoint a E hBase hRad hA
  exact ⟨j, hj, hEval⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every complex point has a compatible affine chart whose regular
functions include the coordinates decoded from the analytic chart. -/
theorem normalizationComplexPoint_has_affineRegularChart_and_coordinates (q : normalizationComplexPoints) :
    ∃ (A : NormalizationComplexAnalyticChart) (R : CommRingCat) (j : Spec R ⟶ Z) (ev : V → R →+* ℂ),
      q ∈ A.chart.source ∧ IsOpenImmersion j ∧
      (∀ z ∈ A.chart.target, (normalizationComplexPointEquiv.symm (A.chart.symm z)).val =
        Spec.map (CommRingCat.ofHom (ev z)) ≫ j) ∧
      (∀ z ∈ A.chart.target, ∀ r : R, AnalyticAt ℂ (fun v => ev v r) z) ∧
      ∃ (base root : Fin 3 → R), ∀ z,
        (fun j => ev z (base j)) = (A.decode z).1 ∧
        (fun j => ev z (root j)) = (A.decode z).2 := by
  obtain ⟨i, C, a, E, t, _, hE, rfl, hBase, hRad, hA⟩ :=
    normalizationComplexPoint_has_cubicChart_with_projective_coordinates q
  obtain ⟨j, hj, hEval⟩ := C.complexPolynomialSolutions_has_affineRegularModel a E hBase hRad hA
  obtain ⟨d, encode, ht, hEncode, hDecode⟩ := C.complexPolynomialSolutions_has_analyticOpenChart t
  letI : Nonempty C.complexPolynomialSolutions := ⟨t⟩
  let W := hE.toOpenPartialHomeomorph E
  let c := W.symm.trans d
  have hT (v : V) (hv : v ∈ c.target) : v ∈ d.target := by
    change v ∈ (W.symm.trans d).target at hv
    rw [OpenPartialHomeomorph.trans_target] at hv
    exact hv.1
  have hS (v : V) (hv : v ∈ c.target) : d.symm v ∈ d.source := d.map_target (hT v hv)
  let A : NormalizationComplexAnalyticChart :=
    { chart := c
      baseIndex := i
      baseChart := a
      baseChart_schemePoint := hA
      radicalOrder := C.perm
      decode := fun v => (d.symm v).val
      encode := encode
      decode_analytic := fun v hv => hDecode v (hT v hv)
      encode_analytic := fun v hv => (hEncode (d.symm v) (hS v hv)).2
      encode_decode := fun v hv => ((hEncode _ (hS v hv)).1).symm.trans (d.right_inv (hT v hv))
      base_coordinate := fun v _ => hBase (d.symm v)
      radical_coordinate := fun v _ => hRad (d.symm v) }
  have hChart : E t ∈ c.source := by
    change E t ∈ (W.symm.trans d).source
    rw [OpenPartialHomeomorph.trans_source]
    constructor
    · change E t ∈ W.target
      rw [hE.toOpenPartialHomeomorph_target]
      exact mem_range_self t
    · change W.symm (E t) ∈ d.source
      rwa [hE.toOpenPartialHomeomorph_left_inv E]
  let ev (v : V) := C.complexCubicQuotientEvaluation (d.symm v)
  refine ⟨A, _, j, ev, hChart, hj, ?_, ?_, ?_⟩
  · intro v _
    exact hEval (d.symm v)
  · intro v hv r
    exact C.complexCubicQuotientEvaluation_analyticAt d.symm v (hDecode v (hT v hv)) r
  · letI := C.ground
    refine ⟨fun j => algebraMap C.ring (BranchCubicQuotient (C.branchSections ∘ C.perm))
      (C.complexPolynomialRestriction (MvPolynomial.X j)),
      branchQuotientRoot (C.branchSections ∘ C.perm), fun z => ⟨?_, ?_⟩⟩
    · funext j
      exact C.complexCubicQuotientEvaluation_polynomialCoordinate (d.symm z) j
    · funext j
      exact C.complexCubicQuotientEvaluation_root (d.symm z) j

/-- Around each ordinary complex point there is a holomorphic chart and
a compatible affine scheme chart in which all regular functions are holomorphic. -/
theorem normalizationComplexPoint_has_affineRegularChart (q : normalizationComplexPoints) :
    ∃ (A : NormalizationComplexAnalyticChart) (R : CommRingCat) (j : Spec R ⟶ Z) (ev : V → R →+* ℂ),
      q ∈ A.chart.source ∧ IsOpenImmersion j ∧
      (∀ z ∈ A.chart.target, (normalizationComplexPointEquiv.symm (A.chart.symm z)).val =
        Spec.map (CommRingCat.ofHom (ev z)) ≫ j) ∧
      ∀ z ∈ A.chart.target, ∀ r : R, AnalyticAt ℂ (fun v => ev v r) z := by
  obtain ⟨A, R, j, ev, hA, hj, hEval, hHol, _⟩ :=
    normalizationComplexPoint_has_affineRegularChart_and_coordinates q
  exact ⟨A, R, j, ev, hA, hj, hEval, hHol⟩

end

end Uniruledness.AbelianCover
