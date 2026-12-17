import Uniruledness.AbelianCover.NormalizationRayZeroLocalCurvature
import Uniruledness.AbelianCover.NormalizationExceptionalSheetSupport

/-!
# A finite analytic atlas adapted to the exceptional divisor preimage
-/

namespace Uniruledness.AbelianCover

open AlgebraicGeometry CategoryTheory Set Uniruledness.AppendixA

noncomputable section

local instance : IsIntegral (toricScheme ℂ) := toricScheme_isIntegral ℂ
local instance : CharZero (toricScheme ℂ).functionField := hBranchToricFunctionField_charZero ℂ

private abbrev Z := toricKummerCover ℂ (hBranchRatio ℂ)
private abbrev p := toricKummerCoverMap ℂ (hBranchRatio ℂ)
private abbrev M := normalizationComplexPoints

/-- A single open neighborhood used to refine the exceptional atlas. -/
private structure RefinementChart (R : NormalizationExceptionalDivisorAtlas) (q : M) where
  prior : R.indices
  sectionDomain : Z.Opens
  refineAffine : sectionDomain ≤ R.algebraicOpen prior
  affine : IsAffineOpen sectionDomain
  chart : NormalizationComplexAnalyticChart
  center : q ∈ chart.chart.source
  subordinate : ∀ z ∈ chart.chart.source, normalizationComplexPointSupport z ∈ sectionDomain
  adapted :
    (∀ z ∈ chart.chart.source, p (normalizationComplexPointSupport z) ∉ rayBoundarySet ℂ 0) ∨
    ∃ (k : Fin 3) (i : MaximalChart) (a : ULift CoverCharacter) (r : Γ(Z, sectionDomain)),
      chartFacet i k = 0 ∧
      (∀ y ∈ chart.chart.target, normalizationComplexProjection (chart.chart.symm y) = toricComplexVertexMap i y) ∧
      (∀ q ∈ chart.chart.source, ∀ b : ULift CoverCharacter, b ≠ a →
        normalizationComplexPointSupport q ∉ (R.sheet b).ker.support) ∧
      ((rayBoundaryIdeal ℂ 0).comap p).ideal ⟨sectionDomain, affine⟩ = Ideal.span {r} ∧
      ∀ z ∈ chart.chart.source, normalizationAffineSectionValue affine r z = chart.chart z k

set_option maxRecDepth 3072 in
set_option maxHeartbeats 12000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem refinementChart_exists (R : NormalizationExceptionalDivisorAtlas) (q : M) :
    Nonempty (RefinementChart R q) := by
  classical
  let j := (R.cover q).choose
  let U := R.algebraicOpen j
  have hU : normalizationComplexPointSupport q ∈ U := R.subordinate j q (R.cover q).choose_spec
  by_cases hq : p (normalizationComplexPointSupport q) ∈ rayBoundarySet ℂ 0
  · obtain ⟨a, ha⟩ := (R.projection_mem_rayZero_iff_exists_sheet (normalizationComplexPointSupport q)).mp hq
    obtain ⟨A, i, k, hA, _, hi, hk, hP, hGen⟩ := normalizationComplexPoint_has_rayZeroProductEquation_withVertex q hq
    have hA' : q ∈ A.chart.source := (normalizationRayZeroProductChart_source A k) ▸ hA
    let W := U ⊓ p ⁻¹ᵁ toricCechChartOpen ℂ i
    letI : IsFinite p := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
    letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
    letI : IsSeparated (p ≫ toricStructureMap ℂ) := inferInstance
    letI : IsOpenImmersion (maximalChartInclusion ℂ i) := maximalChartInclusion_isOpenImmersion ℂ i
    letI : IsAffine (faceScheme ℂ (chartFacets i)) := inferInstanceAs (IsAffine (Spec _))
    have hV : IsAffineOpen (toricCechChartOpen ℂ i) := isAffineOpen_opensRange (maximalChartInclusion ℂ i)
    have hW : IsAffineOpen W :=
      (isAffineHom_diagonal_iff (f := p ≫ toricStructureMap ℂ)).mp inferInstance
        ⊤ (isAffineOpen_top _) U (by simp) _ (by simp) (R.isAffineOpen j) (hV.preimage p)
    let S := R.exceptionalOtherSheetsOpen a
    let B := A.restrictToAlgebraicOpen (W ⊓ S)
    let D := normalizationRayZeroProductChart A k
    obtain ⟨r, hr, hEval⟩ := hGen hW (show W ≤ p ⁻¹ᵁ toricCechChartOpen ℂ i from inf_le_right)
    have hS : normalizationComplexPointSupport q ∈ S := R.exceptionalSheet_mem_exceptionalOtherSheetsOpen a _ ha
    have hB : q ∈ B.chart.source := ⟨hA', ⟨⟨hU, hi⟩, hS⟩⟩
    refine ⟨⟨j, W, inf_le_left, hW, B, hB, (fun _ hz => hz.2.1), Or.inr ⟨k, i, a, r, hk,
      (fun y hy => hP y hy.1),
      (fun y hy b hb => (R.mem_exceptionalOtherSheetsOpen_iff a _).mp hy.2.2 b hb), hr, ?_⟩⟩⟩
    intro z hz
    have hZin : z ∈ D.source := by
      rw [show D.source = A.chart.source from normalizationRayZeroProductChart_source A k]
      exact hz.1
    have hInv : D.symm (D z) = z := D.left_inv hZin
    have hZ : normalizationComplexPointSupport (D.symm (D z)) ∈ W := hInv.symm ▸ hz.2.1
    have hValue : normalizationAffineSectionValue hW r (D.symm (D z)) = (D z).2 := by
      unfold normalizationAffineSectionValue
      rw [dite_eq_left hZ]
      exact hEval (D z) (D.map_source hZin) hZ
    rw [hInv] at hValue
    exact hValue
  · let N : (toricScheme ℂ).Opens := ⟨(rayBoundarySet ℂ 0)ᶜ, (rayBoundarySet_isClosed ℂ 0).isOpen_compl⟩
    let V := U ⊓ p ⁻¹ᵁ N
    let A := (normalizationComplexPoint_has_analyticChart q).choose
    let B := A.restrictToAlgebraicOpen V
    have hA := (normalizationComplexPoint_has_analyticChart q).choose_spec
    exact ⟨⟨j, U, le_rfl, R.isAffineOpen j, B, ⟨hA, hU, hq⟩, (fun _ hz => hz.2.1),
      Or.inl (fun _ hz => hz.2.2)⟩⟩

set_option maxRecDepth 3072 in
set_option maxHeartbeats 14500000 in
set_option backward.isDefEq.respectTransparency false in
/-- The exceptional product line has a finite analytic atlas of normal
charts and charts disjoint from the divisor, subordinate to affine frames. -/
theorem normalizationExceptionalDivisorAtlas_exists_normalRefinement :
    ∃ R : NormalizationExceptionalDivisorAtlas,
      ∀ i : R.indices,
        (∀ q ∈ (R.analyticChart i).chart.source, p (normalizationComplexPointSupport q) ∉ rayBoundarySet ℂ 0) ∨
        Nonempty (NormalizationRayZeroFrameData R i) := by
  classical
  let R := Classical.choice normalizationExceptionalDivisorAtlas_nonempty
  let D (q : M) := Classical.choice (refinementChart_exists R q)
  let A (q : M) := (D q).chart
  let U (q : M) := (D q).sectionDomain
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subcover (fun q : M => (A q).chart.source)
    (fun q => (A q).chart.open_source) (fun q _ => mem_iUnion_of_mem q (D q).center)
  have hCover (q : M) : ∃ i : S, q ∈ (A i.val).chart.source := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hS (mem_univ q))
    obtain ⟨hiS, hiq⟩ := mem_iUnion.mp hi
    exact ⟨⟨i, hiS⟩, hiq⟩
  obtain ⟨w, hw, hSum, hSupp, hSmooth⟩ := normalizationComplexAnalyticChart_exists_smoothPartition
    (fun i : S => A i.val) hCover
  letI : IsFinite p := toricKummerCoverMap_isFinite ℂ (hBranchRatio ℂ)
  letI : IsSeparated (toricStructureMap ℂ) := toricStructureMap_separated ℂ
  letI : IsSeparated (p ≫ toricStructureMap ℂ) := inferInstance
  let T : NormalizationExceptionalDivisorAtlas :=
    ⟨R.sheet, R.closed, R.overBoundary, R.productIdeal, R.disjointSupport, S, (fun i => A i.val),
      (fun i => U i.val), isAffineOpen_finsetInf_of_separated (p ≫ toricStructureMap ℂ) _ (fun i => (D i.val).affine),
      hCover, (fun i => (D i.val).subordinate),
      (fun a i => SchemeLineFrame.restrict _ (R.frame a (D i.val).prior) (D i.val).refineAffine),
      w, hw, hSum, hSupp, hSmooth⟩
  refine ⟨T, fun i => ?_⟩
  rcases (D i.val).adapted with h | ⟨k, j, a, r, hk, hP, hOff, hSpan, hVal⟩
  · exact Or.inl h
  · exact Or.inr ⟨⟨k, j, hk, hP, a, hOff, (D i.val).center, r, hSpan, hVal⟩⟩

end

end Uniruledness.AbelianCover
